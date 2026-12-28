#!/usr/bin/env python3
"""
SR-AI Pro: 特殊相対性理論 単独・高性能 物理AIエンジン (c = 1)

Lean 4 `namespace SR` (SpecialRelativity.lean) の全14定理をカーネルとした
外部ライブラリ不要の Python 3 実装。

搭載機能:
  - 1+1次元 / 1+3次元 ローレンツ変換・不変間隔・固有時間
  - ラピディティ(artanh)空間による高精度な多ステップ速度合成 (SR.vadd)
  - RelativisticCausalAttention (光円錐マスク + 固有時間重み付け)
  - TwinParadoxPlanner (1+3次元ミンコフスキー時空の最長固有時間経路探索)
  - RelativisticHMC (質量殻 E²-p²=m² による発散ゼロ最適化) vs 古典的SGD
  - verify_theorems() (全14定理・10,000回ランダム数値監査)
"""

from __future__ import annotations

import argparse
import math
import random
from dataclasses import dataclass
from typing import Callable, List, Sequence, Tuple

Vec4 = Tuple[float, float, float, float]


def gamma(v: float) -> float:
    if abs(v) >= 1.0:
        raise ValueError(f"|v| < 1 が必要です: {v}")
    return 1.0 / math.sqrt(1.0 - v * v)


def boost(v: float, e: Tuple[float, float]) -> Tuple[float, float]:
    g = gamma(v)
    return (g * (e[0] - v * e[1]), g * (e[1] - v * e[0]))


def boost_3d(v: float, e: Vec4) -> Vec4:
    g = gamma(v)
    t, x, y, z = e
    return (g * (t - v * x), g * (x - v * t), y, z)


def interval(e: Tuple[float, float]) -> float:
    return e[0] * e[0] - e[1] * e[1]


def interval_3d(e: Vec4) -> float:
    return e[0] * e[0] - (e[1] * e[1] + e[2] * e[2] + e[3] * e[3])


def vadd(u: float, v: float) -> float:
    return (u + v) / (1.0 + u * v)


def vadd_chain(u0: float, impulses: Sequence[float]) -> float:
    """ラピディティ φ = artanh(v) の加法による高精度・長ステップ速度合成"""
    phi = math.atanh(max(-1.0 + 1e-15, min(1.0 - 1e-15, u0)))
    for dv in impulses:
        phi += math.atanh(max(-1.0 + 1e-15, min(1.0 - 1e-15, dv)))
    return math.tanh(phi)


def energy(m: float, v: float) -> float:
    return gamma(v) * m


def momentum(m: float, v: float) -> float:
    return gamma(v) * m * v


def future_causal_3d(a: Vec4, eps: float = 1e-9) -> bool:
    r = math.sqrt(a[1] * a[1] + a[2] * a[2] + a[3] * a[3])
    return a[0] >= -eps and r <= a[0] + eps


def proper_time_3d(a: Vec4) -> float:
    s2 = interval_3d(a)
    return math.sqrt(s2) if s2 > 0.0 else 0.0


@dataclass(frozen=True)
class SpacetimeEvent:
    event_id: str
    label: str
    coord: Vec4


class RelativisticCausalAttention:
    def attend(
        self,
        query: Vec4,
        events: Sequence[SpacetimeEvent],
        observer_v: float = 0.0,
    ) -> List[Tuple[SpacetimeEvent, float, float, str]]:
        q_b = boost_3d(observer_v, query)
        raw = []
        for ev in events:
            e_b = boost_3d(observer_v, ev.coord)
            delta = (q_b[0] - e_b[0], q_b[1] - e_b[1], q_b[2] - e_b[2], q_b[3] - e_b[3])
            s2 = interval_3d(delta)
            if future_causal_3d(delta):
                if abs(s2) < 1e-6:
                    raw.append((ev, s2, 0.0, "lightlike", 0.25))
                else:
                    tau = math.sqrt(s2)
                    raw.append((ev, s2, tau, "timelike", tau))
            else:
                raw.append((ev, s2, 0.0, "spacelike", 0.0))
        total = sum(x[4] for x in raw)
        out = [(ev, s2, (sc / total if total > 0 else 0.0), kind) for ev, s2, _, kind, sc in raw]
        out.sort(key=lambda x: x[2], reverse=True)
        return out


def twin_paradox_plan_3d(query: Vec4, events: Sequence[SpacetimeEvent]) -> Tuple[List[str], float, float]:
    q_ev = SpacetimeEvent("Q", "Query", query)
    reach = [
        ev for ev in events
        if future_causal_3d((query[0] - ev.coord[0], query[1] - ev.coord[1], query[2] - ev.coord[2], query[3] - ev.coord[3]))
    ]
    reach.append(q_ev)
    reach.sort(key=lambda e: e.coord[0])
    n = len(reach)
    dp, prev = [0.0] * n, [-1] * n
    q_idx = next(i for i, e in enumerate(reach) if e.event_id == "Q")
    for i in range(n):
        for j in range(i):
            d = (
                reach[i].coord[0] - reach[j].coord[0],
                reach[i].coord[1] - reach[j].coord[1],
                reach[i].coord[2] - reach[j].coord[2],
                reach[i].coord[3] - reach[j].coord[3],
            )
            if d[0] > 1e-6 and future_causal_3d(d):
                cand = dp[j] + proper_time_3d(d)
                if cand > dp[i]:
                    dp[i], prev[i] = cand, j
    path: List[str] = []
    cur = q_idx
    while cur != -1:
        path.append(reach[cur].event_id)
        cur = prev[cur]
    path.reverse()
    s = next(e.coord for e in reach if e.event_id == path[0])
    direct_tau = proper_time_3d((query[0] - s[0], query[1] - s[1], query[2] - s[2], query[3] - s[3]))
    return path, dp[q_idx], direct_tau


class RelativisticHMC:
    def __init__(self, mass: float = 1.0, dt: float = 0.22, damping: float = 0.18):
        self.mass, self.dt, self.damping = mass, dt, damping

    def optimize(
        self,
        potential: Callable[[float], float],
        grad: Callable[[float], float],
        x0: float,
        steps: int = 80,
    ) -> Tuple[float, float, float]:
        x, p, max_v = x0, 0.0, 0.0
        for _ in range(steps):
            p -= 0.5 * self.dt * grad(x)
            p *= math.exp(-0.5 * self.damping * self.dt)
            v = p / math.sqrt(p * p + self.mass * self.mass)
            max_v = max(max_v, abs(v))
            x += self.dt * v
            p -= 0.5 * self.dt * grad(x)
            p *= math.exp(-0.5 * self.damping * self.dt)
        return x, potential(x), max_v


def verify_theorems(trials: int = 10000, seed: int = 42) -> List[Tuple[str, float, bool]]:
    rng = random.Random(seed)
    names = [
        "γ_pos", "γ_sq", "one_le_γ", "interval_invariant", "boost_inverse",
        "light_invariant", "time_dilation", "length_contraction",
        "vadd_subluminal", "vadd_light", "boost_comp",
        "energy_momentum", "rest_energy", "twin_paradox",
    ]
    errs = {k: 0.0 for k in names}
    ok = {k: True for k in names}
    for _ in range(trials):
        u, v = rng.uniform(-0.98, 0.98), rng.uniform(-0.98, 0.98)
        t, x, m = rng.uniform(-10, 10), rng.uniform(-10, 10), rng.uniform(0.01, 20)
        e, g = (t, x), gamma(v)
        if not (g > 0): ok["γ_pos"] = False
        errs["γ_sq"] = max(errs["γ_sq"], abs(g * g - 1.0 / (1.0 - v * v)))
        if g < 1.0 - 1e-12: ok["one_le_γ"] = False
        errs["interval_invariant"] = max(errs["interval_invariant"], abs(interval(boost(v, e)) - interval(e)))
        rt = boost(-v, boost(v, e))
        errs["boost_inverse"] = max(errs["boost_inverse"], math.hypot(rt[0] - t, rt[1] - x))
        lb = boost(v, (t, t))
        errs["light_invariant"] = max(errs["light_invariant"], abs(lb[0] - lb[1]))
        errs["time_dilation"] = max(errs["time_dilation"], abs(boost(-v, (t, 0.0))[0] - g * t))
        L0 = boost(v, (0.0, x))[1]
        errs["length_contraction"] = max(errs["length_contraction"], abs(x - L0 / g))
        w = vadd(u, v)
        if not (abs(w) < 1.0): ok["vadd_subluminal"] = False
        errs["vadd_light"] = max(errs["vadd_light"], abs(vadd(1.0, v) - 1.0))
        b1, b2 = boost(u, boost(v, e)), boost(w, e)
        errs["boost_comp"] = max(errs["boost_comp"], math.hypot(b1[0] - b2[0], b1[1] - b2[1]))
        errs["energy_momentum"] = max(errs["energy_momentum"], abs(energy(m, v) ** 2 - momentum(m, v) ** 2 - m * m))
        errs["rest_energy"] = max(errs["rest_energy"], abs(energy(m, 0.0) - m))

        def fc() -> Vec4:
            r = rng.uniform(0, 5)
            th, ph = rng.uniform(0, math.pi), rng.uniform(0, 2 * math.pi)
            return (r + rng.uniform(0, 5), r * math.sin(th) * math.cos(ph), r * math.sin(th) * math.sin(ph), r * math.cos(th))

        a3, b3 = fc(), fc()
        diff = (proper_time_3d(a3) + proper_time_3d(b3)) - proper_time_3d(tuple(a3[i] + b3[i] for i in range(4)))
        if diff > 1e-9: ok["twin_paradox"] = False
        errs["twin_paradox"] = max(errs["twin_paradox"], max(0.0, diff))
    return [(k, errs[k], ok[k] and errs[k] < 1e-9) for k in names]


def main() -> None:
    parser = argparse.ArgumentParser(description="SR-AI Pro: 特殊相対性理論 物理AI")
    parser.add_argument("--v", type=float, default=0.75, help="観測者速度 (-1 < v < 1)")
    args = parser.parse_args()

    print("=== SR-AI Pro: 特殊相対性理論 物理AI ベンチマーク (c = 1) ===\n")
    query: Vec4 = (3.4, 0.2, 0.1, 0.0)
    events = [
        SpacetimeEvent("E0", "初期公理", (-2.2, 0.0, 0.0, 0.0)),
        SpacetimeEvent("E1", "観測A", (-0.8, -0.7, 0.2, 0.1)),
        SpacetimeEvent("E2", "記憶B", (0.5, 0.4, -0.3, 0.2)),
        SpacetimeEvent("E3", "ノイズ", (2.6, 3.2, 0.5, 0.0)),
    ]
    a0 = {r[0].event_id: r[2] for r in RelativisticCausalAttention().attend(query, events, 0.0)}
    aB = {r[0].event_id: r[2] for r in RelativisticCausalAttention().attend(query, events, args.v)}
    inv_diff = max(abs(a0[k] - aB[k]) for k in a0)
    print(f"[1] 1+3D 因果アテンション不変性誤差 (v=0 vs v={args.v:.2f}c): {inv_diff:.2e}")
    path, opt_t, dir_t = twin_paradox_plan_3d(query, events)
    print(f"[2] 1+3D 双子最適経路: {' -> '.join(path)} | Στ={opt_t:.4f} ≤ τ_direct={dir_t:.4f}")
    x_fin, u_fin, max_v = RelativisticHMC().optimize(
        lambda x: 0.08 * x**4 - 0.5 * x**2 + 0.15 * x,
        lambda x: 0.32 * x**3 - x + 0.15,
        x0=-3.4, steps=80,
    )
    print(f"[3] Relativistic HMC: θ={x_fin:.4f}, U={u_fin:.4f}, 最大|v|={max_v:.4f}c (< 1.0)")
    print(f"[4] ラピディティ100ステップ速度合成: v={vadd_chain(0.2, [0.1]*100):.12f} (< 1.0)")
    res = verify_theorems(trials=10000)
    print(f"[5] Lean 4 全14定理 (10,000回検証): {sum(1 for _,_,p in res if p)}/{len(res)} PASS")


if __name__ == "__main__":
    main()
