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
  - RelativisticHMC (速度が光速未満に制限される減衰力学オプティマイザ)
  - hmc_sample (Metropolis 補正付きの相対論的 HMC サンプラー)
  - 任意方向ローレンツ変換・トーマス–ウィグナー回転・不変質量・ドップラー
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


def rapidity_chain(u0: float, impulses: Sequence[float]) -> float:
    """合成後のラピディティ φ = Σ artanh(v)。長い連鎖では v ではなく φ を状態に持つ"""
    for v in (u0, *impulses):
        if abs(v) >= 1.0:
            raise ValueError(f"|v| < 1 が必要です: {v}")
    return math.atanh(u0) + sum(math.atanh(dv) for dv in impulses)


def vadd_chain(u0: float, impulses: Sequence[float]) -> float:
    """注: |φ| が約 19 を超えると倍精度の tanh は ±1.0 に丸まる（理論上は常に |v|<1）"""
    return math.tanh(rapidity_chain(u0, impulses))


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


def causal_chain_plan(
    query: Vec4, events: Sequence[SpacetimeEvent], values: dict, tau_weight: float = 0.0
) -> Tuple[List[str], float]:
    """価値の合計（+ tau_weight × 固有時間）が最大になる因果連鎖を DP で選ぶ。

    固有時間だけを最大化すると twin_paradox により常に直線が最適になるため、
    経由点の選択が意味を持つように経由事象の価値を目的関数に入れる。
    """
    sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
    nodes = [e for e in events if future_causal_3d(sub(query, e.coord))]
    nodes.sort(key=lambda e: e.coord[0])
    nodes.append(SpacetimeEvent("Q", "Query", query))
    best, prev = [], []
    for i, n in enumerate(nodes):
        own = values.get(n.event_id, 0.0)
        score, p = own, -1
        for j in range(i):
            d = sub(n.coord, nodes[j].coord)
            if d[0] > 1e-9 and future_causal_3d(d):
                cand = best[j] + own + tau_weight * proper_time_3d(d)
                if cand > score:
                    score, p = cand, j
        best.append(score)
        prev.append(p)
    path, cur = [], len(nodes) - 1
    while cur != -1:
        path.append(nodes[cur].event_id)
        cur = prev[cur]
    return path[::-1], best[-1]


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


# =====================================================================
# 発展 1: 任意方向ローレンツ変換とトーマス–ウィグナー回転
# =====================================================================
Mat4 = List[List[float]]


def lorentz_matrix(vx: float, vy: float, vz: float) -> Mat4:
    b = (vx, vy, vz)
    b2 = sum(x * x for x in b)
    if b2 >= 1.0:
        raise ValueError("|v| < 1 が必要です")
    L = [[float(i == j) for j in range(4)] for i in range(4)]
    if b2 == 0.0:
        return L
    g = 1.0 / math.sqrt(1.0 - b2)
    L[0][0] = g
    for i in range(3):
        L[0][i + 1] = L[i + 1][0] = -g * b[i]
        for j in range(3):
            L[i + 1][j + 1] += (g - 1.0) * b[i] * b[j] / b2
    return L


def mat4_mul(A: Mat4, B: Mat4) -> Mat4:
    return [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]


def mat4_vec(A: Mat4, v: Sequence[float]) -> Vec4:
    return tuple(sum(A[i][k] * v[k] for k in range(4)) for i in range(4))


def thomas_wigner(v1: Tuple[float, float, float], v2: Tuple[float, float, float]):
    """B(v2)·B(v1) = R·B(w) に分解。戻り値 (合成速度 w, 回転角[rad], 回転行列 R)"""
    L = mat4_mul(lorentz_matrix(*v2), lorentz_matrix(*v1))
    g = L[0][0]
    w = tuple(-L[0][i] / g for i in range(1, 4))
    R = mat4_mul(L, lorentz_matrix(-w[0], -w[1], -w[2]))
    tr = R[1][1] + R[2][2] + R[3][3]
    return w, math.acos(max(-1.0, min(1.0, (tr - 1.0) / 2.0))), R


def invariant_mass(momenta: Sequence[Vec4]) -> float:
    total = tuple(sum(p[i] for p in momenta) for i in range(4))
    return proper_time_3d(total)


def doppler_factor(v: float, angle: float = 0.0) -> float:
    """観測周波数/静止系周波数。angle は光の進行方向と観測者速度のなす角"""
    return gamma(v) * (1.0 - v * math.cos(angle))


# =====================================================================
# 発展 2: 相対論的 Hamiltonian Monte Carlo（Metropolis 補正付きの正しいサンプラー）
# =====================================================================
def sample_relativistic_momentum(mass: float, rng: random.Random) -> float:
    """p ∝ exp(-√(p²+m²)) の厳密な棄却サンプリング（提案分布は Laplace）"""
    while True:
        p = rng.expovariate(1.0) * (1.0 if rng.random() < 0.5 else -1.0)
        if rng.random() < math.exp(-(math.sqrt(p * p + mass * mass) - abs(p))):
            return p


def hmc_sample(
    U: Callable[[float], float], dU: Callable[[float], float], x0: float,
    n: int = 4000, dt: float = 0.3, leap: int = 10, mass: float = 1.0,
    relativistic: bool = True, seed: int = 0,
) -> Tuple[List[float], float]:
    """exp(-U(x)) からのサンプリング。戻り値 (サンプル列, 受理率)"""
    rng = random.Random(seed)
    K = (lambda p: math.sqrt(p * p + mass * mass)) if relativistic else (lambda p: p * p / (2 * mass))
    vel = (lambda p: p / math.sqrt(p * p + mass * mass)) if relativistic else (lambda p: p / mass)
    x, out, acc = x0, [], 0
    for _ in range(n):
        p = sample_relativistic_momentum(mass, rng) if relativistic else rng.gauss(0.0, math.sqrt(mass))
        h0 = U(x) + K(p)
        step = dt * rng.uniform(0.8, 1.2)  # 周期軌道を避ける
        y, q = x, p
        try:
            for _ in range(leap):
                q -= 0.5 * step * dU(y)
                y += step * vel(q)
                q -= 0.5 * step * dU(y)
                if abs(y) > 1e6 or abs(q) > 1e12:
                    raise OverflowError
            dh = U(y) + K(q) - h0
        except OverflowError:
            dh = math.inf
        if math.log(1.0 - rng.random()) < -dh:
            x, acc = y, acc + 1
        out.append(x)
    return out, acc / n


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


def verify_extensions(trials: int = 2000, seed: int = 7) -> List[Tuple[str, float, bool]]:
    """追加した Lean 定理と 4x4 ローレンツ変換の数値検査（相対誤差）"""
    rng = random.Random(seed)
    err: dict = {}
    def rec(k: str, v: float) -> None:
        err[k] = max(err.get(k, 0.0), v)

    def rv() -> Tuple[float, float, float]:
        while True:
            v = tuple(rng.uniform(-0.9, 0.9) for _ in range(3))
            if sum(x * x for x in v) < 0.9:
                return v

    for _ in range(trials):
        a, b = rng.uniform(-3, 3), rng.uniform(-3, 3)
        rec("vadd_tanh", abs(vadd(math.tanh(a), math.tanh(b)) - math.tanh(a + b)))
        u, v = rng.uniform(-0.95, 0.95), rng.uniform(-0.95, 0.95)
        m, t = rng.uniform(0.01, 20), rng.uniform(0, 10)
        e = boost(v, (t, rng.uniform(-t, t)))
        rec("boost_preserves_causal", max(0.0, abs(e[1]) - e[0]))
        lhs = boost(u, (energy(m, v), momentum(m, v)))
        w = vadd(v, -u)
        rec("energy_momentum_covariant", math.hypot(lhs[0] - energy(m, w), lhs[1] - momentum(m, w)) / max(1.0, lhs[0]))
        p = rng.uniform(-1e3, 1e3)
        rec("velocity_of_momentum_lt_one", max(0.0, abs(p / math.sqrt(p * p + m * m)) - 1.0))
        rec("doppler", abs(boost(v, (1.0, 1.0))[0] - math.sqrt((1 - v) / (1 + v))))
        ps = []
        ms = [rng.uniform(0.1, 5), rng.uniform(0.1, 5)]
        for mi in ms:
            px, py, pz = (rng.uniform(-10, 10) for _ in range(3))
            ps.append((math.sqrt(mi * mi + px * px + py * py + pz * pz), px, py, pz))
        rec("invariant_mass_superadditive", max(0.0, sum(ms) - invariant_mass(ps)))
        ev = tuple(rng.uniform(-5, 5) for _ in range(4))
        v1, v2 = rv(), rv()
        L = mat4_mul(lorentz_matrix(*v2), lorentz_matrix(*v1))
        rec("4x4 間隔不変", abs(interval_3d(mat4_vec(L, ev)) - interval_3d(ev)) / max(1.0, L[0][0] ** 2 * 25))
        _, _, R = thomas_wigner(v1, v2)
        orth = max(abs(sum(R[i][k] * R[j][k] for k in range(1, 4)) - (i == j)) for i in range(1, 4) for j in range(1, 4))
        rec("Wigner 回転の直交性", orth)
    return [(k, x, x < 1e-8) for k, x in err.items()]


def main() -> None:
    parser = argparse.ArgumentParser(description="SR-AI Pro: 特殊相対性理論 物理AI")
    parser.add_argument("--v", type=float, default=0.75, help="観測者速度 (-1 < v < 1)")
    args = parser.parse_args()
    if not abs(args.v) < 1.0:
        parser.error("--v は -1 < v < 1")

    print("=== SR-AI Pro v2: 特殊相対性理論 物理AI ベンチマーク (c = 1) ===\n")
    query: Vec4 = (3.4, 0.2, 0.1, 0.0)
    events = [
        SpacetimeEvent("E0", "初期公理", (-2.2, 0.0, 0.0, 0.0)),
        SpacetimeEvent("E1", "観測A", (-0.8, -0.7, 0.2, 0.1)),
        SpacetimeEvent("E2", "記憶B", (0.5, 0.4, -0.3, 0.2)),
        SpacetimeEvent("E3", "ノイズ", (2.6, 3.2, 0.5, 0.0)),
    ]
    att = RelativisticCausalAttention()
    a0 = {r[0].event_id: r[2] for r in att.attend(query, events, 0.0)}
    aB = {r[0].event_id: r[2] for r in att.attend(query, events, args.v)}
    print(f"[1] 因果アテンションの不変性誤差 (v=0 vs {args.v:.2f}c): {max(abs(a0[k] - aB[k]) for k in a0):.2e}")
    path, opt_t, dir_t = twin_paradox_plan_3d(query, events)
    print(f"[2] 最長固有時間経路: {' -> '.join(path)} | Στ={opt_t:.4f}（直線 τ={dir_t:.4f} 以下）")
    chain, score = causal_chain_plan(query, events, {"E0": 1.0, "E1": 2.0, "E2": 2.0, "E3": 9.0}, tau_weight=0.1)
    print(f"    価値つき因果連鎖: {' -> '.join(chain)} | score={score:.3f}（空間的な E3 は価値が高くても選ばれない）")
    w, ang, _ = thomas_wigner((0.6, 0.0, 0.0), (0.0, 0.6, 0.0))
    print(f"[3] トーマス–ウィグナー回転: x,y に 0.6c ずつ → |w|={math.sqrt(sum(x*x for x in w)):.4f}c, 回転 {math.degrees(ang):.3f}°")
    phi = rapidity_chain(0.2, [0.1] * 1000)
    print(f"[4] 1,000ステップ速度合成: ラピディティ φ={phi:.4f}（v は倍精度で {math.tanh(phi)} に丸まる）")

    U = lambda x: x ** 4 / 4.0
    dU = lambda x: x ** 3
    print("[5] HMC サンプリング exp(-x⁴/4), 4,000 サンプル（理論値 E[x²]≈0.6760）")
    for dt in (0.3, 1.2):
        for rel in (True, False):
            xs, rate = hmc_sample(U, dU, 0.0, dt=dt, leap=5, relativistic=rel)
            m2 = sum(x * x for x in xs) / len(xs)
            print(f"      dt={dt:<4} {'相対論的' if rel else 'ニュートン'}: 受理率 {rate:6.1%}, E[x²]={m2:.4f}")

    for title, res in (("元の14定理", verify_theorems(10000)), ("追加分", verify_extensions())):
        print(f"[6] 数値監査 {title}: {sum(ok for _, _, ok in res)}/{len(res)} PASS")
        for name, e, ok in res:
            if not ok:
                print(f"      NG {name}: {e:.2e}")


if __name__ == "__main__":
    main()
