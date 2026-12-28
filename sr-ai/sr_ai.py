#!/usr/bin/env python3
"""
SR-AI: 特殊相対性理論 物理AIエンジン (c = 1)

Lean 4 形式化 (`SpecialRelativity.lean` / `namespace SR`) の全定理を
数学的カーネルとして実装した、外部ライブラリ不要の Python 3 物理AI。

機能:
  1. SR数学カーネル (γ, boost, interval, vadd, energy, momentum, proper_time)
  2. RelativisticCausalAttention: ローレンツ不変な光円錐マスク付きAttention
  3. TwinParadoxPlanner: 固有時間最大化 (逆三角不等式) による因果経路探索
  4. VelocityAdditionLayer: SR.vadd による光速制限付き再帰状態更新層
  5. RelativisticHMC: 質量殻 E²-p²=m² を用いる発散しない物理最適化AI
  6. verify_theorems(): 全14定理の数値監査
"""

from __future__ import annotations

import argparse
import math
import random
from dataclasses import dataclass
from typing import Callable, List, Sequence, Tuple


# =========================================================
# 1. Lean 4 namespace SR の Python 実装 (c = 1)
# =========================================================

def gamma(v: float) -> float:
    """SR.γ v = 1 / √(1 - v²)"""
    if abs(v) >= 1.0:
        raise ValueError(f"速度は光速未満である必要があります: |v| = {abs(v)} >= 1")
    return 1.0 / math.sqrt(1.0 - v * v)


def boost(v: float, e: Tuple[float, float]) -> Tuple[float, float]:
    """SR.boost v (t, x) = (γ(t - vx), γ(x - vt))"""
    g = gamma(v)
    return (g * (e[0] - v * e[1]), g * (e[1] - v * e[0]))


def interval(e: Tuple[float, float]) -> float:
    """SR.interval (t, x) = t² - x²"""
    return e[0] * e[0] - e[1] * e[1]


def vadd(u: float, v: float) -> float:
    """SR.vadd u v = (u + v) / (1 + uv)"""
    return (u + v) / (1.0 + u * v)


def energy(m: float, v: float) -> float:
    """SR.energy m v = γ(v) * m"""
    return gamma(v) * m


def momentum(m: float, v: float) -> float:
    """SR.momentum m v = γ(v) * m * v"""
    return gamma(v) * m * v


def future_causal_1d(a: Tuple[float, float], eps: float = 1e-9) -> bool:
    """1+1次元の未来向き因果性: |x| ≤ t"""
    return a[0] >= -eps and abs(a[1]) <= a[0] + eps


def proper_time_1d(a: Tuple[float, float]) -> float:
    """1+1次元の固有時間: √(t² - x²)"""
    s2 = a[0] * a[0] - a[1] * a[1]
    return math.sqrt(s2) if s2 > 0.0 else 0.0


def proper_time_3d(a: Tuple[float, float, float, float]) -> float:
    """SR.properTime (t, x, y, z) = √(t² - ‖x‖²)"""
    norm2 = a[1] * a[1] + a[2] * a[2] + a[3] * a[3]
    s2 = a[0] * a[0] - norm2
    return math.sqrt(s2) if s2 > 0.0 else 0.0


# =========================================================
# 2. 時空トークン & ローレンツ不変 因果アテンション
# =========================================================

@dataclass(frozen=True)
class SpacetimeEvent:
    event_id: str
    label: str
    t: float
    x: float


@dataclass
class AttentionResult:
    event: SpacetimeEvent
    boosted_coord: Tuple[float, float]
    delta_s2: float
    proper_time: float
    kind: str  # "timelike" | "lightlike" | "spacelike"
    weight: float


class RelativisticCausalAttention:
    """
    観測者(Query)の過去光円錐内のみを参照し、
    固有時間 τ = √(Δt² - Δx²) で重み付けするローレンツ不変アテンション。
    """

    def attend(
        self,
        query: Tuple[float, float],
        events: Sequence[SpacetimeEvent],
        observer_v: float = 0.0,
    ) -> List[AttentionResult]:
        q_boost = boost(observer_v, query)
        raw: List[Tuple[SpacetimeEvent, Tuple[float, float], float, float, str, float]] = []

        for ev in events:
            p_boost = boost(observer_v, (ev.t, ev.x))
            dt = query[0] - ev.t
            dx = query[1] - ev.x
            s2 = interval((dt, dx))

            kind = "spacelike"
            if dt >= -1e-6:
                if abs(s2) < 0.08 and abs(dx) <= dt + 0.08:
                    kind = "lightlike"
                elif s2 > 0.0:
                    kind = "timelike"

            tau = math.sqrt(s2) if kind == "timelike" else 0.0
            raw_score = tau if kind == "timelike" else (0.25 if kind == "lightlike" else 0.0)
            raw.append((ev, p_boost, s2, tau, kind, raw_score))

        total = sum(item[5] for item in raw)
        results = [
            AttentionResult(
                event=ev,
                boosted_coord=p_boost,
                delta_s2=s2,
                proper_time=tau,
                kind=kind,
                weight=(score / total if total > 0.0 else 0.0),
            )
            for (ev, p_boost, s2, tau, kind, score) in raw
        ]
        results.sort(key=lambda r: r.weight, reverse=True)
        return results


# =========================================================
# 3. 双子のパラドックス: 固有時間最大化 因果経路プランナ
# =========================================================

class TwinParadoxPlanner:
    """
    SR.twin_paradox (逆向きの三角不等式) に基づき、
    到達可能な因果的イベント列の中で累積固有時間 Στ を最大化する経路を探索する。
    """

    def plan_optimal_path(
        self,
        query: Tuple[float, float],
        events: Sequence[SpacetimeEvent],
    ) -> Tuple[List[SpacetimeEvent], float, float]:
        q_node = SpacetimeEvent("Q", "Query (AI観測者)", query[0], query[1])
        reachable = [
            ev for ev in events
            if query[0] - ev.t >= 0.0 and abs(query[1] - ev.x) <= (query[0] - ev.t) + 1e-6
        ]
        reachable.append(q_node)
        reachable.sort(key=lambda e: e.t)

        n = len(reachable)
        dp = [0.0] * n
        prev = [-1] * n
        q_idx = next(i for i, e in enumerate(reachable) if e.event_id == "Q")

        for i in range(n):
            for j in range(i):
                dt = reachable[i].t - reachable[j].t
                dx = reachable[i].x - reachable[j].x
                if dt > 1e-6 and abs(dx) <= dt + 1e-6:
                    cand = dp[j] + proper_time_1d((dt, dx))
                    if cand > dp[i]:
                        dp[i] = cand
                        prev[i] = j

        path: List[SpacetimeEvent] = []
        cur = q_idx
        while cur != -1:
            path.append(reachable[cur])
            cur = prev[cur]
        path.reverse()

        direct_tau = (
            proper_time_1d((query[0] - path[0].t, query[1] - path[0].x))
            if len(path) >= 2
            else 0.0
        )
        return path, dp[q_idx], direct_tau


# =========================================================
# 4. 速度合成層 (Einstein Velocity Addition Activation)
# =========================================================

class VelocityAdditionLayer:
    """
    SR.vadd を再帰的状態更新に用いることで、
    何回更新しても状態速度が必ず (-1, 1) に収束する相対論的活性化層。
    """

    def forward(self, u0: float, impulses: Sequence[float]) -> List[float]:
        states = [u0]
        cur = u0
        for dv in impulses:
            cur = vadd(cur, dv)
            states.append(cur)
        return states


# =========================================================
# 5. 相対論的最適化AI (Relativistic HMC vs 古典的SGD)
# =========================================================

@dataclass
class OptimizerStep:
    step: int
    x: float
    p: float
    v: float
    loss: float
    diverged: bool = False


class RelativisticHMC:
    """
    ハミルトニアン H(θ, p) = √(p² + m²) + U(θ) に基づく
    シンプレクティック・リープフロッグ最適化AI。
    速度 v = p / √(p² + m²) により、急峻な谷でも |v| < c = 1 が保証される。
    """

    def __init__(self, mass: float = 1.0, dt: float = 0.18, damping: float = 0.18):
        self.mass = mass
        self.dt = dt
        self.damping = damping

    def velocity(self, p: float) -> float:
        return p / math.sqrt(p * p + self.mass * self.mass)

    def optimize(
        self,
        potential: Callable[[float], float],
        grad: Callable[[float], float],
        x0: float,
        steps: int = 80,
    ) -> List[OptimizerStep]:
        x, p = x0, 0.0
        history = [OptimizerStep(0, x, p, self.velocity(p), potential(x))]
        for s in range(1, steps + 1):
            p -= 0.5 * self.dt * grad(x)
            p *= math.exp(-0.5 * self.damping * self.dt)
            v = self.velocity(p)
            x += self.dt * v
            p -= 0.5 * self.dt * grad(x)
            p *= math.exp(-0.5 * self.damping * self.dt)
            v = self.velocity(p)
            history.append(OptimizerStep(s, x, p, v, potential(x)))
        return history


class ClassicalMomentumSGD:
    """比較用の古典的運動量最適化: v = p / m (光速制限なし)"""

    def __init__(self, mass: float = 1.0, dt: float = 0.18, damping: float = 0.18):
        self.mass = mass
        self.dt = dt
        self.damping = damping

    def optimize(
        self,
        potential: Callable[[float], float],
        grad: Callable[[float], float],
        x0: float,
        steps: int = 80,
    ) -> List[OptimizerStep]:
        x, p = x0, 0.0
        history = [OptimizerStep(0, x, p, 0.0, potential(x))]
        diverged = False
        for s in range(1, steps + 1):
            if diverged:
                history.append(OptimizerStep(s, float("inf"), float("inf"), float("inf"), float("inf"), True))
                continue
            try:
                p -= 0.5 * self.dt * grad(x)
                p *= math.exp(-0.5 * self.damping * self.dt)
                v = p / self.mass
                x += self.dt * v
                if not math.isfinite(x) or abs(x) > 1e6:
                    raise OverflowError
                p -= 0.5 * self.dt * grad(x)
                p *= math.exp(-0.5 * self.damping * self.dt)
                v = p / self.mass
                loss = potential(x)
                if not math.isfinite(loss) or not math.isfinite(v):
                    raise OverflowError
                history.append(OptimizerStep(s, x, p, v, loss))
            except OverflowError:
                diverged = True
                history.append(OptimizerStep(s, float("inf"), float("inf"), float("inf"), float("inf"), True))
        return history


# =========================================================
# 6. Lean 4 定理の自動数値監査
# =========================================================

def verify_theorems(trials: int = 5000, seed: int = 42) -> List[Tuple[str, float, bool]]:
    rng = random.Random(seed)
    errs = {name: 0.0 for name in [
        "γ_pos", "γ_sq", "one_le_γ", "interval_invariant", "boost_inverse",
        "light_invariant", "time_dilation", "length_contraction",
        "vadd_subluminal", "vadd_light", "boost_comp",
        "energy_momentum", "rest_energy", "twin_paradox",
    ]}
    ok = {name: True for name in errs}

    for _ in range(trials):
        u = rng.uniform(-0.98, 0.98)
        v = rng.uniform(-0.98, 0.98)
        t = rng.uniform(-10.0, 10.0)
        x = rng.uniform(-10.0, 10.0)
        m = rng.uniform(0.01, 20.0)
        e = (t, x)
        g = gamma(v)

        if not (g > 0.0):
            ok["γ_pos"] = False
        errs["γ_sq"] = max(errs["γ_sq"], abs(g * g - 1.0 / (1.0 - v * v)))
        if g < 1.0 - 1e-12:
            ok["one_le_γ"] = False

        errs["interval_invariant"] = max(errs["interval_invariant"], abs(interval(boost(v, e)) - interval(e)))
        rt = boost(-v, boost(v, e))
        errs["boost_inverse"] = max(errs["boost_inverse"], math.hypot(rt[0] - t, rt[1] - x))

        lb = boost(v, (t, t))
        errs["light_invariant"] = max(errs["light_invariant"], abs(lb[0] - lb[1]))
        errs["time_dilation"] = max(errs["time_dilation"], abs(boost(-v, (t, 0.0))[0] - g * t))

        L0 = boost(v, (0.0, x))[1]
        errs["length_contraction"] = max(errs["length_contraction"], abs(x - L0 / g))

        w = vadd(u, v)
        if not (abs(w) < 1.0):
            ok["vadd_subluminal"] = False
        errs["vadd_light"] = max(errs["vadd_light"], abs(vadd(1.0, v) - 1.0))

        b1 = boost(u, boost(v, e))
        b2 = boost(w, e)
        errs["boost_comp"] = max(errs["boost_comp"], math.hypot(b1[0] - b2[0], b1[1] - b2[1]))

        errs["energy_momentum"] = max(errs["energy_momentum"], abs(energy(m, v) ** 2 - momentum(m, v) ** 2 - m * m))
        errs["rest_energy"] = max(errs["rest_energy"], abs(energy(m, 0.0) - m))

        def make_future_causal() -> Tuple[float, float, float, float]:
            r = rng.uniform(0.0, 5.0)
            theta = rng.uniform(0.0, math.pi)
            phi = rng.uniform(0.0, 2.0 * math.pi)
            return (
                r + rng.uniform(0.0, 5.0),
                r * math.sin(theta) * math.cos(phi),
                r * math.sin(theta) * math.sin(phi),
                r * math.cos(theta),
            )

        a3, b3 = make_future_causal(), make_future_causal()
        sum3 = (a3[0] + b3[0], a3[1] + b3[1], a3[2] + b3[2], a3[3] + b3[3])
        diff = (proper_time_3d(a3) + proper_time_3d(b3)) - proper_time_3d(sum3)
        if diff > 1e-9:
            ok["twin_paradox"] = False
        errs["twin_paradox"] = max(errs["twin_paradox"], max(0.0, diff))

    return [(k, errs[k], ok[k] and errs[k] < 1e-9) for k in errs]


# =========================================================
# 7. CLI デモ実行
# =========================================================

def run_demo(observer_v: float = 0.6) -> None:
    print("=== SR-AI: 特殊相対性理論 物理AI デモ (c = 1) ===\n")

    query = (3.2, 0.2)
    events = [
        SpacetimeEvent("E0", "初期公理", -2.5, 0.0),
        SpacetimeEvent("E1", "観測データA", -1.1, -0.9),
        SpacetimeEvent("E2", "記憶B", -0.4, 0.6),
        SpacetimeEvent("E3", "中間仮説C", 1.2, -0.4),
        SpacetimeEvent("E4", "光信号D", 0.2, -2.8),
        SpacetimeEvent("E5", "空間的ノイズ", 2.5, 3.1),
    ]

    attn = RelativisticCausalAttention().attend(query, events, observer_v=observer_v)
    print(f"[1] ローレンツ不変 因果アテンション (観測者速度 v = {observer_v:.2f}c, γ = {gamma(observer_v):.3f})")
    for r in attn:
        status = "MASKED" if r.kind == "spacelike" else f"{r.weight * 100:5.1f}%"
        print(f"    {r.event.event_id} ({r.event.label:10s}) | Δs²={r.delta_s2:6.2f} | {r.kind:9s} | weight={status}")

    path, opt_tau, direct_tau = TwinParadoxPlanner().plan_optimal_path(query, events)
    print(f"\n[2] 双子のパラドックス最適因果経路 (SR.twin_paradox)")
    print(f"    最適ルート: {' -> '.join(e.event_id for e in path)}")
    print(f"    累積固有時間 Στ = {opt_tau:.4f} <= 直線固有時間 τ_direct = {direct_tau:.4f}")

    # Steep quartic potential where classical momentum explodes
    steep_u = lambda x: 0.08 * x**4 - 0.5 * x**2 + 0.15 * x
    steep_du = lambda x: 0.32 * x**3 - x + 0.15
    sr_hist = RelativisticHMC(mass=1.0, dt=0.22, damping=0.18).optimize(steep_u, steep_du, x0=-3.4, steps=60)
    cl_hist = ClassicalMomentumSGD(mass=1.0, dt=0.22, damping=0.18).optimize(steep_u, steep_du, x0=-3.4, steps=60)
    sr_end, cl_end = sr_hist[-1], cl_hist[-1]
    sr_max_v = max(abs(s.v) for s in sr_hist)
    print(f"\n[3] 物理最適化AI比較 (急峻な谷 U(θ) = 0.08θ⁴ - 0.5θ² + 0.15θ)")
    print(f"    相対論的HMC:  最終 θ={sr_end.x:7.4f}, 損失 U={sr_end.loss:7.4f}, 最大|v|={sr_max_v:.4f}c (< 1.0)")
    if cl_end.diverged:
        print("    古典的SGD:    発散! (光速制限がないためオーバーフロー)")
    else:
        print(f"    古典的SGD:    最終 θ={cl_end.x:7.4f}, 損失 U={cl_end.loss:7.4f}")

    print("\n[4] Lean 4 全14定理 数値監査 (5,000回ランダムテスト)")
    results = verify_theorems(trials=5000)
    passed = sum(1 for _, _, p in results if p)
    for name, err, is_ok in results:
        print(f"    SR.{name:20s} | max_err={err:.2e} | {'PASS' if is_ok else 'FAIL'}")
    print(f"\n結果: {passed}/{len(results)} 定理 PASS")


def main() -> None:
    parser = argparse.ArgumentParser(description="SR-AI: 特殊相対性理論 物理AI")
    parser.add_argument("--v", type=float, default=0.6, help="観測者ブースト速度 (-1 < v < 1)")
    args = parser.parse_args()
    run_demo(observer_v=args.v)


if __name__ == "__main__":
    main()
