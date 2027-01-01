#!/usr/bin/env python3
"""
SR-AI Pro v3: 特殊相対性理論 物理AIエンジン (c = 1, 実用版)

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

v3 の変更:
  - 入力検証（NaN・無限大・超光速・事象 ID の重複）
  - 大きな質量でも停止しない運動量サンプラー、微小速度でのトーマス–ウィグナー角
  - 多次元・複数チェーンの HMC（バーンイン、R-hat、有効サンプル数）
  - JSON を出力するサブコマンド CLI

使い方:
  python3 sr_ai_pro.py demo
  python3 sr_ai_pro.py boost --v 0.6 --event 1 0 0 0
  python3 sr_ai_pro.py vadd 0.9 0.9
  python3 sr_ai_pro.py wigner --v1 0.6 0 0 --v2 0 0.6 0
  python3 sr_ai_pro.py plan problem.json
      # {"query": [t,x,y,z], "events": [{"id": "A", "coord": [t,x,y,z], "value": 1.0}]}
  python3 sr_ai_pro.py verify --trials 10000
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
from dataclasses import dataclass
from typing import Callable, List, Sequence, Tuple

Vec4 = Tuple[float, float, float, float]


def _check_speed(*vs: float) -> None:
    for v in vs:
        if not abs(v) < 1.0:  # NaN もここで拒否する
            raise ValueError(f"|v| < 1 が必要です: {v}")


def _check_finite(*xs: float) -> None:
    if not all(math.isfinite(x) for x in xs):
        raise ValueError(f"有限の数が必要です: {xs}")


def gamma(v: float) -> float:
    _check_speed(v)
    return 1.0 / math.sqrt((1.0 - v) * (1.0 + v))  # |v|→1 での桁落ちを抑える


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
    """速度合成。光速 (±1) は許すが、逆向きの光速どうしは定義できない"""
    if not (abs(u) <= 1.0 and abs(v) <= 1.0) or u * v == -1.0:
        raise ValueError(f"合成できない速度です: {u}, {v}")
    return (u + v) / (1.0 + u * v)


def rapidity_chain(u0: float, impulses: Sequence[float]) -> float:
    """合成後のラピディティ φ = Σ artanh(v)。長い連鎖では v ではなく φ を状態に持つ"""
    _check_speed(u0, *impulses)
    return math.fsum(math.atanh(v) for v in (u0, *impulses))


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


def _check_events(query: Vec4, events: Sequence[SpacetimeEvent]) -> None:
    for coord in (query, *(e.coord for e in events)):
        if len(coord) != 4:
            raise ValueError("座標は (t, x, y, z) の 4 成分です")
        _check_finite(*coord)
    ids = [e.event_id for e in events]
    if len(set(ids)) != len(ids):
        raise ValueError("事象 ID が重複しています")
    if "Q" in ids:
        raise ValueError('事象 ID "Q" は照会点の予約語です')


class RelativisticCausalAttention:
    def attend(
        self,
        query: Vec4,
        events: Sequence[SpacetimeEvent],
        observer_v: float = 0.0,
    ) -> List[Tuple[SpacetimeEvent, float, float, str]]:
        _check_events(query, events)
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
    _check_events(query, events)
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
    _check_events(query, events)
    _check_finite(tau_weight, *values.values())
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
        _check_finite(mass, dt, damping)
        if mass <= 0 or dt <= 0 or damping < 0:
            raise ValueError("mass > 0, dt > 0, damping ≥ 0 が必要です")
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
    if not b2 < 1.0:
        raise ValueError("|v| < 1 が必要です")
    L = [[float(i == j) for j in range(4)] for i in range(4)]
    if b2 == 0.0:
        return L
    g = 1.0 / math.sqrt(1.0 - b2)
    L[0][0] = g
    for i in range(3):
        L[0][i + 1] = L[i + 1][0] = -g * b[i]
        for j in range(3):
            L[i + 1][j + 1] += g * g / (g + 1.0) * b[i] * b[j]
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
    cos_a = (R[1][1] + R[2][2] + R[3][3] - 1.0) / 2.0
    # 反対称部分から sin を取る。acos だけでは微小角が 0 になる
    sin_a = math.hypot(R[3][2] - R[2][3], R[1][3] - R[3][1], R[2][1] - R[1][2]) / 2.0
    return w, math.atan2(sin_a, cos_a), R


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
    """p ∝ exp(-√(p²+m²)) の厳密な棄却サンプリング。
    Laplace 提案の減衰率 a を質量に合わせて最適化するので、大きな質量でも効率が保たれる"""
    if not (math.isfinite(mass) and mass >= 0):
        raise ValueError("mass は 0 以上の有限値です")
    a = math.sqrt(2.0 / (1.0 + math.sqrt(1.0 + 4.0 * mass * mass)))
    floor = mass * math.sqrt(max(0.0, 1.0 - a * a))  # √(p²+m²) - a|p| の最小値
    while True:
        p = rng.expovariate(a)
        if rng.random() < math.exp(-(math.sqrt(p * p + mass * mass) - a * p - floor)):
            return p if rng.random() < 0.5 else -p


def hmc_sample(
    U: Callable[[float], float], dU: Callable[[float], float], x0: float,
    n: int = 4000, dt: float = 0.3, leap: int = 10, mass: float = 1.0,
    relativistic: bool = True, seed: int = 0,
) -> Tuple[List[float], float]:
    """exp(-U(x)) からのサンプリング。戻り値 (サンプル列, 受理率)"""
    _check_finite(x0, dt, mass)
    if n < 1 or leap < 1 or dt <= 0 or mass <= 0:
        raise ValueError("n ≥ 1, leap ≥ 1, dt > 0, mass > 0 が必要です")
    if not math.isfinite(U(x0)):
        raise ValueError("初期点で U が有限ではありません")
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


# =====================================================================
# 発展 3: 多次元・複数チェーンの相対論的 HMC と収束診断
# =====================================================================
@dataclass
class HMCResult:
    chains: List[List[List[float]]]  # [チェーン][サンプル][次元]
    accept_rate: float
    mean: List[float]
    var: List[float]
    rhat: List[float]  # 1.01 を超えたら未収束を疑う
    ess: List[float]   # 有効サンプル数（バッチ平均法による推定）


def hmc_sample_nd(
    U: Callable[[List[float]], float], grad: Callable[[List[float]], Sequence[float]],
    x0: Sequence[float], n: int = 2000, warmup: int = 500, chains: int = 4,
    dt: float = 0.3, leap: int = 10, mass: float = 1.0, seed: int = 0,
) -> HMCResult:
    """exp(-U(x)) から d 次元サンプリング。速度は全次元の合成で 1 未満
    (K = √(|p|²+m²))。warmup 中は受理率 約0.8 を目標に dt を調整して固定する"""
    dim = len(x0)
    _check_finite(*x0, dt, mass)
    if dim < 1 or n < 100 or warmup < 0 or chains < 2 or leap < 1 or dt <= 0 or mass <= 0:
        raise ValueError("dim ≥ 1, n ≥ 100, warmup ≥ 0, chains ≥ 2, leap ≥ 1, dt > 0, mass > 0 が必要です")
    if not math.isfinite(U(list(x0))):
        raise ValueError("初期点で U が有限ではありません")

    def momentum_draw(rng: random.Random) -> List[float]:
        # 大きさ r の密度 ∝ r^(d-1) exp(-√(r²+m²))。提案 Gamma(d, a) の棄却法
        if dim == 1:
            return [sample_relativistic_momentum(mass, rng)]
        a = math.sqrt(2.0 * mass / dim + 1.0)
        a = min(0.999, math.sqrt(2.0 / (1.0 + a * a))) if mass > 0 else 0.999
        floor = mass * math.sqrt(1.0 - a * a)
        while True:
            r = rng.gammavariate(dim, 1.0 / a)
            if rng.random() < math.exp(-(math.sqrt(r * r + mass * mass) - a * r - floor)):
                break
        z = [rng.gauss(0, 1) for _ in range(dim)]
        scale = r / math.sqrt(sum(v * v for v in z))
        return [v * scale for v in z]

    def kinetic(p):
        return math.sqrt(sum(v * v for v in p) + mass * mass)

    out, accepted = [], 0
    for c in range(chains):
        rng = random.Random(seed * 1000003 + c)
        x, step_size, samples = [float(v) for v in x0], dt, []
        for it in range(warmup + n):
            p = momentum_draw(rng)
            step = step_size * rng.uniform(0.8, 1.2)
            y, q = list(x), list(p)
            try:
                g = grad(y)
                for _ in range(leap):
                    q = [qi - 0.5 * step * gi for qi, gi in zip(q, g)]
                    k = kinetic(q)
                    y = [yi + step * qi / k for yi, qi in zip(y, q)]
                    g = grad(y)
                    q = [qi - 0.5 * step * gi for qi, gi in zip(q, g)]
                dh = U(y) + kinetic(q) - U(x) - kinetic(p)
            except (OverflowError, ValueError, ZeroDivisionError):
                dh = math.inf
            prob = 0.0 if math.isnan(dh) else math.exp(min(0.0, -dh))
            ok = rng.random() < prob
            if ok:
                x = y
            if it < warmup:
                step_size *= math.exp((prob - 0.8) / math.sqrt(it + 10))
            else:
                accepted += ok
                samples.append(x)
        out.append(samples)

    mean, var, rhat, ess = [], [], [], []
    for d in range(dim):
        cols = [[s[d] for s in ch] for ch in out]
        means = [math.fsum(col) / n for col in cols]
        grand = math.fsum(means) / chains
        within = math.fsum(math.fsum((v - m) ** 2 for v in col) / (n - 1) for col, m in zip(cols, means)) / chains
        between = n * math.fsum((m - grand) ** 2 for m in means) / (chains - 1)
        total = (n - 1) / n * within + between / n
        size = int(math.sqrt(n))
        batches = [math.fsum(col[i:i + size]) / size for col in cols for i in range(0, n - size + 1, size)]
        bmean = math.fsum(batches) / len(batches)
        long_var = size * math.fsum((b - bmean) ** 2 for b in batches) / (len(batches) - 1)
        mean.append(grand)
        var.append(total)
        rhat.append(math.sqrt(total / within) if within > 0 else math.inf)
        ess.append(min(chains * n, chains * n * total / long_var) if long_var > 0 else 0.0)
    return HMCResult(out, accepted / (chains * n), mean, var, rhat, ess)


def verify_theorems(trials: int = 10000, seed: int = 42) -> List[Tuple[str, float, bool]]:
    if trials < 1:
        raise ValueError("trials は 1 以上にしてください")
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
    if trials < 1:
        raise ValueError("trials は 1 以上にしてください")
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


def demo(observer_v: float = 0.75) -> bool:
    gamma(observer_v)
    print("=== SR-AI Pro v3: 特殊相対性理論 物理AI ベンチマーク (c = 1) ===\n")
    query: Vec4 = (3.4, 0.2, 0.1, 0.0)
    events = [
        SpacetimeEvent("E0", "初期公理", (-2.2, 0.0, 0.0, 0.0)),
        SpacetimeEvent("E1", "観測A", (-0.8, -0.7, 0.2, 0.1)),
        SpacetimeEvent("E2", "記憶B", (0.5, 0.4, -0.3, 0.2)),
        SpacetimeEvent("E3", "ノイズ", (2.6, 3.2, 0.5, 0.0)),
    ]
    att = RelativisticCausalAttention()
    a0 = {r[0].event_id: r[2] for r in att.attend(query, events, 0.0)}
    aB = {r[0].event_id: r[2] for r in att.attend(query, events, observer_v)}
    print(f"[1] 因果アテンションの不変性誤差 (v=0 vs {observer_v:.2f}c): {max(abs(a0[k] - aB[k]) for k in a0):.2e}")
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
    return all(ok for f in (verify_theorems, verify_extensions) for _, _, ok in f())


def run_plan(problem: dict) -> dict:
    query = tuple(float(x) for x in problem["query"])
    events = [SpacetimeEvent(str(e["id"]), str(e.get("label", e["id"])), tuple(float(x) for x in e["coord"]))
              for e in problem["events"]]
    values = {str(e["id"]): float(e.get("value", 0.0)) for e in problem["events"]}
    path, tau, direct = twin_paradox_plan_3d(query, events)
    chain, score = causal_chain_plan(query, events, values, float(problem.get("tau_weight", 0.0)))
    attention = RelativisticCausalAttention().attend(query, events, float(problem.get("observer_v", 0.0)))
    return {"longest_proper_time": {"path": path, "tau": tau, "direct_tau": direct},
            "value_chain": {"path": chain, "score": score},
            "attention": [{"id": e.event_id, "interval2": s2, "weight": w, "kind": k} for e, s2, w, k in attention]}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="SR-AI Pro: 特殊相対性理論 物理AI")
    sub = parser.add_subparsers(dest="cmd")
    d = sub.add_parser("demo", help="全機能の実演と数値監査")
    d.add_argument("--v", type=float, default=0.75)
    b = sub.add_parser("boost", help="事象のローレンツ変換")
    b.add_argument("--v", type=float, nargs="+", required=True, help="1 個 (x 方向) か 3 個")
    b.add_argument("--event", type=float, nargs=4, required=True, metavar=("t", "x", "y", "z"))
    a = sub.add_parser("vadd", help="同一直線上の速度合成")
    a.add_argument("speeds", type=float, nargs="+")
    w = sub.add_parser("wigner", help="トーマス–ウィグナー回転")
    w.add_argument("--v1", type=float, nargs=3, required=True)
    w.add_argument("--v2", type=float, nargs=3, required=True)
    p = sub.add_parser("plan", help="JSON の事象から因果経路を計画")
    p.add_argument("file", help="JSON ファイル（- は標準入力）")
    r = sub.add_parser("verify", help="数値監査")
    r.add_argument("--trials", type=int, default=10000)
    args = parser.parse_args(argv)

    try:
        if args.cmd in (None, "demo"):
            return 0 if demo(args.v if args.cmd else 0.75) else 1
        if args.cmd == "boost":
            if len(args.v) not in (1, 3):
                raise ValueError("--v は 1 個か 3 個です")
            _check_finite(*args.event)
            v = args.v if len(args.v) == 3 else [args.v[0], 0.0, 0.0]
            out = mat4_vec(lorentz_matrix(*v), args.event)
            result = {"event": out, "interval2": interval_3d(out)}
        elif args.cmd == "vadd":
            _check_speed(*args.speeds)
            phi = rapidity_chain(0.0, args.speeds)
            result = {"v": math.tanh(phi), "rapidity": phi}
        elif args.cmd == "wigner":
            vel, angle, _ = thomas_wigner(tuple(args.v1), tuple(args.v2))
            result = {"w": vel, "angle_deg": math.degrees(angle)}
        elif args.cmd == "plan":
            if args.file == "-":
                problem = json.load(sys.stdin)
            else:
                with open(args.file, encoding="utf-8") as f:
                    problem = json.load(f)
            result = run_plan(problem)
        else:
            res = [x for f in (verify_theorems, verify_extensions) for x in f(args.trials)]
            print(json.dumps([{"name": k, "max_error": e, "pass": ok} for k, e, ok in res], ensure_ascii=False, indent=2))
            return 0 if all(ok for _, _, ok in res) else 1
    except (ValueError, ArithmeticError, KeyError, TypeError, OSError) as ex:
        print(f"エラー: {ex}", file=sys.stderr)
        return 2
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
