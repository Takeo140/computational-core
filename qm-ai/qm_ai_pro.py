#!/usr/bin/env python3
"""
QM-AI Pro v3: 量子力学 物理AIエンジン (ℏ = 1, 実用版)

Lean 4 `namespace QM` (QuantumMechanics.lean) をカーネルとした
外部ライブラリ不要の Python 3 実装。

搭載機能:
  - 1量子ビット厳密閉形式発展 (evolve_qubit) & 任意 N 状態高次ユニタリ発展 (evolve_unitary_general)
  - ボルン則測定・正規直交基底サンプリング (Σp = 1)
  - 厳密 Parameter-Shift Rule による Born Machine 高速学習
  - ロバートソン不確定性関係 (½|⟨[A,B]⟩| ≤ ΔA·ΔB) & パウリ代数の大規模ランダム監査
  - 厳密対角化（ヤコビ法）による任意エルミート系の時間発展
  - n 量子ビット状態ベクトル、Bell 状態・CHSH・エンタングルメントエントロピー
  - デコヒーレンス（振幅減衰・位相緩和の Kraus チャネル）
  - VQE（横磁場イジング模型）と多量子ビット Born Machine

v3 の変更:
  - 入力検証（次元・エルミート性・量子ビット番号・確率分布・有限値）
  - 随伴微分法による高速な勾配、行列を作らない VQE（n ≤ 14）、Lanczos 法
  - 有限ショット測定、JSON を出力するサブコマンド CLI

使い方:
  python3 qm_ai_pro.py demo
  python3 qm_ai_pro.py vqe --qubits 8 --layers 3 --J 1.0 --h 0.5
  python3 qm_ai_pro.py born 0.5 0 0 0.5 --shots 10000
  python3 qm_ai_pro.py evolve problem.json      # {"H": [[...]], "psi": [...], "t": 1.0}
  python3 qm_ai_pro.py verify --trials 500
"""

from __future__ import annotations

import argparse
import cmath
import json
import math
import random
import sys
from typing import List, Sequence, Tuple

Vec = List[complex]
Mat = List[List[complex]]

SIGMA_X: Mat = [[0, 1], [1, 0]]
SIGMA_Y: Mat = [[0, -1j], [1j, 0]]
SIGMA_Z: Mat = [[1, 0], [0, -1]]
EYE_2: Mat = [[1, 0], [0, 1]]


MAX_QUBITS = 14


def _check_square(A: Mat, dim: int | None = None) -> int:
    n = len(A)
    if n == 0 or any(len(row) != n for row in A):
        raise ValueError("行列は空でない正方行列である必要があります")
    if dim is not None and n != dim:
        raise ValueError(f"次元が一致しません: 行列 {n}, 状態 {dim}")
    if not all(cmath.isfinite(x) for row in A for x in row):
        raise ValueError("行列に NaN または無限大があります")
    return n


def _num_qubits(length: int) -> int:
    n = length.bit_length() - 1
    if length < 2 or length != 1 << n:
        raise ValueError(f"長さは 2 以上の 2 の冪である必要があります: {length}")
    if n > MAX_QUBITS:
        raise ValueError(f"量子ビット数は {MAX_QUBITS} 以下にしてください")
    return n


def _check_qubit(q: int, n: int) -> None:
    if not 0 <= q < n:
        raise ValueError(f"量子ビット番号 {q} は範囲 0..{n - 1} の外です")


def inner(u: Vec, v: Vec) -> complex:
    if len(u) != len(v):
        raise ValueError(f"ベクトルの長さが違います: {len(u)} と {len(v)}")
    return sum(ui.conjugate() * vi for ui, vi in zip(u, v))


def norm(u: Vec) -> float:
    return math.sqrt(max(0.0, inner(u, u).real))


def normalize(u: Vec) -> Vec:
    n = norm(u)
    if not math.isfinite(n):
        raise ValueError("状態に NaN または無限大があります")
    if n < 1e-15:
        raise ValueError("ゼロベクトルは規格化できません")
    return [x / n for x in u]


def mat_vec(A: Mat, v: Vec) -> Vec:
    if any(len(row) != len(v) for row in A):
        raise ValueError("行列とベクトルの次元が一致しません")
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mat_mul(A: Mat, B: Mat) -> Mat:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_sub(A: Mat, B: Mat) -> Mat:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def is_hermitian(A: Mat, tol: float = 1e-12) -> bool:
    n = len(A)
    if any(len(row) != n for row in A):
        return False
    return all(abs(A[i][j] - A[j][i].conjugate()) <= tol for i in range(n) for j in range(n))


def expect(A: Mat, psi: Vec) -> complex:
    return inner(psi, mat_vec(A, psi))


def std_dev(A: Mat, psi: Vec) -> float:
    e = expect(A, psi)
    av = mat_vec(A, psi)
    return norm([av[i] - e * psi[i] for i in range(len(psi))])


def commutator(A: Mat, B: Mat) -> Mat:
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def robertson_check(A: Mat, B: Mat, psi: Vec) -> Tuple[float, float, bool]:
    lhs = abs(expect(commutator(A, B), psi)) / 2.0
    rhs = std_dev(A, psi) * std_dev(B, psi)
    return lhs, rhs, lhs <= rhs + 1e-12 * max(1.0, rhs)


def born_probs(basis: Sequence[Vec], psi: Vec) -> List[float]:
    return [abs(inner(b, psi)) ** 2 for b in basis]


def evolve_qubit(psi: Vec, hx: float, hy: float, hz: float, dt: float) -> Vec:
    omega = math.sqrt(hx * hx + hy * hy + hz * hz)
    if omega < 1e-15:
        return list(psi)
    c = math.cos(omega * dt)
    s = -1j * math.sin(omega * dt) / omega
    u00, u01 = c + s * hz, s * (hx - 1j * hy)
    u10, u11 = s * (hx + 1j * hy), c - s * hz
    return [u00 * psi[0] + u01 * psi[1], u10 * psi[0] + u11 * psi[1]]


def jacobi_eigh(H: Mat, tol: float = 1e-13, max_sweeps: int = 100) -> Tuple[List[float], Mat]:
    """複素エルミート行列のヤコビ対角化。戻り値 (固有値, V) で V の列が固有ベクトル。
    許容誤差は行列の大きさに対する相対値。収束しなければ例外"""
    _check_square(H)
    scale = math.sqrt(sum(abs(x) ** 2 for row in H for x in row))
    if not is_hermitian(H, 1e-10 * max(1.0, scale)):
        raise ValueError("H はエルミートである必要があります")
    n = len(H)
    A = [[complex(x) for x in row] for row in H]
    V = [[complex(i == j) for j in range(n)] for i in range(n)]
    limit = (tol * scale) ** 2
    for _ in range(max_sweeps + 1):
        if sum(abs(A[i][j]) ** 2 for i in range(n) for j in range(n) if i != j) <= limit:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-300:
                    continue
                phase = apq / abs(apq)
                th = 0.5 * math.atan2(2 * abs(apq), (A[q][q] - A[p][p]).real)
                c, s = math.cos(th), math.sin(th)
                for M in (A, V):  # 右からユニタリを掛ける
                    for k in range(n):
                        mp, mq = M[k][p], M[k][q]
                        M[k][p] = c * mp - s * phase.conjugate() * mq
                        M[k][q] = s * phase * mp + c * mq
                for k in range(n):  # 左から共役転置を掛ける
                    ap, aq = A[p][k], A[q][k]
                    A[p][k] = c * ap - s * phase * aq
                    A[q][k] = s * phase.conjugate() * ap + c * aq
    else:
        raise ArithmeticError("ヤコビ法が収束しませんでした")
    return [A[i][i].real for i in range(n)], V


def evolve_exact(psi: Vec, H: Mat, t: float, eig=None) -> Vec:
    """exp(-iHt)ψ。規格化はしないので、ノルム誤差がそのまま測定できる"""
    vals, V = eig or jacobi_eigh(H)
    n = len(psi)
    _check_square(H, n)
    coef = [sum(V[i][k].conjugate() * psi[i] for i in range(n)) * cmath.exp(-1j * vals[k] * t) for k in range(n)]
    return [sum(V[i][k] * coef[k] for k in range(n)) for i in range(n)]


def evolve_unitary_general(psi: Vec, H: Mat, dt: float, order: int = 12) -> Vec:
    """テイラー展開版。‖H‖·dt ≤ 0.5 になるよう自動で時間を分割する。誤差を隠さないため規格化しない"""
    _check_square(H, len(psi))
    if not is_hermitian(H, 1e-10 * max(1.0, max(abs(x) for row in H for x in row))):
        raise ValueError("H はエルミートである必要があります")
    bound = max(sum(abs(x) for x in row) for row in H) * abs(dt)
    if not math.isfinite(bound) or bound > 5e4:
        raise ValueError("‖H‖·dt が大きすぎます。evolve_exact を使ってください")
    steps = max(1, math.ceil(bound / 0.5))
    out = list(psi)
    for _ in range(steps):
        term = list(out)
        for k in range(1, order + 1):
            coef = (-1j * dt / steps) / k
            term = [coef * x for x in mat_vec(H, term)]
            out = [o + x for o, x in zip(out, term)]
    return out


def train_born_parameter_shift(target_p0: float = 0.85, steps: int = 80, lr: float = 0.65) -> Tuple[Vec, float, List[float]]:
    """厳密な Parameter-Shift Rule による Born Machine 学習。
    解析解は θ = 2·acos(√p0)。勾配学習の実演用で、p0 が 0 や 1 の近くでは収束が遅い"""
    if not 0.0 <= target_p0 <= 1.0:
        raise ValueError("target_p0 は 0 以上 1 以下にしてください")
    def p0_fn(th: float) -> float:
        p = evolve_qubit([1.0 + 0j, 0.0 + 0j], 0.0, 0.5, 0.0, th)
        return abs(p[0]) ** 2

    theta = math.pi / 3.0
    losses: List[float] = []
    shift = math.pi / 2.0
    for _ in range(steps):
        p0 = p0_fn(theta)
        err = p0 - target_p0
        losses.append(err * err)
        dp0 = (p0_fn(theta + shift) - p0_fn(theta - shift)) / 2.0
        theta -= lr * (2.0 * err * dp0)
    final_psi = evolve_qubit([1.0 + 0j, 0.0 + 0j], 0.0, 0.5, 0.0, theta)
    return final_psi, theta, losses


# =====================================================================
# 発展 1: n 量子ビット状態ベクトル・エンタングルメント
#   量子ビット 0 が最上位ビット
# =====================================================================
INV2 = 1.0 / math.sqrt(2.0)
HADAMARD: Mat = [[INV2, INV2], [INV2, -INV2]]


def zero_state(n: int) -> Vec:
    return [1.0 + 0j] + [0j] * (2 ** n - 1)


def apply_gate(psi: Vec, U: Mat, q: int, n: int) -> Vec:
    if len(psi) != 1 << n:
        raise ValueError("状態の長さが量子ビット数と一致しません")
    _check_qubit(q, n)
    out, bit = list(psi), 1 << (n - 1 - q)
    for i in range(len(psi)):
        if not i & bit:
            a, b = psi[i], psi[i | bit]
            out[i] = U[0][0] * a + U[0][1] * b
            out[i | bit] = U[1][0] * a + U[1][1] * b
    return out


def apply_cnot(psi: Vec, control: int, target: int, n: int) -> Vec:
    if len(psi) != 1 << n:
        raise ValueError("状態の長さが量子ビット数と一致しません")
    _check_qubit(control, n)
    _check_qubit(target, n)
    if control == target:
        raise ValueError("制御と標的は別の量子ビットにしてください")
    cb, tb = 1 << (n - 1 - control), 1 << (n - 1 - target)
    return [psi[i ^ tb] if i & cb else psi[i] for i in range(len(psi))]


def ry(theta: float) -> Mat:
    c, s = math.cos(theta / 2), math.sin(theta / 2)
    return [[c, -s], [s, c]]


def kron(A: Mat, B: Mat) -> Mat:
    return [[a * b for a in ra for b in rb] for ra in A for rb in B]


def chsh_value(psi: Vec) -> float:
    """最適測定角での CHSH 値。古典限界 2、Tsirelson 限界 2√2"""
    A0, A1 = SIGMA_Z, SIGMA_X
    B0 = [[INV2 * (SIGMA_Z[i][j] + SIGMA_X[i][j]) for j in range(2)] for i in range(2)]
    B1 = [[INV2 * (SIGMA_Z[i][j] - SIGMA_X[i][j]) for j in range(2)] for i in range(2)]
    E = lambda A, B: expect(kron(A, B), psi).real
    return E(A0, B0) + E(A0, B1) + E(A1, B0) - E(A1, B1)


def entanglement_entropy_2q(psi: Vec) -> float:
    """2 量子ビット純粋状態のエンタングルメントエントロピー (ebit)"""
    a, b, c, d = normalize(psi)
    disc = math.sqrt(max(0.0, 1.0 - 4.0 * abs(a * d - b * c) ** 2))
    return -sum(p * math.log2(p) for p in ((1 + disc) / 2, (1 - disc) / 2) if p > 1e-15)


# =====================================================================
# 発展 2: 開放量子系（Kraus 表現のデコヒーレンス）
#   注: 開放系は Lean 側のユニタリ発展定理の対象外
# =====================================================================
def dagger(A: Mat) -> Mat:
    return [[A[j][i].conjugate() for j in range(len(A))] for i in range(len(A[0]))]


def density(psi: Vec) -> Mat:
    return [[a * b.conjugate() for b in psi] for a in psi]


def apply_channel(rho: Mat, kraus: Sequence[Mat]) -> Mat:
    n = len(rho)
    out = [[0j] * n for _ in range(n)]
    for K in kraus:
        M = mat_mul(mat_mul(K, rho), dagger(K))
        out = [[out[i][j] + M[i][j] for j in range(n)] for i in range(n)]
    return out


def amplitude_damping(g: float) -> List[Mat]:
    if not 0.0 <= g <= 1.0:
        raise ValueError("g は確率（0〜1）です")
    return [[[1, 0], [0, math.sqrt(1 - g)]], [[0, math.sqrt(g)], [0, 0]]]


def dephasing(p: float) -> List[Mat]:
    if not 0.0 <= p <= 1.0:
        raise ValueError("p は確率（0〜1）です")
    a, b = math.sqrt(1 - p), math.sqrt(p)
    return [[[a, 0], [0, a]], [[b, 0], [0, -b]]]


def purity(rho: Mat) -> float:
    return sum(abs(x) ** 2 for row in rho for x in row)


# =====================================================================
# 発展 3: 変分量子固有値ソルバー (VQE) ・多量子ビット Born Machine
# =====================================================================
def ising_hamiltonian(n: int, J: float = 1.0, h: float = 1.0) -> Mat:
    """横磁場イジング鎖 H = -J Σ Z_i Z_{i+1} - h Σ X_i（開放端、密行列。小さい n 向け）"""
    dim = 2 ** n
    cols = [ising_apply([complex(i == k) for i in range(dim)], J, h) for k in range(dim)]
    return [[cols[k][i] for k in range(dim)] for i in range(dim)]


def ising_apply(psi: Vec, J: float = 1.0, h: float = 1.0) -> Vec:
    """行列を作らずに Hψ を計算する"""
    n = _num_qubits(len(psi))
    out = []
    for i in range(len(psi)):
        # 隣り合うビットが異なる結合の数から Σ Z_i Z_{i+1} を求める
        zz = (n - 1) - 2 * bin((i ^ (i >> 1)) & ((1 << (n - 1)) - 1)).count("1")
        value = -J * zz * psi[i]
        for q in range(n):
            value -= h * psi[i ^ (1 << q)]
        out.append(value)
    return out


def ansatz(params: Sequence[float], n: int, layers: int) -> Vec:
    if len(params) != n * (layers + 1):
        raise ValueError(f"パラメータ数は {n * (layers + 1)} 個です")
    psi, k = zero_state(n), 0
    for layer in range(layers + 1):
        for q in range(n):
            psi = apply_gate(psi, ry(params[k]), q, n)
            k += 1
        if layer < layers:
            for q in range(n - 1):
                psi = apply_cnot(psi, q, q + 1, n)
    return psi


def adjoint_gradient(params: Sequence[float], n: int, layers: int, psi: Vec, lam: Vec) -> List[float]:
    """随伴微分法。psi = ansatz(params)、lam = ∂loss/∂ψ*。
    戻り値は 2 Re⟨lam|∂ψ/∂θ_k⟩。回路を逆向きに 1 回たどるだけで全成分が厳密に求まる"""
    grad, k = [0.0] * len(params), len(params)
    for layer in range(layers, -1, -1):
        if layer < layers:
            for q in range(n - 2, -1, -1):
                psi, lam = apply_cnot(psi, q, q + 1, n), apply_cnot(lam, q, q + 1, n)
        for q in range(n - 1, -1, -1):
            k -= 1
            psi = apply_gate(psi, ry(-params[k]), q, n)
            dpsi = apply_gate(psi, ry(params[k] + math.pi), q, n)  # = 2 ∂RY/∂θ
            grad[k] = inner(lam, dpsi).real
            lam = apply_gate(lam, ry(-params[k]), q, n)
    return grad


def adam_minimize(loss_and_grad, x: List[float], steps: int, lr: float, tol: float = 0.0) -> Tuple[List[float], List[float]]:
    m, v, hist = [0.0] * len(x), [0.0] * len(x), []
    for t in range(1, steps + 1):
        loss, g = loss_and_grad(x)
        hist.append(loss)
        if max(map(abs, g)) <= tol:
            break
        for i in range(len(x)):
            m[i] = 0.9 * m[i] + 0.1 * g[i]
            v[i] = 0.99 * v[i] + 0.01 * g[i] ** 2
            x[i] -= lr * (m[i] / (1 - 0.9 ** t)) / (math.sqrt(v[i] / (1 - 0.99 ** t)) + 1e-8)
    return x, hist


def shifted(x: Sequence[float], i: int, s: float) -> List[float]:
    y = list(x)
    y[i] += s
    return y


def lanczos_ground_energy(apply_h, dim: int, tol: float = 1e-10, max_iter: int = 300, seed: int = 0) -> float:
    """Lanczos 法による最小固有値。apply_h(v) = Hv（H はエルミート）"""
    rng = random.Random(seed)
    v = normalize([complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(dim)])
    prev, beta, alphas, betas, last = [0j] * dim, 0.0, [], [], math.inf
    for _ in range(min(dim, max_iter)):
        w = apply_h(v)
        a = inner(v, w).real
        w = [wi - a * vi - beta * pi for wi, vi, pi in zip(w, v, prev)]
        alphas.append(a)
        beta = norm(w)
        low = _tridiag_min(alphas, betas)
        if beta < 1e-12 or abs(last - low) < tol:
            return low
        last = low
        betas.append(beta)
        prev, v = v, [x / beta for x in w]
    if len(alphas) == dim:
        return last
    raise ArithmeticError("Lanczos 法が収束しませんでした")


def _tridiag_min(a: Sequence[float], b: Sequence[float]) -> float:
    """実対称三重対角行列の最小固有値（Sturm 列の二分法）"""
    r = [(abs(b[i - 1]) if i else 0.0) + (abs(b[i]) if i < len(a) - 1 else 0.0) for i in range(len(a))]
    lo = min(x - y for x, y in zip(a, r))
    hi = max(x + y for x, y in zip(a, r))
    for _ in range(100):
        mid, d, below = (lo + hi) / 2, 1.0, False
        for i, x in enumerate(a):
            d = x - mid - (b[i - 1] ** 2 / d if i else 0.0)
            if d <= 0:
                below = True
                break
        lo, hi = (lo, mid) if below else (mid, hi)
    return (lo + hi) / 2


def vqe(n: int = 3, layers: int = 2, steps: int = 200, seeds: int = 3,
        J: float = 1.0, h: float = 1.0) -> Tuple[float, float]:
    """(VQE の最良エネルギー, Lanczos 法による基底エネルギー)"""
    if not 2 <= n <= MAX_QUBITS or layers < 0 or steps < 1 or seeds < 1:
        raise ValueError(f"2 ≤ qubits ≤ {MAX_QUBITS}, layers ≥ 0, steps ≥ 1, seeds ≥ 1 にしてください")
    def lg(p):
        psi = ansatz(p, n, layers)
        hpsi = ising_apply(psi, J, h)
        return inner(psi, hpsi).real, adjoint_gradient(p, n, layers, psi, hpsi)
    best = math.inf
    for s in range(seeds):
        rng = random.Random(s)
        p, _ = adam_minimize(lg, [rng.uniform(-1, 1) for _ in range(n * (layers + 1))], steps, 0.08, 1e-7)
        best = min(best, lg(p)[0])
    return best, lanczos_ground_energy(lambda v: ising_apply(v, J, h), 2 ** n)


def born_machine(target: Sequence[float], layers: int = 2, steps: int = 250, seed: int = 1,
                 restarts: int = 1) -> Tuple[List[float], float]:
    """目標分布 (長さ 2^n) を学習し (学習分布, 全変動距離) を返す。
    回路の表現力には限りがあるので、全変動距離で当てはまりを確認すること"""
    n = _num_qubits(len(target))
    if any(not math.isfinite(t) or t < 0 for t in target) or abs(sum(target) - 1.0) > 1e-6:
        raise ValueError("target は非負で総和 1 の確率分布にしてください")
    if layers < 0 or steps < 1 or restarts < 1:
        raise ValueError("layers ≥ 0, steps ≥ 1, restarts ≥ 1 にしてください")
    def lg(p):
        psi = ansatz(p, n, layers)
        diff = [abs(a) ** 2 - t for a, t in zip(psi, target)]
        lam = [2 * d * a for d, a in zip(diff, psi)]
        return sum(d * d for d in diff), adjoint_gradient(p, n, layers, psi, lam)
    results = []
    for r in range(restarts):
        rng = random.Random(seed + r)
        p, _ = adam_minimize(lg, [rng.uniform(-1, 1) for _ in range(n * (layers + 1))], steps, 0.08, 1e-9)
        out = [abs(a) ** 2 for a in ansatz(p, n, layers)]
        results.append((out, 0.5 * sum(abs(a - b) for a, b in zip(out, target))))
    return min(results, key=lambda x: x[1])


def sample_counts(probs: Sequence[float], shots: int, seed: int | None = None) -> List[int]:
    """有限回の測定を模擬し、各基底の出現回数を返す"""
    if shots < 1:
        raise ValueError("shots は 1 以上にしてください")
    counts = [0] * len(probs)
    for k in random.Random(seed).choices(range(len(probs)), weights=probs, k=shots):
        counts[k] += 1
    return counts


# =====================================================================
# 数値監査: 各 Lean 定理に対応する独立な検査
# =====================================================================
def _rand_state(rng: random.Random, n: int) -> Vec:
    return normalize([complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)])


def _rand_herm(rng: random.Random, n: int) -> Mat:
    M = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
    return [[(M[i][j] + M[j][i].conjugate()) / 2 for j in range(n)] for i in range(n)]


def verify_theorems(trials: int = 500, seed: int = 99) -> List[Tuple[str, float, bool]]:
    """(定理名, 最大残差, 合否)。ランダムな 4 次元系で検査（数値検査であって証明ではない）"""
    if trials < 1:
        raise ValueError("trials は 1 以上にしてください")
    rng = random.Random(seed)
    err: dict = {}
    def rec(k: str, v: float) -> None:
        err[k] = max(err.get(k, 0.0), v)
    d = 4
    for _ in range(trials):
        psi, A, B, H = _rand_state(rng, d), _rand_herm(rng, d), _rand_herm(rng, d), _rand_herm(rng, d)
        eig = jacobi_eigh(H)
        vals, V = eig
        cols = [[V[i][k] for i in range(d)] for k in range(d)]
        rec("expect_real", abs(expect(A, psi).imag))
        rec("eigenvalue_real", max(norm([x - vals[k] * y for x, y in zip(mat_vec(H, cols[k]), cols[k])]) for k in range(d)))
        rec("eigenvector_orthogonal", max(abs(inner(cols[i], cols[j])) for i in range(d) for j in range(i)))
        lhs, rhs, _ = robertson_check(A, B, psi)
        rec("robertson", max(0.0, lhs - rhs))
        dA = [x - expect(A, psi) * y for x, y in zip(mat_vec(A, psi), psi)]
        dB = [x - expect(B, psi) * y for x, y in zip(mat_vec(B, psi), psi)]
        rec("schrodinger_robertson", max(0.0, inner(dA, dB).real ** 2 + lhs ** 2 - rhs ** 2))
        rec("prob_sum", abs(sum(born_probs(cols, psi)) - 1.0))
        t, h = rng.uniform(-3, 3), 1e-5
        rec("schrodinger_norm_const", abs(norm(evolve_exact(psi, H, t, eig)) - 1.0))
        ev = lambda s: expect(A, evolve_exact(psi, H, s, eig))
        rec("ehrenfest(差分)", abs((ev(t + h) - ev(t - h)) / (2 * h) - 1j * expect(commutator(H, A), evolve_exact(psi, H, t, eig))))
        # Tsirelson: ランダムな局所測定角とランダム 2 量子ビット状態
        obs = lambda a: [[math.cos(a), math.sin(a)], [math.sin(a), -math.cos(a)]]
        a0, a1, b0, b1 = (obs(rng.uniform(0, 2 * math.pi)) for _ in range(4))
        phi = _rand_state(rng, 4)
        S = sum(sg * expect(kron(x, y), phi).real for x, y, sg in ((a0, b0, 1), (a0, b1, 1), (a1, b0, 1), (a1, b1, -1)))
        rec("tsirelson", max(0.0, abs(S) - 2 * math.sqrt(2)))
    tol = {"ehrenfest(差分)": 1e-5}
    return [(k, v, v < tol.get(k, 1e-9)) for k, v in err.items()]


def demo(p0: float = 0.85, qubits: int = 3, trials: int = 500) -> bool:
    print("=== QM-AI Pro v3: 量子力学 物理AI ベンチマーク (ℏ = 1) ===\n")
    psi, theta, losses = train_born_parameter_shift(p0)
    print(f"[1] 1量子ビット Born Machine: 目標 p(0)={p0:.2f} → 達成 {abs(psi[0])**2:.6f} (θ={theta:.4f})")

    target = [0.4, 0.05, 0.05, 0.1, 0.1, 0.05, 0.05, 0.2]
    out, tv = born_machine(target)
    print(f"[2] 3量子ビット Born Machine: 全変動距離 {tv:.4f}")

    e_vqe, e_exact = vqe(qubits)
    print(f"[3] VQE 横磁場イジング n={qubits}: E={e_vqe:.6f} / 厳密値 {e_exact:.6f} (差 {e_vqe - e_exact:.2e})")

    bell = apply_cnot(apply_gate(zero_state(2), HADAMARD, 0, 2), 0, 1, 2)
    print(f"[4] Bell 状態: CHSH={chsh_value(bell):.6f} (古典限界 2 / Tsirelson {2*math.sqrt(2):.6f}), "
          f"エントロピー={entanglement_entropy_2q(bell):.4f} ebit")

    rho = density([INV2, INV2])
    for _ in range(20):
        rho = apply_channel(apply_channel(rho, dephasing(0.05)), amplitude_damping(0.05))
    print(f"[5] デコヒーレンス 20 ステップ: 純度={purity(rho):.4f}, |ρ01|={abs(rho[0][1]):.4f}, "
          f"tr={(rho[0][0] + rho[1][1]).real:.12f}")

    H3 = [[1.0, 0.5 - 0.2j, 0.0], [0.5 + 0.2j, -0.5, 0.3 + 0.1j], [0.0, 0.3 - 0.1j, 0.2]]
    psi3, eig = normalize([1.0 + 0j, 0.5j, -0.2 + 0.1j]), jacobi_eigh(H3)
    cur, drift = list(psi3), 0.0
    for _ in range(1000):
        cur = evolve_exact(cur, H3, 0.05, eig)
        drift = max(drift, abs(norm(cur) - 1.0))
    print(f"[6] 3状態系 1,000ステップ（規格化なし）ノルム誤差: {drift:.2e}")

    res = verify_theorems(trials=trials)
    print(f"[7] Lean 定理の数値監査 ({trials} 回): {sum(ok for _, _, ok in res)}/{len(res)} PASS")
    for name, e, ok in res:
        print(f"      {'OK ' if ok else 'NG '} {name:<26} 最大残差 {e:.2e}")
    return all(ok for _, _, ok in res)


def _to_complex(x) -> complex:
    """JSON の値: 数値、または [実部, 虚部]"""
    if isinstance(x, (int, float)):
        return complex(x)
    if isinstance(x, list) and len(x) == 2:
        return complex(x[0], x[1])
    raise ValueError(f"数値か [実部, 虚部] にしてください: {x!r}")


def run_evolve(problem: dict) -> dict:
    H = [[_to_complex(x) for x in row] for row in problem["H"]]
    psi = normalize([_to_complex(x) for x in problem["psi"]])
    _check_square(H, len(psi))
    t = float(problem["t"])
    if not math.isfinite(t):
        raise ValueError("t は有限の数にしてください")
    eig = jacobi_eigh(H)
    out = evolve_exact(psi, H, t, eig)
    return {"psi": [[z.real, z.imag] for z in out],
            "probabilities": [abs(z) ** 2 for z in out],
            "energy": expect(H, out).real,
            "eigenvalues": sorted(eig[0]),
            "norm_error": abs(norm(out) - 1.0)}


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="QM-AI Pro: 量子力学 物理AI")
    sub = parser.add_subparsers(dest="cmd")
    d = sub.add_parser("demo", help="全機能の実演と数値監査")
    d.add_argument("--p0", type=float, default=0.85)
    d.add_argument("--qubits", type=int, default=3)
    d.add_argument("--trials", type=int, default=500)
    v = sub.add_parser("vqe", help="横磁場イジング模型の基底エネルギー")
    v.add_argument("--qubits", type=int, default=4)
    v.add_argument("--layers", type=int, default=2)
    v.add_argument("--steps", type=int, default=200)
    v.add_argument("--seeds", type=int, default=3)
    v.add_argument("--J", type=float, default=1.0)
    v.add_argument("--h", type=float, default=1.0)
    b = sub.add_parser("born", help="目標分布の学習")
    b.add_argument("target", type=float, nargs="+")
    b.add_argument("--layers", type=int, default=2)
    b.add_argument("--steps", type=int, default=300)
    b.add_argument("--restarts", type=int, default=3)
    b.add_argument("--shots", type=int, default=0)
    e = sub.add_parser("evolve", help="JSON で与えた系の時間発展")
    e.add_argument("file", help="JSON ファイル（- は標準入力）")
    r = sub.add_parser("verify", help="数値監査")
    r.add_argument("--trials", type=int, default=500)
    args = parser.parse_args(argv)

    try:
        if args.cmd in (None, "demo"):
            return 0 if demo(*((args.p0, args.qubits, args.trials) if args.cmd else ())) else 1
        if args.cmd == "vqe":
            e_vqe, e0 = vqe(args.qubits, args.layers, args.steps, args.seeds, args.J, args.h)
            result = {"energy_vqe": e_vqe, "energy_exact": e0, "error": e_vqe - e0}
        elif args.cmd == "born":
            out, tv = born_machine(args.target, args.layers, args.steps, restarts=args.restarts)
            result = {"probabilities": out, "total_variation": tv}
            if args.shots:
                result["counts"] = sample_counts(out, args.shots)
        elif args.cmd == "evolve":
            if args.file == "-":
                problem = json.load(sys.stdin)
            else:
                with open(args.file, encoding="utf-8") as f:
                    problem = json.load(f)
            result = run_evolve(problem)
        else:
            res = verify_theorems(args.trials)
            print(json.dumps([{"name": k, "max_residual": x, "pass": ok} for k, x, ok in res], ensure_ascii=False, indent=2))
            return 0 if all(ok for _, _, ok in res) else 1
    except (ValueError, ArithmeticError, KeyError, TypeError, OSError) as ex:
        print(f"エラー: {ex}", file=sys.stderr)
        return 2
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
