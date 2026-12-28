#!/usr/bin/env python3
"""
QM-AI Pro: 量子力学 単独・高性能 物理AIエンジン (ℏ = 1)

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
"""

from __future__ import annotations

import argparse
import cmath
import math
import random
from typing import List, Sequence, Tuple

Vec = List[complex]
Mat = List[List[complex]]

SIGMA_X: Mat = [[0, 1], [1, 0]]
SIGMA_Y: Mat = [[0, -1j], [1j, 0]]
SIGMA_Z: Mat = [[1, 0], [0, -1]]
EYE_2: Mat = [[1, 0], [0, 1]]


def inner(u: Vec, v: Vec) -> complex:
    return sum(ui.conjugate() * vi for ui, vi in zip(u, v))


def norm(u: Vec) -> float:
    return math.sqrt(max(0.0, inner(u, u).real))


def normalize(u: Vec) -> Vec:
    n = norm(u)
    if n < 1e-15:
        raise ValueError("ゼロベクトルは規格化できません")
    return [x / n for x in u]


def mat_vec(A: Mat, v: Vec) -> Vec:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mat_mul(A: Mat, B: Mat) -> Mat:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_sub(A: Mat, B: Mat) -> Mat:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def is_hermitian(A: Mat, tol: float = 1e-12) -> bool:
    n = len(A)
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
    return lhs, rhs, lhs <= rhs + 1e-12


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


def jacobi_eigh(H: Mat, tol: float = 1e-14, max_sweeps: int = 100) -> Tuple[List[float], Mat]:
    """複素エルミート行列のヤコビ対角化。戻り値 (固有値, V) で V の列が固有ベクトル"""
    if not is_hermitian(H, 1e-10):
        raise ValueError("H はエルミートである必要があります")
    n = len(H)
    A = [[complex(x) for x in row] for row in H]
    V = [[complex(i == j) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        if sum(abs(A[i][j]) ** 2 for i in range(n) for j in range(n) if i != j) < tol ** 2:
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
    return [A[i][i].real for i in range(n)], V


def evolve_exact(psi: Vec, H: Mat, t: float, eig=None) -> Vec:
    """exp(-iHt)ψ。規格化はしないので、ノルム誤差がそのまま測定できる"""
    vals, V = eig or jacobi_eigh(H)
    n = len(psi)
    coef = [sum(V[i][k].conjugate() * psi[i] for i in range(n)) * cmath.exp(-1j * vals[k] * t) for k in range(n)]
    return [sum(V[i][k] * coef[k] for k in range(n)) for i in range(n)]


def evolve_unitary_general(psi: Vec, H: Mat, dt: float, order: int = 12) -> Vec:
    """テイラー展開版（‖H‖·dt が小さい場合向け）。誤差を隠さないため規格化しない"""
    out, term = list(psi), list(psi)
    for k in range(1, order + 1):
        coef = (-1j * dt) / k
        term = [coef * x for x in mat_vec(H, term)]
        out = [o + x for o, x in zip(out, term)]
    return out


def train_born_parameter_shift(target_p0: float = 0.85, steps: int = 80, lr: float = 0.65) -> Tuple[Vec, float, List[float]]:
    """厳密な Parameter-Shift Rule による Born Machine 学習"""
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
    out, bit = list(psi), 1 << (n - 1 - q)
    for i in range(len(psi)):
        if not i & bit:
            a, b = psi[i], psi[i | bit]
            out[i] = U[0][0] * a + U[0][1] * b
            out[i | bit] = U[1][0] * a + U[1][1] * b
    return out


def apply_cnot(psi: Vec, control: int, target: int, n: int) -> Vec:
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
    a, b, c, d = psi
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
    return [[[1, 0], [0, math.sqrt(1 - g)]], [[0, math.sqrt(g)], [0, 0]]]


def dephasing(p: float) -> List[Mat]:
    a, b = math.sqrt(1 - p), math.sqrt(p)
    return [[[a, 0], [0, a]], [[b, 0], [0, -b]]]


def purity(rho: Mat) -> float:
    return sum(abs(x) ** 2 for row in rho for x in row)


# =====================================================================
# 発展 3: 変分量子固有値ソルバー (VQE) ・多量子ビット Born Machine
# =====================================================================
def ising_hamiltonian(n: int, J: float = 1.0, h: float = 1.0) -> Mat:
    """横磁場イジング鎖 H = -J Σ Z_i Z_{i+1} - h Σ X_i（開放端）"""
    dim = 2 ** n
    H = [[0j] * dim for _ in range(dim)]
    for i in range(dim):
        z = [1 - 2 * ((i >> (n - 1 - q)) & 1) for q in range(n)]
        H[i][i] = -J * sum(z[q] * z[q + 1] for q in range(n - 1))
        for q in range(n):
            H[i][i ^ (1 << q)] += -h
    return H


def ansatz(params: Sequence[float], n: int, layers: int) -> Vec:
    psi, k = zero_state(n), 0
    for layer in range(layers + 1):
        for q in range(n):
            psi = apply_gate(psi, ry(params[k]), q, n)
            k += 1
        if layer < layers:
            for q in range(n - 1):
                psi = apply_cnot(psi, q, q + 1, n)
    return psi


def adam_minimize(loss_and_grad, x: List[float], steps: int, lr: float) -> Tuple[List[float], List[float]]:
    m, v, hist = [0.0] * len(x), [0.0] * len(x), []
    for t in range(1, steps + 1):
        loss, g = loss_and_grad(x)
        hist.append(loss)
        for i in range(len(x)):
            m[i] = 0.9 * m[i] + 0.1 * g[i]
            v[i] = 0.99 * v[i] + 0.01 * g[i] ** 2
            x[i] -= lr * (m[i] / (1 - 0.9 ** t)) / (math.sqrt(v[i] / (1 - 0.99 ** t)) + 1e-8)
    return x, hist


def shifted(x: Sequence[float], i: int, s: float) -> List[float]:
    y = list(x)
    y[i] += s
    return y


def vqe(n: int = 3, layers: int = 2, steps: int = 200, seeds: int = 3) -> Tuple[float, float]:
    """(VQE の最良エネルギー, 厳密な基底エネルギー)"""
    H = ising_hamiltonian(n)
    energy = lambda p: expect(H, ansatz(p, n, layers)).real
    def lg(p):
        g = [(energy(shifted(p, i, math.pi / 2)) - energy(shifted(p, i, -math.pi / 2))) / 2 for i in range(len(p))]
        return energy(p), g
    best = math.inf
    for s in range(seeds):
        rng = random.Random(s)
        p, _ = adam_minimize(lg, [rng.uniform(-1, 1) for _ in range(n * (layers + 1))], steps, 0.08)
        best = min(best, energy(p))
    return best, min(jacobi_eigh(H)[0])


def born_machine(target: Sequence[float], layers: int = 2, steps: int = 250, seed: int = 1) -> Tuple[List[float], float]:
    """任意の目標分布 (長さ 2^n) を学習。確率に対する parameter-shift は厳密"""
    n = len(target).bit_length() - 1
    probs = lambda p: [abs(a) ** 2 for a in ansatz(p, n, layers)]
    def lg(p):
        cur = probs(p)
        diff = [c - t for c, t in zip(cur, target)]
        g = []
        for i in range(len(p)):
            plus, minus = probs(shifted(p, i, math.pi / 2)), probs(shifted(p, i, -math.pi / 2))
            g.append(sum(2 * d * (a - b) / 2 for d, a, b in zip(diff, plus, minus)))
        return sum(d * d for d in diff), g
    rng = random.Random(seed)
    p, _ = adam_minimize(lg, [rng.uniform(-1, 1) for _ in range(n * (layers + 1))], steps, 0.08)
    out = probs(p)
    return out, 0.5 * sum(abs(a - b) for a, b in zip(out, target))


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


def main() -> None:
    parser = argparse.ArgumentParser(description="QM-AI Pro: 量子力学 物理AI")
    parser.add_argument("--p0", type=float, default=0.85, help="目標確率 p(0)")
    parser.add_argument("--qubits", type=int, default=3, choices=range(2, 5), help="VQE の量子ビット数")
    parser.add_argument("--trials", type=int, default=500, help="数値監査の試行回数")
    args = parser.parse_args()
    if not 0.0 <= args.p0 <= 1.0:
        parser.error("--p0 は 0 以上 1 以下")

    print("=== QM-AI Pro v2: 量子力学 物理AI ベンチマーク (ℏ = 1) ===\n")
    psi, theta, losses = train_born_parameter_shift(args.p0)
    print(f"[1] 1量子ビット Born Machine: 目標 p(0)={args.p0:.2f} → 達成 {abs(psi[0])**2:.6f} (θ={theta:.4f})")

    target = [0.4, 0.05, 0.05, 0.1, 0.1, 0.05, 0.05, 0.2]
    out, tv = born_machine(target)
    print(f"[2] 3量子ビット Born Machine: 全変動距離 {tv:.4f}")

    e_vqe, e_exact = vqe(args.qubits)
    print(f"[3] VQE 横磁場イジング n={args.qubits}: E={e_vqe:.6f} / 厳密値 {e_exact:.6f} (差 {e_vqe - e_exact:.2e})")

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

    res = verify_theorems(trials=args.trials)
    print(f"[7] Lean 定理の数値監査 ({args.trials} 回): {sum(ok for _, _, ok in res)}/{len(res)} PASS")
    for name, e, ok in res:
        print(f"      {'OK ' if ok else 'NG '} {name:<26} 最大残差 {e:.2e}")


if __name__ == "__main__":
    main()
