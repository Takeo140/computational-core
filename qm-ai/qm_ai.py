#!/usr/bin/env python3
"""
QM-AI: 最小構成の量子物理AI (Lean 4 `namespace QM` 準拠, ℏ = 1)

外部ライブラリ不要。以下のみで構成:
  1. 1量子ビット〜N状態の純粋状態 (‖ψ‖ = 1)
  2. エルミートハミルトニアンによるユニタリ時間発展 (‖ψ(t)‖ = 1 保存)
  3. ボルン則による確率出力 (Σ |⟨bᵢ, ψ⟩|² = 1)
  4. ロバートソン不確定性関係のリアルタイム監査 (ΔA·ΔB ≥ ½|⟨[A,B]⟩|)
  5. パウリ行列 (σx, σy, σz) と [σx, σy] = 2i σz の検証
"""

from __future__ import annotations

import argparse
import cmath
import math
from typing import List, Sequence, Tuple

Vec = List[complex]
Mat = List[List[complex]]

# パウリ行列 (QM.σx, QM.σy, QM.σz)
SIGMA_X: Mat = [[0, 1], [1, 0]]
SIGMA_Y: Mat = [[0, -1j], [1j, 0]]
SIGMA_Z: Mat = [[1, 0], [0, -1]]
EYE_2: Mat = [[1, 0], [0, 1]]


# =========================================================
# 基本線形代数 (複素内積空間 H)
# =========================================================

def inner(u: Vec, v: Vec) -> complex:
    """⟨u, v⟩ = Σ conj(uᵢ) * vᵢ"""
    return sum(ui.conjugate() * vi for ui, vi in zip(u, v))


def norm(u: Vec) -> float:
    return math.sqrt(max(0.0, inner(u, u).real))


def normalize(u: Vec) -> Vec:
    n = norm(u)
    if n == 0.0:
        raise ValueError("ゼロベクトルは状態に規格化できません")
    return [x / n for x in u]


def mat_vec(A: Mat, v: Vec) -> Vec:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mat_mul(A: Mat, B: Mat) -> Mat:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_sub(A: Mat, B: Mat) -> Mat:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def expect(A: Mat, psi: Vec) -> complex:
    """QM.expect A ψ = ⟨ψ|A|ψ⟩"""
    return inner(psi, mat_vec(A, psi))


def std_dev(A: Mat, psi: Vec) -> float:
    """QM.stdDev A ψ = ‖(A - ⟨A⟩)ψ‖"""
    e = expect(A, psi)
    av = mat_vec(A, psi)
    dev = [av[i] - e * psi[i] for i in range(len(psi))]
    return norm(dev)


def commutator(A: Mat, B: Mat) -> Mat:
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def robertson_check(A: Mat, B: Mat, psi: Vec) -> Tuple[float, float, bool]:
    """QM.robertson: ½|⟨[A,B]⟩| ≤ ΔA · ΔB"""
    lhs = abs(expect(commutator(A, B), psi)) / 2.0
    rhs = std_dev(A, psi) * std_dev(B, psi)
    return lhs, rhs, lhs <= rhs + 1e-12


def born_probs(basis: Sequence[Vec], psi: Vec) -> List[float]:
    """QM.prob b ψ i = |⟨bᵢ, ψ⟩|²"""
    return [abs(inner(b, psi)) ** 2 for b in basis]


def evolve_qubit(psi: Vec, hx: float, hy: float, hz: float, dt: float) -> Vec:
    """
    1量子ビットの厳密なユニタリ時間発展 (QM.evolve / QM.schrodinger_norm_const):
    H = hx σx + hy σy + hz σz に対する U = exp(-i H dt) = cos(ωdt)I - i sin(ωdt)(H/ω)
    """
    omega = math.sqrt(hx * hx + hy * hy + hz * hz)
    if omega < 1e-15:
        return list(psi)
    c = math.cos(omega * dt)
    s = -1j * math.sin(omega * dt) / omega
    u00 = c + s * hz
    u01 = s * (hx - 1j * hy)
    u10 = s * (hx + 1j * hy)
    u11 = c - s * hz
    return [u00 * psi[0] + u01 * psi[1], u10 * psi[0] + u11 * psi[1]]


def bloch_vector(psi: Vec) -> Tuple[float, float, float]:
    """ブロッホ球座標 (⟨σx⟩, ⟨σy⟩, ⟨σz⟩)"""
    return (
        expect(SIGMA_X, psi).real,
        expect(SIGMA_Y, psi).real,
        expect(SIGMA_Z, psi).real,
    )


# =========================================================
# 最小構成 量子AI (ユニタリ遷移 + ボルン則分類器)
# =========================================================

def train_born_classifier(
    target_probs: Tuple[float, float] = (0.85, 0.15),
    steps: int = 80,
    lr: float = 0.25,
) -> Tuple[Vec, Tuple[float, float, float], List[float]]:
    """
    初期状態 |0⟩ から出発し、ハミルトニアン H = (hx, hy, hz) の回転角を
    ボルン則出力 p(0), p(1) が target_probs に近づくように最適化する最小 Born Machine。
    """
    p0_target, p1_target = target_probs
    theta = math.pi / 4.0  # 単純な Ry(theta) パラメータ (hx=0, hy=1, hz=0)
    loss_hist: List[float] = []

    for _ in range(steps):
        psi = evolve_qubit([1.0 + 0j, 0.0 + 0j], 0.0, 0.5, 0.0, theta)
        p0, p1 = born_probs([[1, 0], [0, 1]], psi)
        loss = (p0 - p0_target) ** 2 + (p1 - p1_target) ** 2
        loss_hist.append(loss)

        # 中心差分による勾配
        eps = 1e-4
        psi_p = evolve_qubit([1.0 + 0j, 0.0 + 0j], 0.0, 0.5, 0.0, theta + eps)
        psi_m = evolve_qubit([1.0 + 0j, 0.0 + 0j], 0.0, 0.5, 0.0, theta - eps)
        pp0, pp1 = born_probs([[1, 0], [0, 1]], psi_p)
        pm0, pm1 = born_probs([[1, 0], [0, 1]], psi_m)
        lp = (pp0 - p0_target) ** 2 + (pp1 - p1_target) ** 2
        lm = (pm0 - p0_target) ** 2 + (pm1 - p1_target) ** 2
        grad = (lp - lm) / (2.0 * eps)
        theta -= lr * grad

    final_psi = evolve_qubit([1.0 + 0j, 0.0 + 0j], 0.0, 0.5, 0.0, theta)
    return final_psi, (0.0, 0.5, 0.0), loss_hist


def run_demo(target_p0: float = 0.80) -> None:
    target_p1 = 1.0 - target_p0
    print("=== QM-AI: 最小構成 量子物理AI (ℏ = 1) ===\n")

    # 1. ボルン則分類器の学習
    psi, _, losses = train_born_classifier((target_p0, target_p1))
    probs_z = born_probs([[1, 0], [0, 1]], psi)
    probs_x = born_probs([normalize([1, 1]), normalize([1, -1])], psi)
    bx, by, bz = bloch_vector(psi)

    print(f"[1] ボルン則出力 (目標 p(0)={target_p0:.2f}, p(1)={target_p1:.2f})")
    print(f"    状態 ψ = ({psi[0].real:+.3f}{psi[0].imag:+.3f}i, {psi[1].real:+.3f}{psi[1].imag:+.3f}i)")
    print(f"    ノルム保存 ‖ψ‖ = {norm(psi):.12f}  (QM.schrodinger_norm_const)")
    print(f"    Z基底測定: p(0)={probs_z[0]:.4f}, p(1)={probs_z[1]:.4f}, Σp={sum(probs_z):.12f}")
    print(f"    X基底測定: p(+)={probs_x[0]:.4f}, p(-)={probs_x[1]:.4f}, Σp={sum(probs_x):.12f}")
    print(f"    ブロッホ球: ({bx:+.3f}, {by:+.3f}, {bz:+.3f})")
    print(f"    学習損失: {losses[0]:.4f} -> {losses[-1]:.2e}")

    # 2. ロバートソン不確定性チェック
    print("\n[2] ロバートソン不確定性関係 (QM.robertson: ½|⟨[A,B]⟩| ≤ ΔA·ΔB)")
    for name, A, B in [("(σx, σy)", SIGMA_X, SIGMA_Y), ("(σy, σz)", SIGMA_Y, SIGMA_Z), ("(σz, σx)", SIGMA_Z, SIGMA_X)]:
        lhs, rhs, ok = robertson_check(A, B, psi)
        print(f"    {name}: ½|⟨[A,B]⟩|={lhs:.4f} ≤ ΔA·ΔB={rhs:.4f} -> {'PASS' if ok else 'FAIL'}")

    # 3. パウリ交換関係 [σx, σy] = 2i σz
    comm_xy = commutator(SIGMA_X, SIGMA_Y)
    err_pauli = max(
        abs(comm_xy[i][j] - (2j * SIGMA_Z[i][j]))
        for i in range(2) for j in range(2)
    )
    print(f"\n[3] パウリ交換関係 [σx, σy] = 2iσz 誤差: {err_pauli:.2e}  (QM.pauli_commutator)")


def main() -> None:
    parser = argparse.ArgumentParser(description="QM-AI: 最小構成の量子物理AI")
    parser.add_argument("--p0", type=float, default=0.80, help="目標確率 p(0) (0〜1)")
    args = parser.parse_args()
    run_demo(target_p0=max(0.0, min(1.0, args.p0)))


if __name__ == "__main__":
    main()
