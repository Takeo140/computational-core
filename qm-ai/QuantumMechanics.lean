/-
  量子力学の基礎（Lean 4 + Mathlib）

  公理の対応:
    状態     : 複素内積空間 H の単位ベクトル
    観測量   : 対称（エルミート）な線形作用素
    時間発展 : シュレーディンガー方程式  dψ/dt = -i H ψ   (ℏ = 1)
    測定     : ボルン則  p(i) = |⟨bᵢ, ψ⟩|²

  SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace QM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## 状態と観測量 -/

/-- 純粋状態: 規格化されたベクトル -/
structure State (H : Type*) [NormedAddCommGroup H] where
  vec : H
  norm_eq : ‖vec‖ = 1

/-- 観測量の期待値 ⟨ψ|A|ψ⟩ -/
def expect (A : H →ₗ[ℂ] H) (ψ : State H) : ℂ := ⟪ψ.vec, A ψ.vec⟫_ℂ

/-- 中心化ベクトル (A - ⟨A⟩)ψ -/
def dev (A : H →ₗ[ℂ] H) (ψ : State H) : H := A ψ.vec - expect A ψ • ψ.vec

/-- 標準偏差 ΔA -/
def stdDev (A : H →ₗ[ℂ] H) (ψ : State H) : ℝ := ‖dev A ψ‖

/-- エルミート観測量の期待値は実数 -/
theorem expect_real {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (ψ : State H) :
    conj (expect A ψ) = expect A ψ := by
  unfold expect
  rw [inner_conj_symm]
  exact hA _ _

/-! ## スペクトルの基本性質 -/

/-- エルミート作用素の固有値は実数 -/
theorem eigenvalue_real {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    {v : H} {a : ℂ} (hv : v ≠ 0) (h : A v = a • v) : conj a = a := by
  have key := hA v v
  rw [h, inner_smul_left, inner_smul_right] at key
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hv) key

/-- 異なる固有値に属する固有ベクトルは直交する -/
theorem eigenvector_orthogonal {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    {v w : H} {a b : ℂ} (hv : v ≠ 0) (hav : A v = a • v) (hbw : A w = b • w)
    (hab : a ≠ b) : ⟪v, w⟫_ℂ = 0 := by
  have key := hA v w
  rw [hav, hbw, inner_smul_left, inner_smul_right,
    eigenvalue_real hA hv hav] at key
  by_contra h
  exact hab (mul_right_cancel₀ h key)

/-! ## ロバートソンの不確定性関係 -/

/-- 交換子の期待値は中心化ベクトルの内積で書ける -/
theorem commutator_expect {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : State H) :
    ⟪ψ.vec, A (B ψ.vec) - B (A ψ.vec)⟫_ℂ
      = ⟪dev A ψ, dev B ψ⟫_ℂ - ⟪dev B ψ, dev A ψ⟫_ℂ := by
  have hn : ⟪ψ.vec, ψ.vec⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ψ.norm_eq]; simp
  have ea : ⟪A ψ.vec, ψ.vec⟫_ℂ = expect A ψ := hA _ _
  have eb : ⟪B ψ.vec, ψ.vec⟫_ℂ = expect B ψ := hB _ _
  have ea' : ⟪ψ.vec, A ψ.vec⟫_ℂ = expect A ψ := rfl
  have eb' : ⟪ψ.vec, B ψ.vec⟫_ℂ = expect B ψ := rfl
  rw [inner_sub_right, ← hA ψ.vec, ← hB ψ.vec]
  simp only [dev, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, expect_real hA, expect_real hB, hn, ea, eb, ea', eb']
  ring

/-- ΔA · ΔB ≥ ½ |⟨[A, B]⟩| -/
theorem robertson {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : State H) :
    ‖⟪ψ.vec, A (B ψ.vec) - B (A ψ.vec)⟫_ℂ‖ / 2
      ≤ stdDev A ψ * stdDev B ψ := by
  rw [commutator_expect hA hB]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (dev A ψ) (dev B ψ)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (dev B ψ) (dev A ψ)
  have h3 := norm_sub_le ⟪dev A ψ, dev B ψ⟫_ℂ ⟪dev B ψ, dev A ψ⟫_ℂ
  unfold stdDev
  nlinarith

/-! ## ボルン則 -/

variable {ι : Type*} [Fintype ι]

/-- 正規直交基底 b で測定して結果 i を得る確率 -/
def prob (b : OrthonormalBasis ι ℂ H) (ψ : State H) (i : ι) : ℝ :=
  ‖⟪b i, ψ.vec⟫_ℂ‖ ^ 2

theorem prob_nonneg (b : OrthonormalBasis ι ℂ H) (ψ : State H) (i : ι) :
    0 ≤ prob b ψ i := sq_nonneg _

/-- 確率の総和は 1 -/
theorem prob_sum (b : OrthonormalBasis ι ℂ H) (ψ : State H) :
    ∑ i, prob b ψ i = 1 := by
  unfold prob
  rw [b.sum_sq_norm_inner_right, ψ.norm_eq, one_pow]

/-! ## 時間発展 -/

/-- ユニタリ発展は状態を状態に写す -/
def evolve (U : H ≃ₗᵢ[ℂ] H) (ψ : State H) : State H :=
  ⟨U ψ.vec, by rw [U.norm_map, ψ.norm_eq]⟩

/-- シュレーディンガー方程式の解では、ノルム二乗の時間微分が 0 -/
theorem schrodinger_deriv_zero {Ham : H →L[ℂ] H}
    (hH : (Ham : H →ₗ[ℂ] H).IsSymmetric) {ψ : ℝ → H}
    (hψ : ∀ t, HasDerivAt ψ ((-I) • Ham (ψ t)) t) (t : ℝ) :
    HasDerivAt (fun s => ⟪ψ s, ψ s⟫_ℂ) 0 t := by
  have h := (hψ t).inner ℂ (hψ t)
  have hs : ⟪Ham (ψ t), ψ t⟫_ℂ = ⟪ψ t, Ham (ψ t)⟫_ℂ := hH _ _
  have z : ⟪ψ t, (-I) • Ham (ψ t)⟫_ℂ + ⟪(-I) • Ham (ψ t), ψ t⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, hs, map_neg, conj_I]
    ring
  rwa [z] at h

/-- 確率の保存: ‖ψ(t)‖ は時間によらない -/
theorem schrodinger_norm_const {Ham : H →L[ℂ] H}
    (hH : (Ham : H →ₗ[ℂ] H).IsSymmetric) {ψ : ℝ → H}
    (hψ : ∀ t, HasDerivAt ψ ((-I) • Ham (ψ t)) t) (s t : ℝ) :
    ‖ψ s‖ = ‖ψ t‖ := by
  have hd := schrodinger_deriv_zero hH hψ
  have hc : ⟪ψ s, ψ s⟫_ℂ = ⟪ψ t, ψ t⟫_ℂ :=
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) s t
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hc
  have h2 : ‖ψ s‖ ^ 2 = ‖ψ t‖ ^ 2 := by exact_mod_cast hc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-! ## 複製不可能定理 -/

/-- 内積を保つ複製操作が ψ, φ の両方を複製できるなら、
    ⟨ψ|φ⟩ は 0 か 1 に限られる。
    テンソル積の内積 ⟨ψ⊗ψ|φ⊗φ⟩ = ⟨ψ|φ⟩² を仮定 `h` で表している。 -/
theorem no_cloning (ψ φ : State H)
    (h : ⟪ψ.vec, φ.vec⟫_ℂ = ⟪ψ.vec, φ.vec⟫_ℂ ^ 2) :
    ⟪ψ.vec, φ.vec⟫_ℂ = 0 ∨ ⟪ψ.vec, φ.vec⟫_ℂ = 1 := by
  have : ⟪ψ.vec, φ.vec⟫_ℂ * (⟪ψ.vec, φ.vec⟫_ℂ - 1) = 0 := by
    linear_combination -h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-! ## 発展: シュレーディンガー–ロバートソン不等式 -/

/-- 共分散項を含む強い不確定性関係:
    (Re⟨dA|dB⟩)² + (½|⟨[A,B]⟩|)² ≤ (ΔA·ΔB)² -/
theorem schrodinger_robertson {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : State H) :
    (⟪dev A ψ, dev B ψ⟫_ℂ).re ^ 2
      + (‖⟪ψ.vec, A (B ψ.vec) - B (A ψ.vec)⟫_ℂ‖ / 2) ^ 2
      ≤ (stdDev A ψ * stdDev B ψ) ^ 2 := by
  rw [commutator_expect hA hB]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (dev A ψ) (dev B ψ)
  unfold stdDev
  rw [← inner_conj_symm (dev B ψ) (dev A ψ)]
  set z := ⟪dev A ψ, dev B ψ⟫_ℂ with hz
  have h2 : ‖z - conj z‖ / 2 = |z.im| := by
    have e : z - conj z = ((2 * z.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp
      · simp; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_two]
    ring
  rw [h2, sq_abs]
  have h3 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h3]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-! ## 発展: エーレンフェストの定理 -/

/-- d⟨A⟩/dt = i ⟨[H, A]⟩ -/
theorem ehrenfest {Ham A : H →L[ℂ] H}
    (hH : (Ham : H →ₗ[ℂ] H).IsSymmetric) {ψ : ℝ → H}
    (hψ : ∀ t, HasDerivAt ψ ((-I) • Ham (ψ t)) t) (t : ℝ) :
    HasDerivAt (fun s => ⟪ψ s, A (ψ s)⟫_ℂ)
      (I * ⟪ψ t, Ham (A (ψ t)) - A (Ham (ψ t))⟫_ℂ) t := by
  have hAψ : HasDerivAt (fun s => A (ψ s)) (A ((-I) • Ham (ψ t))) t :=
    ((A.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t (hψ t)
  have h := (hψ t).inner ℂ hAψ
  have hs : ⟪Ham (ψ t), A (ψ t)⟫_ℂ = ⟪ψ t, Ham (A (ψ t))⟫_ℂ := hH _ _
  have z : ⟪ψ t, A ((-I) • Ham (ψ t))⟫_ℂ + ⟪(-I) • Ham (ψ t), A (ψ t)⟫_ℂ
      = I * ⟪ψ t, Ham (A (ψ t)) - A (Ham (ψ t))⟫_ℂ := by
    rw [map_smul, inner_smul_left, inner_smul_right, hs, map_neg, conj_I,
      inner_sub_right]
    ring
  rwa [z] at h

/-! ## 発展: シュレーディンガー方程式の解の存在 -/

/-- ψ(t) = exp(-itH) ψ₀ は解である（上の保存則が空虚でないことの保証） -/
theorem schrodinger_solution_exists [CompleteSpace H] (Ham : H →L[ℂ] H) (ψ₀ : H) :
    ∃ ψ : ℝ → H, ψ 0 = ψ₀ ∧ ∀ t, HasDerivAt ψ ((-I) • Ham (ψ t)) t := by
  refine ⟨fun t => NormedSpace.exp (t • ((-I) • Ham)) ψ₀, ?_, fun t => ?_⟩
  · simp
  · have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-I) • Ham) t
    exact ((ContinuousLinearMap.apply ℂ H ψ₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-! ## 発展: テンソル積による複製不可能定理 -/

open scoped TensorProduct in
/-- 等長写像 U が ψ⊗e ↦ ψ⊗ψ, φ⊗e ↦ φ⊗φ を満たすなら ⟨ψ|φ⟩ ∈ {0, 1}。
    `no_cloning` で仮定していた等式をテンソル積の内積から導く。 -/
theorem no_cloning_isometry (ψ φ e : State H)
    (U : H ⊗[ℂ] H →ₗᵢ[ℂ] H ⊗[ℂ] H)
    (hψ : U (ψ.vec ⊗ₜ[ℂ] e.vec) = ψ.vec ⊗ₜ[ℂ] ψ.vec)
    (hφ : U (φ.vec ⊗ₜ[ℂ] e.vec) = φ.vec ⊗ₜ[ℂ] φ.vec) :
    ⟪ψ.vec, φ.vec⟫_ℂ = 0 ∨ ⟪ψ.vec, φ.vec⟫_ℂ = 1 := by
  apply no_cloning
  have h := U.inner_map_map (ψ.vec ⊗ₜ[ℂ] e.vec) (φ.vec ⊗ₜ[ℂ] e.vec)
  have he : ⟪e.vec, e.vec⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.norm_eq]; simp
  rw [hψ, hφ, TensorProduct.inner_tmul, TensorProduct.inner_tmul, he, mul_one] at h
  rw [sq]; exact h.symm

/-! ## 発展: CHSH の Tsirelson 限界 -/

/-- A₀, A₁ が対称かつ等長、B₀, B₁ が等長なら |CHSH| ≤ 2√2 -/
theorem tsirelson {A₀ A₁ B₀ B₁ : H →ₗ[ℂ] H}
    (hA₀ : A₀.IsSymmetric) (hA₁ : A₁.IsSymmetric)
    (nA₀ : ∀ v, ‖A₀ v‖ = ‖v‖) (nA₁ : ∀ v, ‖A₁ v‖ = ‖v‖)
    (nB₀ : ∀ v, ‖B₀ v‖ = ‖v‖) (nB₁ : ∀ v, ‖B₁ v‖ = ‖v‖)
    (ψ : State H) :
    ‖⟪ψ.vec, A₀ (B₀ ψ.vec + B₁ ψ.vec)⟫_ℂ
      + ⟪ψ.vec, A₁ (B₀ ψ.vec - B₁ ψ.vec)⟫_ℂ‖ ≤ 2 * Real.sqrt 2 := by
  set p := B₀ ψ.vec + B₁ ψ.vec with hp
  set m := B₀ ψ.vec - B₁ ψ.vec with hm
  rw [← hA₀ ψ.vec p, ← hA₁ ψ.vec m]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (A₀ ψ.vec) p
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (A₁ ψ.vec) m
  rw [nA₀, ψ.norm_eq, one_mul] at h1
  rw [nA₁, ψ.norm_eq, one_mul] at h2
  have par := parallelogram_law_with_norm ℂ (B₀ ψ.vec) (B₁ ψ.vec)
  rw [← hp, ← hm, nB₀, nB₁, ψ.norm_eq] at par
  have s2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have s0 := Real.sqrt_nonneg 2
  have bound : ‖p‖ + ‖m‖ ≤ 2 * Real.sqrt 2 := by
    nlinarith [sq_nonneg (‖p‖ - ‖m‖), norm_nonneg p, norm_nonneg m]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans bound)

/-! ## 例: 量子ビットとパウリ行列 -/

open Matrix

def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem σx_hermitian : σx.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx]

theorem σy_hermitian : σy.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σy]

theorem σz_hermitian : σz.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz]

theorem σx_sq : σx * σx = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply]

/-- [σx, σy] = 2i σz -/
theorem pauli_commutator : σx * σy - σy * σx = (2 * I) • σz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz] <;> ring

end QM

end

#print axioms QM.robertson
#print axioms QM.schrodinger_norm_const
#print axioms QM.schrodinger_robertson
#print axioms QM.ehrenfest
#print axioms QM.schrodinger_solution_exists
#print axioms QM.no_cloning_isometry
#print axioms QM.tsirelson

