/-
  特殊相対性理論（Lean 4 + Mathlib）   単位系: c = 1

  SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Trigonometric

noncomputable section

open Real
open scoped InnerProductSpace

namespace SR

/-! ## ローレンツ因子 -/

/-- γ = 1 / √(1 - v²) -/
def γ (v : ℝ) : ℝ := 1 / √(1 - v ^ 2)

theorem one_sub_sq_pos {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 := by
  have h := abs_lt.mp hv
  nlinarith

theorem γ_pos {v : ℝ} (hv : |v| < 1) : 0 < γ v :=
  div_pos one_pos (sqrt_pos.mpr (one_sub_sq_pos hv))

theorem γ_sq {v : ℝ} (hv : |v| < 1) : γ v ^ 2 = 1 / (1 - v ^ 2) := by
  rw [γ, div_pow, one_pow, sq_sqrt (one_sub_sq_pos hv).le]

theorem one_le_γ {v : ℝ} (hv : |v| < 1) : 1 ≤ γ v := by
  unfold γ
  rw [le_div_iff₀ (sqrt_pos.mpr (one_sub_sq_pos hv)), one_mul]
  exact sqrt_le_one.mpr (by nlinarith [sq_nonneg v])

/-! ## ローレンツ変換（1+1 次元） -/

/-- 事象 (t, x) への速度 v のブースト -/
def boost (v : ℝ) (e : ℝ × ℝ) : ℝ × ℝ :=
  (γ v * (e.1 - v * e.2), γ v * (e.2 - v * e.1))

/-- 世界間隔 t² - x² -/
def interval (e : ℝ × ℝ) : ℝ := e.1 ^ 2 - e.2 ^ 2

/-- 世界間隔はローレンツ不変 -/
theorem interval_invariant {v : ℝ} (hv : |v| < 1) (e : ℝ × ℝ) :
    interval (boost v e) = interval e := by
  have h := (one_sub_sq_pos hv).ne'
  have : interval (boost v e) = γ v ^ 2 * (1 - v ^ 2) * interval e := by
    unfold interval boost; ring
  rw [this, γ_sq hv, one_div_mul_cancel h, one_mul]

/-- 逆変換は速度 -v のブースト -/
theorem boost_inverse {v : ℝ} (hv : |v| < 1) (e : ℝ × ℝ) :
    boost (-v) (boost v e) = e := by
  have h := (one_sub_sq_pos hv).ne'
  have hg : γ (-v) = γ v := by simp [γ]
  have k : γ v ^ 2 * (1 - v ^ 2) = 1 := by rw [γ_sq hv, one_div_mul_cancel h]
  unfold boost
  rw [hg]
  ext
  · linear_combination e.1 * k
  · linear_combination e.2 * k

/-- 光速不変: 光の世界線 x = t は x' = t' に移る -/
theorem light_invariant (v t : ℝ) :
    (boost v (t, t)).1 = (boost v (t, t)).2 := rfl

/-! ## 時間の遅れと長さの収縮 -/

/-- 速度 v で動く時計の固有時間 τ は、静止系で γτ に見える -/
theorem time_dilation (v τ : ℝ) : (boost (-v) (τ, 0)).1 = γ v * τ := by
  simp [boost, γ]

/-- 固有長 L₀ の棒の両端を静止系で同時刻に測ると L₀ / γ -/
theorem length_contraction {v L L₀ : ℝ} (hv : |v| < 1)
    (h : (boost v (0, L)).2 = L₀) : L = L₀ / γ v := by
  have hg := (γ_pos hv).ne'
  simp [boost] at h
  rw [← h]; field_simp

/-! ## 速度の合成則 -/

def vadd (u v : ℝ) : ℝ := (u + v) / (1 + u * v)

theorem one_add_mul_pos {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    0 < 1 + u * v := by
  have a := abs_lt.mp hu
  have b := abs_lt.mp hv
  nlinarith [mul_pos (sub_pos.mpr a.2) (sub_pos.mpr b.2),
    mul_pos (neg_lt_iff_pos_add.mp a.1) (neg_lt_iff_pos_add.mp b.1)]

/-- 光速未満の速度を合成しても光速を超えない -/
theorem vadd_subluminal {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    |vadd u v| < 1 := by
  have hd := one_add_mul_pos hu hv
  have a := abs_lt.mp hu
  have b := abs_lt.mp hv
  unfold vadd
  rw [abs_div, abs_of_pos hd, div_lt_one hd, abs_lt]
  constructor
  · nlinarith [mul_pos (neg_lt_iff_pos_add.mp a.1) (neg_lt_iff_pos_add.mp b.1)]
  · nlinarith [mul_pos (sub_pos.mpr a.2) (sub_pos.mpr b.2)]

/-- 光速はどの速度と合成しても光速 -/
theorem vadd_light {v : ℝ} (hv : |v| < 1) : vadd 1 v = 1 := by
  have h : 1 + v ≠ 0 := by
    have := abs_lt.mp hv
    linarith
  simp [vadd, h]

/-- 二つのブーストの合成は、合成速度のブースト -/
theorem boost_comp {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) (e : ℝ × ℝ) :
    boost u (boost v e) = boost (vadd u v) e := by
  have hd := one_add_mul_pos hu hv
  have hu' := one_sub_sq_pos hu
  have hv' := one_sub_sq_pos hv
  have hg : γ (vadd u v) = γ u * γ v * (1 + u * v) := by
    have hw := vadd_subluminal hu hv
    refine (sq_eq_sq₀ (γ_pos hw).le
      (mul_pos (mul_pos (γ_pos hu) (γ_pos hv)) hd).le).mp ?_
    have key : 1 - vadd u v ^ 2
        = (1 - u ^ 2) * (1 - v ^ 2) / (1 + u * v) ^ 2 := by
      unfold vadd; field_simp; ring
    rw [γ_sq hw, mul_pow, mul_pow, γ_sq hu, γ_sq hv, key]
    field_simp
  have hw : (1 + u * v) * vadd u v = u + v := mul_div_cancel₀ _ hd.ne'
  unfold boost
  rw [hg]
  ext
  · dsimp only
    linear_combination (γ u * γ v * e.2) * hw
  · dsimp only
    linear_combination (γ u * γ v * e.1) * hw

/-! ## エネルギーと運動量 -/

def energy (m v : ℝ) : ℝ := γ v * m
def momentum (m v : ℝ) : ℝ := γ v * m * v

/-- E² - p² = m² -/
theorem energy_momentum {v : ℝ} (hv : |v| < 1) (m : ℝ) :
    energy m v ^ 2 - momentum m v ^ 2 = m ^ 2 := by
  have h := (one_sub_sq_pos hv).ne'
  have : energy m v ^ 2 - momentum m v ^ 2
      = γ v ^ 2 * (1 - v ^ 2) * m ^ 2 := by
    unfold energy momentum; ring
  rw [this, γ_sq hv, one_div_mul_cancel h, one_mul]

/-- 静止エネルギー E = mc² -/
theorem rest_energy (m : ℝ) : energy m 0 = m := by
  simp [energy, γ]

/-! ## ミンコフスキー時空（1+3 次元）と双子のパラドックス -/

abbrev M := ℝ × EuclideanSpace ℝ (Fin 3)

/-- 未来向きの因果的ベクトル -/
def FutureCausal (a : M) : Prop := ‖a.2‖ ≤ a.1

/-- 固有時間 -/
def properTime (a : M) : ℝ := √(a.1 ^ 2 - ‖a.2‖ ^ 2)

/-- 逆向きの三角不等式: まっすぐな世界線が固有時間を最大にする -/
theorem twin_paradox {a b : M} (ha : FutureCausal a) (hb : FutureCausal b) :
    properTime a + properTime b ≤ properTime (a + b) := by
  unfold FutureCausal at ha hb
  have hp := norm_nonneg a.2
  have hq := norm_nonneg b.2
  have hA : 0 ≤ a.1 ^ 2 - ‖a.2‖ ^ 2 := by nlinarith
  have hB : 0 ≤ b.1 ^ 2 - ‖b.2‖ ^ 2 := by nlinarith
  have sa := sq_sqrt hA
  have sb := sq_sqrt hB
  have hab : 0 ≤ a.1 * b.1 - ‖a.2‖ * ‖b.2‖ :=
    sub_nonneg.mpr (mul_le_mul ha hb hq (hp.trans ha))
  -- 逆向きのコーシー・シュワルツ不等式
  have rcs : √(a.1 ^ 2 - ‖a.2‖ ^ 2) * √(b.1 ^ 2 - ‖b.2‖ ^ 2)
      ≤ a.1 * b.1 - ‖a.2‖ * ‖b.2‖ := by
    rw [← sqrt_mul hA]
    refine (sqrt_le_left hab).mpr ?_
    nlinarith [sq_nonneg (a.1 * ‖b.2‖ - b.1 * ‖a.2‖)]
  have hi := real_inner_le_norm a.2 b.2
  unfold properTime
  refine le_sqrt_of_sq_le ?_
  rw [Prod.fst_add, Prod.snd_add, norm_add_sq_real]
  nlinarith

/-! ## 発展: ラピディティ -/

/-- 速度合成はラピディティ φ = artanh v の加法 -/
theorem vadd_tanh (a b : ℝ) : vadd (tanh a) (tanh b) = tanh (a + b) := by
  have ha := (cosh_pos a).ne'
  have hb := (cosh_pos b).ne'
  have hab := (cosh_pos (a + b)).ne'
  rw [cosh_add] at hab
  unfold vadd
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
    sinh_add, cosh_add]
  field_simp

/-! ## 発展: 因果律の不変性 -/

/-- ブーストは未来向き因果ベクトルを未来向き因果ベクトルに写す -/
theorem boost_preserves_causal {v : ℝ} (hv : |v| < 1) {e : ℝ × ℝ}
    (he : |e.2| ≤ e.1) : |(boost v e).2| ≤ (boost v e).1 := by
  have hg := (γ_pos hv).le
  have a := abs_lt.mp hv
  have b := abs_le.mp he
  unfold boost
  dsimp only
  rw [abs_mul, abs_of_nonneg hg]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hg
  · nlinarith [mul_nonneg (sub_nonneg.mpr a.2.le) (show 0 ≤ e.1 + e.2 by linarith [b.1])]
  · nlinarith [mul_nonneg (show 0 ≤ 1 + v by linarith [a.1]) (sub_nonneg.mpr b.2)]

/-! ## 発展: 4元運動量の共変性 -/

theorem energy_momentum_eq_boost (m v : ℝ) :
    (energy m v, momentum m v) = boost (-v) (m, 0) := by
  have hg : γ (-v) = γ v := by simp [γ]
  unfold energy momentum boost
  rw [hg]
  ext <;> dsimp only <;> ring

/-- (E, p) は事象と同じ規則で変換し、速度は相対論的に合成される -/
theorem energy_momentum_covariant {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) (m : ℝ) :
    boost u (energy m v, momentum m v)
      = (energy m (vadd v (-u)), momentum m (vadd v (-u))) := by
  have hv' : |-v| < 1 := by rwa [abs_neg]
  have e : -(vadd v (-u)) = vadd u (-v) := by
    unfold vadd
    rw [show 1 + v * -u = 1 + u * -v by ring, ← neg_div]
    ring
  rw [energy_momentum_eq_boost, energy_momentum_eq_boost, boost_comp hu hv', e]

/-! ## 発展: 相対論的運動量から得る速度は光速未満 -/

/-- m ≠ 0 なら |p / √(p² + m²)| < 1（相対論的 HMC の速度上限） -/
theorem velocity_of_momentum_lt_one {m : ℝ} (hm : m ≠ 0) (p : ℝ) :
    |p / √(p ^ 2 + m ^ 2)| < 1 := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hs : 0 < √(p ^ 2 + m ^ 2) := sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hs, div_lt_one hs, lt_sqrt (abs_nonneg p), sq_abs]
  linarith

/-! ## 発展: 相対論的ドップラー効果 -/

theorem doppler {v : ℝ} (hv : |v| < 1) (ω : ℝ) :
    (boost v (ω, ω)).1 = √((1 - v) / (1 + v)) * ω := by
  have a := abs_lt.mp hv
  have h1 : 0 < 1 - v := by linarith [a.2]
  have h2 : 0 < 1 + v := by linarith [a.1]
  have key : γ v * (1 - v) = √((1 - v) / (1 + v)) := by
    refine (sq_eq_sq₀ (mul_nonneg (γ_pos hv).le h1.le) (sqrt_nonneg _)).mp ?_
    rw [mul_pow, γ_sq hv, sq_sqrt (div_nonneg h1.le h2.le),
      show 1 - v ^ 2 = (1 - v) * (1 + v) by ring]
    field_simp
  unfold boost
  dsimp only
  rw [← key]; ring

/-! ## 発展: 不変質量の超加法性 -/

/-- 2粒子系の不変質量は各静止質量の和以上 -/
theorem invariant_mass_superadditive {p q : M} {m₁ m₂ : ℝ}
    (hp : FutureCausal p) (hq : FutureCausal q)
    (h1 : properTime p = m₁) (h2 : properTime q = m₂) :
    m₁ + m₂ ≤ properTime (p + q) := by
  rw [← h1, ← h2]; exact twin_paradox hp hq

end SR

end

#print axioms SR.boost_comp
#print axioms SR.twin_paradox
#print axioms SR.vadd_tanh
#print axioms SR.boost_preserves_causal
#print axioms SR.energy_momentum_covariant
#print axioms SR.velocity_of_momentum_lt_one
#print axioms SR.doppler
#print axioms SR.invariant_mass_superadditive

