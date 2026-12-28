/-
  特殊相対性理論（Lean 4 + Mathlib）   単位系: c = 1

  SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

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

end SR

end

#print axioms SR.boost_comp
#print axioms SR.twin_paradox
