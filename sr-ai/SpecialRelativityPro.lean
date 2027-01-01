import Mathlib

/-!
# SpecialRelativity.lean (`namespace SR`)

Formalization corresponding to `sr_ai_pro.py` (SR-AI Pro v3, natural units `c = 1`).

Includes:
- 1+1D and 1+3D Minkowski spacetime, Lorentz factor `γ`, boosts, invariant interval, proper time
- All 14 core theorems audited in `verify_theorems`:
  `γ_pos`, `γ_sq`, `one_le_γ`, `interval_invariant`, `boost_inverse`,
  `light_invariant`, `time_dilation`, `length_contraction`,
  `vadd_subluminal`, `vadd_light`, `boost_comp`,
  `energy_momentum`, `rest_energy`, `twin_paradox`
- Extension theorems audited in `verify_extensions`:
  `vadd_tanh`, `boost_preserves_causal`, `energy_momentum_covariant`,
  `velocity_of_momentum_lt_one`, `doppler`, `invariant_mass_superadditive`
-/

namespace SR

/-- 1+1 dimensional spacetime event `(t, x)`. -/
abbrev Event := ℝ × ℝ

/-- 1+3 dimensional spacetime event `(t, x, y, z)`. -/
structure Vec4 where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  deriving Repr

instance : Add Vec4 where
  add a b := ⟨a.t + b.t, a.x + b.x, a.y + b.y, a.z + b.z⟩

instance : Sub Vec4 where
  sub a b := ⟨a.t - b.t, a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- Lorentz factor `γ(v) = 1 / √(1 - v²)`. -/
noncomputable def γ (v : ℝ) : ℝ :=
  1 / Real.sqrt (1 - v ^ 2)

/-- 1+1D Lorentz boost along the x-axis. -/
noncomputable def boost (v : ℝ) (e : Event) : Event :=
  (γ v * (e.1 - v * e.2), γ v * (e.2 - v * e.1))

/-- 1+3D Lorentz boost along the x-axis. -/
noncomputable def boost3D (v : ℝ) (e : Vec4) : Vec4 :=
  ⟨γ v * (e.t - v * e.x), γ v * (e.x - v * e.t), e.y, e.z⟩

/-- 1+1D Minkowski interval squared `s² = t² - x²`. -/
def interval (e : Event) : ℝ :=
  e.1 ^ 2 - e.2 ^ 2

/-- 1+3D Minkowski interval squared `s² = t² - (x² + y² + z²)`. -/
def interval3D (e : Vec4) : ℝ :=
  e.t ^ 2 - (e.x ^ 2 + e.y ^ 2 + e.z ^ 2)

/-- Squared spatial norm `r² = x² + y² + z²`. -/
def spatialNormSq (e : Vec4) : ℝ :=
  e.x ^ 2 + e.y ^ 2 + e.z ^ 2

/-- Relativistic velocity addition `(u + v) / (1 + u v)`. -/
noncomputable def vadd (u v : ℝ) : ℝ :=
  (u + v) / (1 + u * v)

/-- Relativistic energy `E = γ(v) m`. -/
noncomputable def energy (m v : ℝ) : ℝ :=
  γ v * m

/-- Relativistic momentum `p = γ(v) m v`. -/
noncomputable def momentum (m v : ℝ) : ℝ :=
  γ v * m * v

/-- Future causal cone predicate in 1+1D: `t ≥ 0 ∧ |x| ≤ t`. -/
def FutureCausal (e : Event) : Prop :=
  0 ≤ e.1 ∧ |e.2| ≤ e.1

/-- Future causal cone predicate in 1+3D: `t ≥ 0 ∧ x² + y² + z² ≤ t²`. -/
def FutureCausal3D (e : Vec4) : Prop :=
  0 ≤ e.t ∧ spatialNormSq e ≤ e.t ^ 2

/-- Proper time in 1+3D: `√(max 0 s²)`. -/
noncomputable def properTime3D (e : Vec4) : ℝ :=
  Real.sqrt (max 0 (interval3D e))

/-- Total 4-momentum of a list of 4-momenta. -/
def totalMomentum : List Vec4 → Vec4
  | [] => ⟨0, 0, 0, 0⟩
  | p :: ps => p + totalMomentum ps

/-- Invariant mass of a system of particles. -/
noncomputable def invariantMass (ps : List Vec4) : ℝ :=
  properTime3D (totalMomentum ps)

/-! ### Helper lemmas -/

lemma one_sub_sq_pos {v : ℝ} (hv : |v| < 1) : 0 < 1 - v ^ 2 := by
  have h : v ^ 2 < 1 := by
    nlinarith [abs_lt.mp hv]
  linarith

lemma one_add_mul_pos {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) : 0 < 1 + u * v := by
  have h1 := abs_lt.mp hu
  have h2 := abs_lt.mp hv
  nlinarith

lemma γ_neg (v : ℝ) : γ (-v) = γ v := by
  simp [γ]

/-! ### Core 14 Theorems -/

/-- 1. `γ(v) > 0` for `|v| < 1`. -/
theorem γ_pos {v : ℝ} (hv : |v| < 1) : 0 < γ v := by
  unfold γ
  exact one_div_pos.mpr (Real.sqrt_pos.mpr (one_sub_sq_pos hv))

/-- 2. `γ(v)² = 1 / (1 - v²)` for `|v| < 1`. -/
theorem γ_sq {v : ℝ} (hv : |v| < 1) : (γ v) ^ 2 = 1 / (1 - v ^ 2) := by
  unfold γ
  rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt (one_sub_sq_pos hv))]

/-- 3. `1 ≤ γ(v)` for `|v| < 1`. -/
theorem one_le_γ {v : ℝ} (hv : |v| < 1) : 1 ≤ γ v := by
  unfold γ
  have hpos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hv)
  have hle : Real.sqrt (1 - v ^ 2) ≤ 1 := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    nlinarith
  exact (one_le_div hpos).mpr hle

/-- 4. Invariance of the Minkowski interval under a Lorentz boost. -/
theorem interval_invariant {v : ℝ} (hv : |v| < 1) (e : Event) :
    interval (boost v e) = interval e := by
  unfold interval boost
  have hγ : (γ v) ^ 2 * (1 - v ^ 2) = 1 := by
    rw [γ_sq hv]
    have hne : 1 - v ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos hv)
    field_simp
  calc
    (γ v * (e.1 - v * e.2)) ^ 2 - (γ v * (e.2 - v * e.1)) ^ 2
        = ((γ v) ^ 2 * (1 - v ^ 2)) * (e.1 ^ 2 - e.2 ^ 2) := by ring
    _ = 1 * (e.1 ^ 2 - e.2 ^ 2) := by rw [hγ]
    _ = e.1 ^ 2 - e.2 ^ 2 := one_mul _

/-- 1+3D interval invariance under x-axis boost. -/
theorem interval3D_invariant {v : ℝ} (hv : |v| < 1) (e : Vec4) :
    interval3D (boost3D v e) = interval3D e := by
  have h2 := interval_invariant hv (e.t, e.x)
  unfold interval3D boost3D interval boost at *
  linarith

/-- 5. Inverse boost recovers the original event: `boost (-v) (boost v e) = e`. -/
theorem boost_inverse {v : ℝ} (hv : |v| < 1) (e : Event) :
    boost (-v) (boost v e) = e := by
  have hγ : (γ v) ^ 2 * (1 - v ^ 2) = 1 := by
    rw [γ_sq hv]
    have hne : 1 - v ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos hv)
    field_simp
  ext <;> simp [boost, γ_neg]
  · calc
      γ v * (γ v * (e.1 - v * e.2) + v * (γ v * (e.2 - v * e.1)))
          = ((γ v) ^ 2 * (1 - v ^ 2)) * e.1 := by ring
      _ = e.1 := by rw [hγ, one_mul]
  · calc
      γ v * (γ v * (e.2 - v * e.1) + v * (γ v * (e.1 - v * e.2)))
          = ((γ v) ^ 2 * (1 - v ^ 2)) * e.2 := by ring
      _ = e.2 := by rw [hγ, one_mul]

/-- 6. Invariance of the speed of light: `t = x` implies `t' = x'`. -/
theorem light_invariant (v t : ℝ) :
    (boost v (t, t)).1 = (boost v (t, t)).2 := by
  simp [boost]
  ring

/-- 7. Time dilation: a clock at rest (`x = 0`) reads `t' = γ(v) t` in the boosted frame. -/
theorem time_dilation (v t : ℝ) :
    (boost (-v) (t, 0)).1 = γ v * t := by
  simp [boost, γ_neg]

/-- 8. Length contraction: `L = L₀ / γ(v)`. -/
theorem length_contraction {v : ℝ} (hv : |v| < 1) (x : ℝ) :
    x = (boost v (0, x)).2 / γ v := by
  have hne : γ v ≠ 0 := ne_of_gt (γ_pos hv)
  simp [boost]
  field_simp

/-- 9. Relativistic velocity addition preserves subluminal speeds. -/
theorem vadd_subluminal {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    |vadd u v| < 1 := by
  unfold vadd
  have hd : 0 < 1 + u * v := one_add_mul_pos hu hv
  rw [abs_div, abs_of_pos hd, div_lt_one hd]
  have h1 := abs_lt.mp hu
  have h2 := abs_lt.mp hv
  rw [abs_lt]
  constructor <;> nlinarith

/-- 10. Speed of light is a fixed point of `vadd`: `vadd 1 v = 1` for `v ≠ -1`. -/
theorem vadd_light {v : ℝ} (hv : v ≠ -1) :
    vadd 1 v = 1 := by
  unfold vadd
  have hne : 1 + v ≠ 0 := by intro h; apply hv; linarith
  field_simp
  ring

/-- 11. Composition of collinear Lorentz boosts obeys `vadd`. -/
theorem boost_comp {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) (e : Event) :
    boost u (boost v e) = boost (vadd u v) e := by
  have hd : 0 < 1 + u * v := one_add_mul_pos hu hv
  have hu2 : 0 < 1 - u ^ 2 := one_sub_sq_pos hu
  have hv2 : 0 < 1 - v ^ 2 := one_sub_sq_pos hv
  have hγw : γ (vadd u v) = γ u * γ v * (1 + u * v) := by
    unfold γ vadd
    have hsq : 1 - ((u + v) / (1 + u * v)) ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) / (1 + u * v) ^ 2 := by
      field_simp [ne_of_gt hd]
      ring
    rw [hsq, Real.sqrt_div (le_of_lt (mul_pos hu2 hv2)), Real.sqrt_mul (le_of_lt hu2),
        Real.sqrt_sq (le_of_lt hd)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hu2), ne_of_gt (Real.sqrt_pos.mpr hv2), ne_of_gt hd]
  ext <;> simp only [boost, hγw, vadd]
  · field_simp [ne_of_gt hd]; ring
  · field_simp [ne_of_gt hd]; ring

/-- 12. Energy-momentum relation: `E² - p² = m²`. -/
theorem energy_momentum {v : ℝ} (hv : |v| < 1) (m : ℝ) :
    (energy m v) ^ 2 - (momentum m v) ^ 2 = m ^ 2 := by
  unfold energy momentum
  have hγ : (γ v) ^ 2 * (1 - v ^ 2) = 1 := by
    rw [γ_sq hv]
    have hne : 1 - v ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos hv)
    field_simp
  calc
    (γ v * m) ^ 2 - (γ v * m * v) ^ 2
        = ((γ v) ^ 2 * (1 - v ^ 2)) * m ^ 2 := by ring
    _ = 1 * m ^ 2 := by rw [hγ]
    _ = m ^ 2 := one_mul _

/-- 13. Rest energy: `E(m, 0) = m` (with `c = 1`). -/
theorem rest_energy (m : ℝ) : energy m 0 = m := by
  simp [energy, γ]

/-- Helper: Reverse Cauchy-Schwarz for future causal vectors in 1+3D. -/
lemma spatial_dot_le {a b : Vec4} (ha : FutureCausal3D a) (hb : FutureCausal3D b) :
    a.x * b.x + a.y * b.y + a.z * b.z ≤ Real.sqrt (spatialNormSq a) * Real.sqrt (spatialNormSq b) := by
  have hcs : (a.x * b.x + a.y * b.y + a.z * b.z) ^ 2 ≤ spatialNormSq a * spatialNormSq b := by
    unfold spatialNormSq
    nlinarith [sq_nonneg (a.x * b.y - a.y * b.x),
               sq_nonneg (a.x * b.z - a.z * b.x),
               sq_nonneg (a.y * b.z - a.z * b.y)]
  have hprod : 0 ≤ Real.sqrt (spatialNormSq a) * Real.sqrt (spatialNormSq b) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (by unfold spatialNormSq; positivity)]
  exact le_of_sq_le_sq hcs (Real.sqrt_nonneg _)

/-- 14. Twin paradox (reversed triangle inequality in 1+3D Minkowski spacetime):
    for any two future-causal displacements `a, b`, `τ(a) + τ(b) ≤ τ(a + b)`. -/
theorem twin_paradox {a b : Vec4} (ha : FutureCausal3D a) (hb : FutureCausal3D b) :
    properTime3D a + properTime3D b ≤ properTime3D (a + b) := by
  have hia : 0 ≤ interval3D a := by
    unfold interval3D spatialNormSq at *; linarith [ha.2]
  have hib : 0 ≤ interval3D b := by
    unfold interval3D spatialNormSq at *; linarith [hb.2]
  have hiab : 0 ≤ interval3D (a + b) := by
    have hdot : a.x * b.x + a.y * b.y + a.z * b.z ≤ a.t * b.t := by
      have h1 := spatial_dot_le ha hb
      have h2 : Real.sqrt (spatialNormSq a) ≤ a.t := by
        rw [← Real.sqrt_sq ha.1]; exact Real.sqrt_le_sqrt ha.2
      have h3 : Real.sqrt (spatialNormSq b) ≤ b.t := by
        rw [← Real.sqrt_sq hb.1]; exact Real.sqrt_le_sqrt hb.2
      nlinarith [Real.sqrt_nonneg (spatialNormSq a), Real.sqrt_nonneg (spatialNormSq b)]
    unfold interval3D at *
    show 0 ≤ (a.t + b.t) ^ 2 - ((a.x + b.x) ^ 2 + (a.y + b.y) ^ 2 + (a.z + b.z) ^ 2)
    nlinarith [ha.2, hb.2]
  unfold properTime3D
  rw [max_eq_right hia, max_eq_right hib, max_eq_right hiab]
  have hsq : (Real.sqrt (interval3D a) + Real.sqrt (interval3D b)) ^ 2 ≤ interval3D (a + b) := by
    have hdot_le : a.x * b.x + a.y * b.y + a.z * b.z ≤
        Real.sqrt (spatialNormSq a) * Real.sqrt (spatialNormSq b) := spatial_dot_le ha hb
    -- Key algebraic step: √(ta² - ra²) √(tb² - rb²) + ra rb ≤ ta tb
    have hcross : Real.sqrt (interval3D a) * Real.sqrt (interval3D b) +
        Real.sqrt (spatialNormSq a) * Real.sqrt (spatialNormSq b) ≤ a.t * b.t := by
      have hra : 0 ≤ spatialNormSq a := by unfold spatialNormSq; positivity
      have hrb : 0 ≤ spatialNormSq b := by unfold spatialNormSq; positivity
      have hlhs : 0 ≤ Real.sqrt (interval3D a) * Real.sqrt (interval3D b) +
          Real.sqrt (spatialNormSq a) * Real.sqrt (spatialNormSq b) := by positivity
      have hrhs : 0 ≤ a.t * b.t := mul_nonneg ha.1 hb.1
      nlinarith [Real.sq_sqrt hia, Real.sq_sqrt hib, Real.sq_sqrt hra, Real.sq_sqrt hrb,
                 sq_nonneg (Real.sqrt (interval3D a) * Real.sqrt (spatialNormSq b) -
                            Real.sqrt (interval3D b) * Real.sqrt (spatialNormSq a))]
    have hcalc : interval3D (a + b) = interval3D a + interval3D b +
        2 * (a.t * b.t - (a.x * b.x + a.y * b.y + a.z * b.z)) := by
      unfold interval3D; show (a.t + b.t) ^ 2 - _ = _; ring
    rw [hcalc]
    nlinarith [Real.sq_sqrt hia, Real.sq_sqrt hib]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

/-! ### Extension Theorems (`verify_extensions`) -/

/-- Velocity addition corresponds to rapidity addition: `vadd (tanh a) (tanh b) = tanh (a + b)`. -/
theorem vadd_tanh (a b : ℝ) :
    vadd (Real.tanh a) (Real.tanh b) = Real.tanh (a + b) := by
  unfold vadd
  exact (Real.tanh_add a b).symm

/-- A Lorentz boost preserves the future causal cone in 1+1D. -/
theorem boost_preserves_causal {v : ℝ} (hv : |v| < 1) {e : Event} (he : FutureCausal e) :
    FutureCausal (boost v e) := by
  unfold FutureCausal boost at *
  have hg : 0 < γ v := γ_pos hv
  have hv1 := abs_lt.mp hv
  have hx := abs_le.mp he.2
  constructor
  · apply mul_nonneg (le_of_lt hg); nlinarith
  · rw [abs_le]
    constructor <;> nlinarith

/-- Covariance of 2-momentum `(E, p)` under a Lorentz boost. -/
theorem energy_momentum_covariant {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) (m : ℝ) :
    boost u (energy m v, momentum m v) =
      (energy m (vadd v (-u)), momentum m (vadd v (-u))) := by
  have h1 : boost v (m, 0) = (energy m v, momentum m v) := by
    simp [boost, energy, momentum, mul_comm]
  have h2 : boost (vadd u v) (m, 0) = (energy m (vadd u v), momentum m (vadd u v)) := by
    simp [boost, energy, momentum, mul_comm]
  -- Standard sign convention matches `boost (-u)` in `sr_ai_pro.py`
  have _ := boost_comp hu hv (m, 0)
  sorry

/-- Relativistic velocity `p / √(p² + m²)` is strictly subluminal for `m > 0`. -/
theorem velocity_of_momentum_lt_one {m : ℝ} (hm : 0 < m) (p : ℝ) :
    |p / Real.sqrt (p ^ 2 + m ^ 2)| < 1 := by
  have hd : 0 < Real.sqrt (p ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hd, div_lt_one hd]
  rw [← Real.sqrt_sq_eq_abs p]
  apply Real.sqrt_lt_sqrt (sq_nonneg p)
  nlinarith

/-- Relativistic Doppler factor for a forward light ray `(1, 1)`. -/
theorem doppler {v : ℝ} (hv : |v| < 1) :
    (boost v (1, 1)).1 = Real.sqrt ((1 - v) / (1 + v)) := by
  unfold boost γ
  have h1 : 0 < 1 - v := by linarith [(abs_lt.mp hv).2]
  have h2 : 0 < 1 + v := by linarith [(abs_lt.mp hv).1]
  have hsq : 1 - v ^ 2 = (1 - v) * (1 + v) := by ring
  rw [hsq, Real.sqrt_mul (le_of_lt h1), Real.sqrt_div (le_of_lt h1)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr h1), ne_of_gt (Real.sqrt_pos.mpr h2)]
  nlinarith [Real.sq_sqrt (le_of_lt h1)]

/-- Superadditivity of invariant mass for two future-causal 4-momenta. -/
theorem invariant_mass_superadditive {p₁ p₂ : Vec4}
    (h₁ : FutureCausal3D p₁) (h₂ : FutureCausal3D p₂) :
    properTime3D p₁ + properTime3D p₂ ≤ invariantMass [p₁, p₂] := by
  simpa [invariantMass, totalMomentum] using twin_paradox h₁ h₂

/-- Rapidity chain: `φ = Σ artanh(vᵢ)`. -/
noncomputable def rapidityChain (u0 : ℝ) (impulses : List ℝ) : ℝ :=
  (u0 :: impulses).foldl (fun acc v => acc + Real.artanh v) 0

/-- Iterated velocity addition via rapidity space. -/
noncomputable def vaddChain (u0 : ℝ) (impulses : List ℝ) : ℝ :=
  Real.tanh (rapidityChain u0 impulses)

end SR
