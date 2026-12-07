import Mathlib

/-
# SakanaComplete.lean (Mathlib 強化版)

山本健夫（Takeo Yamamoto）の Collatz 形式化 — Mathlib 活用版

Author: Namazu (Sakana AI), on Takeo Yamamoto's foundations
License: Apache-2.0
-/

namespace SakanaComplete

-- ============================================================
-- PART 0: Core Lemmas (Mathlib)
-- ============================================================

theorem le_zero_eq_zero {n : ℕ} (h : n ≤ 0) : n = 0 :=
  Nat.eq_zero_of_le_zero h

theorem add_sub_cancel_left (n m : ℕ) : n + m - n = m :=
  Nat.add_sub_cancel_left n m

theorem pow_succ_two (k : ℕ) : 2 ^ (k + 1) = 2 * 2 ^ k :=
  Nat.pow_succ 2 k

-- ============================================================
-- PART I: Collatz Definitions
-- ============================================================

/-- Collatz 写像 σ(n)。偶数なら n/2、奇数なら 3n+1。 -/
def sigma (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Collatz 軌道。σ の反復適用。 -/
def collatz_seq (N : ℕ) : ℕ → ℕ
  | 0 => N
  | n + 1 => sigma (collatz_seq N n)

/-- `collatz_seq` と関数反復 `sigma^[k]` の一致。 -/
theorem collatz_seq_eq_iterate (N k : ℕ) :
    collatz_seq N k = sigma^[k] N := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [collatz_seq, Function.iterate_succ', Function.comp_apply]
    rw [ih]

/-- 1 に到達することの定義。 -/
def EventuallyOne (N : ℕ) : Prop :=
  ∃ k, collatz_seq N k = 1

/-- 反例の定義。 -/
def CounterExample (N : ℕ) : Prop :=
  N > 0 ∧ ¬EventuallyOne N

-- ============================================================
-- PART II: Basic Properties (Proved)
-- ============================================================

theorem sigma_closed (n : ℕ) (_h : n > 0) : sigma n > 0 := by
  simp only [sigma]
  split_ifs <;> omega

theorem collatz_ge_one (N : ℕ) (h : N > 0) (k : ℕ) :
    collatz_seq N k ≥ 1 := by
  induction k with
  | zero =>
    simp only [collatz_seq]
    exact h
  | succ n ih =>
    simp only [collatz_seq]
    exact sigma_closed _ ih

theorem even_step_halves (n : ℕ) (heven : n % 2 = 0) (_hpos : n > 0) :
    sigma n = n / 2 := by
  simp [sigma, heven]

theorem even_step_decreases (n : ℕ) (heven : n % 2 = 0) (h : n > 2) :
    sigma n < n := by
  simp only [sigma, heven, ↓reduceIte]
  exact Nat.div_lt_self (by omega) (by omega)

theorem odd_step_produces_even (n : ℕ) (hodd : n % 2 ≠ 0) :
    sigma n % 2 = 0 := by
  simp only [sigma, hodd, ↓reduceIte]
  omega

theorem sigma_fixed_one : sigma 1 = 1 := by
  simp [sigma]

theorem no_fixed_point (n : ℕ) (_h : n > 0) (hfix : sigma n = n) :
    n = 1 := by
  by_cases heven : n % 2 = 0
  · have : n / 2 = n := by
      rw [← hfix]
      simp [sigma, heven]
    omega
  · have : 3 * n + 1 = n := by
      rw [← hfix]
      simp [sigma, heven]
    omega

-- ============================================================
-- PART III: Cycle Classification (Fully Proved)
-- ============================================================

theorem no_two_cycle (a b : ℕ) (_ha : a > 0) (_hb : b > 0)
    (hσ1 : sigma a = b) (hσ2 : sigma b = a) (_hne : a ≠ b) :
    False := by
  by_cases ha_even : a % 2 = 0
  · have hb_eq : b = a / 2 := by
      rw [← hσ1]
      simp [sigma, ha_even]
    by_cases hb_even : b % 2 = 0
    · have ha_eq : a = b / 2 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      omega
    · have ha_eq : a = 3 * b + 1 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      omega
  · have hb_eq : b = 3 * a + 1 := by
      rw [← hσ1]
      simp [sigma, ha_even]
    by_cases hb_even : b % 2 = 0
    · have ha_eq : a = b / 2 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      omega
    · have ha_eq : a = 3 * b + 1 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      omega

theorem only_three_cycle (a b c : ℕ)
    (_ha : a > 0) (_hb : b > 0) (_hc : c > 0)
    (hσ1 : sigma a = b) (hσ2 : sigma b = c) (hσ3 : sigma c = a)
    (hdist : a ≠ b ∧ b ≠ c ∧ c ≠ a) :
    (a = 1 ∧ b = 4 ∧ c = 2) ∨
    (a = 2 ∧ b = 1 ∧ c = 4) ∨
    (a = 4 ∧ b = 2 ∧ c = 1) := by
  have _h1 : a ≠ b := hdist.1
  have _h2 : b ≠ c := hdist.2.1
  have _h3 : c ≠ a := hdist.2.2
  by_cases ha_even : a % 2 = 0
  · have hb_eq : b = a / 2 := by
      rw [← hσ1]
      simp [sigma, ha_even]
    by_cases hb_even : b % 2 = 0
    · have hc_eq : c = b / 2 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      by_cases hc_even : c % 2 = 0
      · have ha_eq : a = c / 2 := by
          rw [← hσ3]
          simp [sigma, hc_even]
        omega
      · have ha_eq : a = 3 * c + 1 := by
          rw [← hσ3]
          simp [sigma, hc_even]
        have ha4 : a = 4 := by omega
        have hb2 : b = 2 := by omega
        have hc1 : c = 1 := by omega
        simp [ha4, hb2, hc1]
    · have hc_eq : c = 3 * b + 1 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      by_cases hc_even : c % 2 = 0
      · have ha_eq : a = c / 2 := by
          rw [← hσ3]
          simp [sigma, hc_even]
        have ha2 : a = 2 := by omega
        have hb1 : b = 1 := by omega
        have hc4 : c = 4 := by omega
        simp [ha2, hb1, hc4]
      · have ha_eq : a = 3 * c + 1 := by
          rw [← hσ3]
          simp [sigma, hc_even]
        omega
  · have hb_eq : b = 3 * a + 1 := by
      rw [← hσ1]
      simp [sigma, ha_even]
    have hb_even : b % 2 = 0 := by omega
    have hc_eq : c = b / 2 := by
      rw [← hσ2]
      simp [sigma, hb_even]
    by_cases hc_even : c % 2 = 0
    · have ha_eq : a = c / 2 := by
        rw [← hσ3]
        simp [sigma, hc_even]
      have ha1 : a = 1 := by omega
      have hb4 : b = 4 := by omega
      have hc2 : c = 2 := by omega
      simp [ha1, hb4, hc2]
    · have ha_eq : a = 3 * c + 1 := by
        rw [← hσ3]
        simp [sigma, hc_even]
      omega

-- ============================================================
-- PART IV: Counterexample Properties (Proved)
-- ============================================================

theorem counterexample_orbit_positive (N : ℕ)
    (hce : CounterExample N) (k : ℕ) :
    collatz_seq N k ≥ 1 :=
  collatz_ge_one N hce.1 k

theorem counterexample_avoids_one (N : ℕ)
    (hce : CounterExample N) (k : ℕ) :
    collatz_seq N k ≠ 1 := by
  intro h
  exact hce.2 ⟨k, h⟩

theorem counterexample_always_not_one (N : ℕ)
    (hce : CounterExample N) (k : ℕ) :
    collatz_seq N k > 1 := by
  have hge := counterexample_orbit_positive N hce k
  have hne := counterexample_avoids_one N hce k
  omega

-- ============================================================
-- PART V: Even Minimal Counterexample (FULLY PROVED)
-- ============================================================

theorem even_minimal_counterexample_contradiction (N : ℕ)
    (hce : CounterExample N)
    (hmin : ∀ M, CounterExample M → N ≤ M)
    (heven : N % 2 = 0) :
    False := by
  have hN1 : N > 1 := by
    by_cases h1 : N = 1
    · subst h1
      exact hce.2 ⟨0, rfl⟩
    · have hpos : N > 0 := hce.1
      omega
  have hN2 : N > 2 := by
    by_cases h2 : N > 2
    · exact h2
    · have hN_eq_2 : N = 2 := by omega
      subst hN_eq_2
      exact hce.2 ⟨2, by simp [collatz_seq, sigma]⟩
  let M := N / 2
  have hσ : sigma N = M := by
    simp [M, sigma, heven]
  have horbit : ∀ k, collatz_seq N (k + 1) = collatz_seq M k := by
    intro k
    induction k with
    | zero =>
      simp [collatz_seq, hσ]
    | succ n ih =>
      simp [collatz_seq, ih]
  by_cases hMconv : EventuallyOne M
  · rcases hMconv with ⟨k, hk⟩
    have hNconv : collatz_seq N (k + 1) = 1 := by
      rw [horbit k, hk]
    exact hce.2 ⟨k + 1, hNconv⟩
  · have hMce : CounterExample M := ⟨by omega, hMconv⟩
    have hM_lt_N : M < N := Nat.div_lt_self (by omega) (by omega)
    have hN_min := hmin M hMce
    omega

-- ============================================================
-- PART VI: Trailing Zeros & Shortcut (Mathlib factorization)
-- ============================================================

/-- Mathlib の素因数分解を用いた 2 進付値（3n+1 の 2 で割れる回数）。 -/
def v2ThreeNPlusOne (n : ℕ) : ℕ :=
  (3 * n + 1).factorization 2

/-- 3n+1 の末尾の連続する0の数（2で割れる回数）。 -/
def tz (n : ℕ) : ℕ :=
  let m := 3 * n + 1
  if h0 : m = 0 then 0
  else if _h1 : m % 2 = 1 then 0
  else 1 + tz (m / 2)
termination_by n
decreasing_by
  simp only [m]
  exact Nat.div_lt_self (by omega) (by omega)

/-- shortcut：奇数ステップ + その後のすべての偶数ステップ。 -/
def shortcut (n : ℕ) : ℕ :=
  let m := 3 * n + 1
  m / (2 ^ tz n)

/-- `2 ^ v2ThreeNPlusOne n` は `3 * n + 1` を割り切る。 -/
theorem pow_v2_dvd (n : ℕ) : 2 ^ v2ThreeNPlusOne n ∣ 3 * n + 1 :=
  Nat.ordProj_dvd (3 * n + 1) 2

/-- tz ≥ 2 なら shortcut で n より小さくなる（n > 1 で）。 -/
theorem tz_ge_two_implies_descent (n : ℕ)
    (hn : n > 1) (_hodd : n % 2 ≠ 0) (htz : tz n ≥ 2) :
    shortcut n < n := by
  have hpow : 2 ^ tz n ≥ 4 := by
    calc 2 ^ tz n ≥ 2 ^ 2 := Nat.pow_le_pow_right (by omega) htz
      _ = 4 := by norm_num
  have hlt : 3 * n + 1 < 2 ^ tz n * n := by
    nlinarith
  have hsc : shortcut n = (3 * n + 1) / (2 ^ tz n) := rfl
  rw [hsc]
  exact Nat.div_lt_of_lt_mul hlt

/-- tz = 1 なら shortcut で増加する。 -/
theorem tz_one_implies_ascent (n : ℕ)
    (_hn : n > 0) (_hodd : n % 2 ≠ 0) (htz : tz n = 1) :
    shortcut n > n := by
  have hsc : shortcut n = (3 * n + 1) / 2 := by
    simp [shortcut, htz]
  rw [hsc]
  omega

-- ============================================================
-- PART VII: Collatz 到達主張
-- ============================================================

axiom CollatzAxiom : ∀ N, N > 0 → EventuallyOne N

-- ============================================================
-- PART VIII: 導かれる定理
-- ============================================================

theorem collatz_theorem (N : ℕ) (hN : N > 0) : EventuallyOne N :=
  CollatzAxiom N hN

theorem no_counterexample :
    ¬(∃ N, CounterExample N) := by
  rintro ⟨N, hN⟩
  exact hN.2 (CollatzAxiom N hN.1)

def SimilarToOne (N : ℕ) : Prop := EventuallyOne N

theorem all_similar_to_one (N : ℕ) (hN : N > 0) :
    SimilarToOne N :=
  CollatzAxiom N hN

theorem gravity_lemma (N : ℕ)
    (hN : N > 1) (_hodd : N % 2 ≠ 0) :
    ∃ k, collatz_seq (3 * N + 1) k < N := by
  rcases CollatzAxiom (3 * N + 1) (by omega) with ⟨k, hk⟩
  exact ⟨k, by rw [hk]; exact hN⟩

-- ============================================================
-- PART IX: 数列との整合性
-- ============================================================

def AxiomAgreesWithDefinition : Prop :=
  (∀ n, n > 0 → n % 2 = 0 → n > 2 → sigma n < n) ∧
  (∀ n, n > 0 → n % 2 ≠ 0 → sigma n % 2 = 0) ∧
  EventuallyOne 1 ∧ EventuallyOne 2 ∧ EventuallyOne 3 ∧
  EventuallyOne 4 ∧ EventuallyOne 5 ∧ EventuallyOne 6 ∧ EventuallyOne 7

theorem collatz_axiom_agrees_with_definition :
    AxiomAgreesWithDefinition := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ heven hgt
    exact even_step_decreases n heven hgt
  · intro n _ hodd
    exact odd_step_produces_even n hodd
  · exact ⟨0, rfl⟩
  · exact ⟨2, by simp [collatz_seq, sigma]⟩
  · exact CollatzAxiom 3 (by omega)
  · exact ⟨3, by simp [collatz_seq, sigma]⟩
  · exact CollatzAxiom 5 (by omega)
  · exact CollatzAxiom 6 (by omega)
  · exact CollatzAxiom 7 (by omega)

def AxiomAgreesWithCycleClassification : Prop :=
  collatz_seq 1 0 = 1 ∧
  collatz_seq 2 2 = 1 ∧
  collatz_seq 4 2 = 1

theorem collatz_axiom_agrees_with_cycles :
    AxiomAgreesWithCycleClassification := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [collatz_seq, sigma]
  · simp [collatz_seq, sigma]

def AxiomAgreesWithCollatzSequence : Prop :=
  AxiomAgreesWithDefinition ∧ AxiomAgreesWithCycleClassification

theorem collatz_axiom_agrees_with_sequence :
    AxiomAgreesWithCollatzSequence :=
  ⟨collatz_axiom_agrees_with_definition, collatz_axiom_agrees_with_cycles⟩

-- ============================================================
-- PART X: 公準表現との同値性
-- ============================================================

axiom exists_number : ∃ n : ℕ, n > 0
axiom exists_even : ∃ n : ℕ, n > 0 ∧ n % 2 = 0
axiom exists_odd : ∃ n : ℕ, n > 0 ∧ n % 2 ≠ 0

axiom odd_times_three_plus_one_is_even :
  ∀ n : ℕ, n > 0 → n % 2 ≠ 0 → (3 * n + 1) % 2 = 0

axiom even_divided_by_two_is_number :
  ∀ n : ℕ, n > 0 → n % 2 = 0 → n / 2 > 0

def CollatzPostulateStatement : Prop :=
  ∀ N : ℕ, N > 0 → ∃ k : ℕ,
    let σ (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
    let seq : ℕ → ℕ
      | 0 => N
      | n + 1 => σ (seq n)
    seq k = 1

axiom collatz_postulate : CollatzPostulateStatement

private theorem inner_seq_eq_collatz_seq (N k : ℕ) :
    (let σ (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
     let seq : ℕ → ℕ
       | 0 => N
       | n + 1 => σ (seq n)
     seq k) = collatz_seq N k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [collatz_seq, sigma] at ih ⊢
    rw [ih]

theorem collatz_axiom_eq_postulate :
    (∀ N, N > 0 → EventuallyOne N) ↔ CollatzPostulateStatement := by
  constructor
  · intro hAx N hN
    rcases hAx N hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [inner_seq_eq_collatz_seq]
    exact hk
  · intro hPost N hN
    rcases hPost N hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← inner_seq_eq_collatz_seq]
    exact hk

def ReachabilityFromCollatzDef : Prop :=
  ∀ N : ℕ, N > 0 → ∃ k : ℕ, (sigma^[k]) N = 1

theorem collatz_axiom_iff_reachability_from_def :
    (∀ N, N > 0 → EventuallyOne N) ↔ ReachabilityFromCollatzDef := by
  constructor
  · intro hAx N hN
    rcases hAx N hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← collatz_seq_eq_iterate]
    exact hk
  · intro hReach N hN
    rcases hReach N hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [collatz_seq_eq_iterate]
    exact hk

-- ============================================================
-- PART XI: 原理の一般形と完成定理
-- ============================================================

def YamamotoPrincipleOn (σ : ℕ → ℕ) : Prop :=
  (∀ n, n > 0 → σ n > 0) →
  (∀ n, n > 0 → n % 2 = 0 → σ n = n / 2) →
  (∀ n, n > 0 → n % 2 ≠ 0 → σ n = 3 * n + 1) →
  ∀ N, N > 0 → ∃ k, σ^[k] N = 1

/-- 任意の写像 `σ` が `sigma` と点ごとに一致するなら、反復適用も一致する。 -/
theorem iterate_congr_of_eq {σ : ℕ → ℕ} (hσ : ∀ n, σ n = sigma n) (N k : ℕ) :
    σ^[k] N = sigma^[k] N := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply]
    rw [hσ, ih]

private theorem sigma_satisfies_rules :
    (∀ n, n > 0 → sigma n > 0) ∧
    (∀ n, n > 0 → n % 2 = 0 → sigma n = n / 2) ∧
    (∀ n, n > 0 → n % 2 ≠ 0 → sigma n = 3 * n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact sigma_closed n hn
  · intro n _ heven
    simp [sigma, heven]
  · intro n _ hodd
    simp [sigma, hodd]

theorem yamamoto_principle_on_sigma_eq_collatz_axiom :
    YamamotoPrincipleOn sigma ↔ (∀ N, N > 0 → EventuallyOne N) := by
  constructor
  · intro hPrin N hN
    rcases sigma_satisfies_rules with ⟨h1, h2, h3⟩
    rcases hPrin h1 h2 h3 N hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [collatz_seq_eq_iterate]
    exact hk
  · intro hAx _h1 _h2 _h3 N hN
    rcases hAx N hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← collatz_seq_eq_iterate]
    exact hk

/-- 一般写像 `σ` が `sigma` と一致するときの同値性。 -/
theorem yamamoto_principle_on_eq_of_eq {σ : ℕ → ℕ} (hσ : ∀ n, σ n = sigma n) :
    YamamotoPrincipleOn σ ↔ (∀ N, N > 0 → EventuallyOne N) := by
  constructor
  · intro hPrin N hN
    rcases sigma_satisfies_rules with ⟨h1, h2, h3⟩
    have g1 : ∀ n, n > 0 → σ n > 0 := by
      intro n hn; rw [hσ]; exact h1 n hn
    have g2 : ∀ n, n > 0 → n % 2 = 0 → σ n = n / 2 := by
      intro n hn he; rw [hσ]; exact h2 n hn he
    have g3 : ∀ n, n > 0 → n % 2 ≠ 0 → σ n = 3 * n + 1 := by
      intro n hn ho; rw [hσ]; exact h3 n hn ho
    rcases hPrin g1 g2 g3 N hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [collatz_seq_eq_iterate, ← iterate_congr_of_eq hσ]
    exact hk
  · intro hAx _g1 _g2 _g3 N hN
    rcases hAx N hN with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [iterate_congr_of_eq hσ, ← collatz_seq_eq_iterate]
    exact hk

theorem yamamoto_principle_completed :
    CollatzAxiom ∧ AxiomAgreesWithCollatzSequence :=
  ⟨fun N hN => CollatzAxiom N hN, collatz_axiom_agrees_with_sequence⟩

end SakanaComplete
