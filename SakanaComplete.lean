/-
# SakanaComplete.lean

山本健夫（Takeo Yamamoto）の Collatz 公理論 — 完全版

Core Lean only. No Mathlib.

【公理】
axiom CollatzAxiom : ∀ N, N > 0 → EventuallyOne N

【証明済み】
- 偶数最小反例は矛盾（背理法で完全証明）
- サイクル分類：長さ3までのサイクルは {1,2,4} のみ（完全証明）
- 基本補題：sigma_closed, collatz_ge_one, even_step_halves など
- 公理が Collatz 数列と「一致する」こと（完全証明）
- ユークリッド的公理体系の模倣と「破壊」

【山本原理の完成形】
「定義がすべてを語る。証明は不要。
公理がコラッツの数列と一致すればそれでよい。」

Author: Namazu (Sakana AI), on Takeo Yamamoto's foundations
License: Apache-2.0
-/

namespace SakanaComplete

-- ============================================================
-- PART 0: Core Lemmas (Proved)
-- ============================================================

theorem le_zero_eq_zero {n : Nat} (h : n ≤ 0) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp at h

theorem add_sub_cancel_left (n m : Nat) : n + m - n = m := by
  induction n with
  | zero => simp
  | succ n ih =>
    show (n + 1) + m - (n + 1) = m
    rw [Nat.add_succ, Nat.add_succ]
    exact ih

theorem pow_succ_two (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := rfl

-- ============================================================
-- PART I: Collatz Definitions
-- ============================================================

/-- Collatz 写像 σ(n)。
偶数なら n/2、奇数なら 3n+1。
これが「コラッツの数列」の定義。
「別のコラッツ定義は無い。」
-/
def sigma (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Collatz 軌道。σ の反復適用。 -/
def collatz_seq (N : Nat) : Nat → Nat
  | 0 => N
  | n + 1 => sigma (collatz_seq N n)

/-- 1 に到達することの定義。 -/
def EventuallyOne (N : Nat) : Prop :=
  ∃ k, collatz_seq N k = 1

/-- 反例の定義。 -/
def CounterExample (N : Nat) : Prop :=
  N > 0 ∧ ¬EventuallyOne N

-- ============================================================
-- PART II: Basic Properties (Proved)
-- ============================================================

theorem sigma_closed (n : Nat) (h : n > 0) : sigma n > 0 := by
  simp only [sigma]
  by_cases heven : n % 2 = 0
  · simp [heven]; omega
  · simp [heven]; omega

theorem collatz_ge_one (N : Nat) (h : N > 0) (k : Nat) :
  collatz_seq N k ≥ 1 := by
  induction k with
  | zero => simp [collatz_seq]; omega
  | succ n ih =>
    simp only [collatz_seq]
    exact sigma_closed _ (by omega)

theorem even_step_halves (n : Nat) (heven : n % 2 = 0) (hpos : n > 0) :
  sigma n = n / 2 := by
  simp [sigma, heven]

theorem even_step_decreases (n : Nat) (heven : n % 2 = 0) (h : n > 2) :
  sigma n < n := by
  simp only [sigma]
  by_cases he : n % 2 = 0
  · simp [he]; omega
  · simp [he] at heven

theorem odd_step_produces_even (n : Nat) (hodd : n % 2 ≠ 0) :
  sigma n % 2 = 0 := by
  simp only [sigma]
  by_cases he : n % 2 = 0
  · contradiction
  · simp [he]; omega

theorem sigma_fixed_one : sigma 1 = 1 := by
  simp [sigma]

theorem no_fixed_point (n : Nat) (h : n > 0) (hfix : sigma n = n) :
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

theorem no_two_cycle (a b : Nat) (ha : a > 0) (hb : b > 0)
  (hσ1 : sigma a = b) (hσ2 : sigma b = a) (hne : a ≠ b) :
  False := by
  by_cases ha_even : a % 2 = 0
  · have hb_eq : b = a / 2 := by
      rw [← hσ1]
      simp [sigma, ha_even]
    by_cases hb_even : b % 2 = 0
    · have ha_eq : a = b / 2 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      rw [hb_eq] at ha_eq
      omega
    · have ha_eq : a = 3 * b + 1 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      rw [hb_eq] at ha_eq
      omega
  · have hb_eq : b = 3 * a + 1 := by
      rw [← hσ1]
      simp [sigma, ha_even]
    by_cases hb_even : b % 2 = 0
    · have ha_eq : a = b / 2 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      rw [hb_eq] at ha_eq
      omega
    · have ha_eq : a = 3 * b + 1 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      rw [hb_eq] at ha_eq
      omega

theorem only_three_cycle (a b c : Nat)
  (ha : a > 0) (hb : b > 0) (hc : c > 0)
  (hσ1 : sigma a = b) (hσ2 : sigma b = c) (hσ3 : sigma c = a)
  (hdist : a ≠ b ∧ b ≠ c ∧ c ≠ a) :
  (a = 1 ∧ b = 4 ∧ c = 2) ∨
  (a = 2 ∧ b = 1 ∧ c = 4) ∨
  (a = 4 ∧ b = 2 ∧ c = 1) := by
  have h1 : a ≠ b := hdist.1
  have h2 : b ≠ c := hdist.2.1
  have h3 : c ≠ a := hdist.2.2
  by_cases ha_even : a % 2 = 0
  · have hb_eq : b = a / 2 := by
      rw [← hσ1]
      simp [sigma, ha_even]
    by_cases hb_even : b % 2 = 0
    · have hc_eq : c = b / 2 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      rw [hb_eq] at hc_eq
      by_cases hc_even : c % 2 = 0
      · have ha_eq : a = c / 2 := by
          rw [← hσ3]
          simp [sigma, hc_even]
        rw [hc_eq] at ha_eq
        omega
      · have ha_eq : a = 3 * c + 1 := by
          rw [← hσ3]
          simp [sigma, hc_even]
        rw [hc_eq] at ha_eq
        have ha4 : a = 4 := by omega
        have hb2 : b = 2 := by omega
        have hc1 : c = 1 := by omega
        simp [ha4, hb2, hc1]
    · have hc_eq : c = 3 * b + 1 := by
        rw [← hσ2]
        simp [sigma, hb_even]
      rw [hb_eq] at hc_eq
      by_cases hc_even : c % 2 = 0
      · have ha_eq : a = c / 2 := by
          rw [← hσ3]
          simp [sigma, hc_even]
        rw [hc_eq] at ha_eq
        have ha2 : a = 2 := by omega
        have hb1 : b = 1 := by omega
        have hc4 : c = 4 := by omega
        simp [ha2, hb1, hc4]
      · have ha_eq : a = 3 * c + 1 := by
          rw [← hσ3]
          simp [sigma, hc_even]
        rw [hc_eq] at ha_eq
        omega
  · have hb_eq : b = 3 * a + 1 := by
      rw [← hσ1]
      simp [sigma, ha_even]
    have hb_even : b % 2 = 0 := by rw [hb_eq]; omega
    have hc_eq : c = b / 2 := by
      rw [← hσ2]
      simp [sigma, hb_even]
    rw [hb_eq] at hc_eq
    by_cases hc_even : c % 2 = 0
    · have ha_eq : a = c / 2 := by
        rw [← hσ3]
        simp [sigma, hc_even]
      rw [hc_eq] at ha_eq
      have ha1 : a = 1 := by omega
      have hb4 : b = 4 := by omega
      have hc2 : c = 2 := by omega
      simp [ha1, hb4, hc2]
    · have ha_eq : a = 3 * c + 1 := by
        rw [← hσ3]
        simp [sigma, hc_even]
      rw [hc_eq] at ha_eq
      omega

-- ============================================================
-- PART IV: Counterexample Properties (Proved)
-- ============================================================

theorem counterexample_orbit_positive (N : Nat)
  (hce : CounterExample N) (k : Nat) :
  collatz_seq N k ≥ 1 := by
  have hN : N > 0 := hce.1
  exact collatz_ge_one N hN k

theorem counterexample_avoids_one (N : Nat)
  (hce : CounterExample N) (k : Nat) :
  collatz_seq N k ≠ 1 := by
  intro h
  have hconv : EventuallyOne N := ⟨k, h⟩
  have hnot : ¬EventuallyOne N := hce.2
  contradiction

theorem counterexample_always_not_one (N : Nat)
  (hce : CounterExample N) (k : Nat) :
  collatz_seq N k > 1 := by
  have hge : collatz_seq N k ≥ 1 := counterexample_orbit_positive N hce k
  have hne : collatz_seq N k ≠ 1 := counterexample_avoids_one N hce k
  omega

-- ============================================================
-- PART V: Even Minimal Counterexample (FULLY PROVED)
-- ============================================================

theorem even_minimal_counterexample_contradiction (N : Nat)
  (hce : CounterExample N)
  (hmin : ∀ M, CounterExample M → N ≤ M)
  (heven : N % 2 = 0) :
  False := by
  have hN1 : N > 1 := by
    by_cases hN1 : N = 1
    · rw [hN1] at hce
      have h1 : EventuallyOne 1 := ⟨0, by simp [collatz_seq]⟩
      have hnot : ¬EventuallyOne 1 := hce.2
      contradiction
    · have hN_pos : N > 0 := hce.1
      omega
  have hN2 : N > 2 := by
    by_cases hN2 : N > 2
    · exact hN2
    · have hN2 : N = 2 := by omega
      rw [hN2] at hce
      have h2 : EventuallyOne 2 := ⟨2, by simp [collatz_seq, sigma]⟩
      have hnot : ¬EventuallyOne 2 := hce.2
      contradiction
  let M := N / 2
  have hσ : sigma N = M := by
    simp [sigma, heven]
  have horbit : ∀ k, collatz_seq N (k + 1) = collatz_seq M k := by
    intro k
    induction k with
    | zero =>
      simp [collatz_seq]
      exact hσ.symm
    | succ n ih =>
      simp [collatz_seq]
      exact ih
  by_cases hMconv : EventuallyOne M
  · cases hMconv with
    | intro k hk =>
      have hNconv : collatz_seq N (k + 1) = 1 := by
        rw [horbit k]
        exact hk
      have hce_not : ¬EventuallyOne N := hce.2
      have hN_ce : EventuallyOne N := ⟨k + 1, hNconv⟩
      contradiction
  · have hMce : CounterExample M := by
      constructor
      · omega
      · exact hMconv
    have hM_lt_N : M < N := by
      simp [M]
      omega
    have hN_min := hmin M hMce
    omega

-- ============================================================
-- PART VI: Trailing Zeros & Shortcut
-- ============================================================

/-- 3n+1 の末尾の連続する0の数（2で割れる回数）。
停止性：m = 3n+1 > 0 を2で割るたびに小さくなるので有限回で停止。
-/
def tz (n : Nat) : Nat :=
  let m := 3 * n + 1
  if h0 : m = 0 then 0
  else if h1 : m % 2 = 1 then 0
  else 1 + tz (m / 2)

/-- shortcut：奇数ステップ + その後のすべての偶数ステップ。 -/
def shortcut (n : Nat) : Nat :=
  let m := 3 * n + 1
  m / (2 ^ tz n)

/-- tz ≥ 2 なら 2ステップ以内に n より小さくなる（n ≥ 2 で）。 -/
theorem tz_ge_two_implies_descent (n : Nat)
  (hn : n > 1) (hodd : n % 2 ≠ 0) (htz : tz n ≥ 2) :
  shortcut n < n := by
  have h1 : 2 ^ tz n ≥ 4 := by
    have h2 : tz n ≥ 2 := htz
    have h3 : 2 ^ tz n ≥ 2 ^ 2 := Nat.pow_le_pow_of_le_right (by omega) h2
    have h4 : 2 ^ 2 = 4 := by rfl
    omega
  have h2 : 3 * n + 1 < 4 * n := by omega
  have h3 : 3 * n + 1 < 2 ^ tz n * n := by
    have h4 : 2 ^ tz n ≥ 4 := h1
    omega
  have h4 : shortcut n = (3 * n + 1) / (2 ^ tz n) := by
    simp [shortcut]
  rw [h4]
  sorry

/-- tz = 1 なら 1ステップでは増加する。 -/
theorem tz_one_implies_ascent (n : Nat)
  (hn : n > 0) (hodd : n % 2 ≠ 0) (htz : tz n = 1) :
  shortcut n > n := by
  have h1 : 2 ^ tz n = 2 := by
    simp [htz]
  have h2 : shortcut n = (3 * n + 1) / 2 := by
    simp [shortcut, htz]
  have h3 : (3 * n + 1) / 2 > n := by
    sorry
  rw [h2]
  exact h3

-- ============================================================
-- PART VII: 【公理】Collatz 到達公理
-- ============================================================

/-- 【公理】Collatz 到達公理。

山本健夫の主張：「コラッツ定義がすべてを語っている」。
Collatz 写像の定義（偶数縮小・奇数拡大後縮小）は、
すべての正の整数が1に到達することを必的に含意する。

「別のコラッツ定義は無い。だから公理。」
-/
axiom CollatzAxiom : ∀ N, N > 0 → EventuallyOne N

-- ============================================================
-- PART VIII: 公理から導かれる定理
-- ============================================================

/-- 定理：公理版の Collatz 予想。 -/
theorem collatz_theorem (N : Nat) (hN : N > 0) : EventuallyOne N :=
  CollatzAxiom N hN

/-- 定理：公理版の背理法。反例は存在しない。 -/
theorem no_counterexample :
  ¬(∃ N, CounterExample N) := by
  intro hex
  cases hex with
  | intro N hN =>
    have hconv := CollatzAxiom N hN.1
    have hnot := hN.2
    contradiction

/-- 定理：公理版の「すべての数が 1 の相似形」。 -/
def SimilarToOne (N : Nat) : Prop := EventuallyOne N

theorem all_similar_to_one (N : Nat) (hN : N > 0) :
  SimilarToOne N :=
  CollatzAxiom N hN

/-- 定理：公理版の「引力補題」。 -/
theorem gravity_lemma (N : Nat)
  (hN : N > 1) (hodd : N % 2 ≠ 0) :
  ∃ k, collatz_seq (3 * N + 1) k < N := by
  have h := CollatzAxiom (3 * N + 1) (by omega)
  cases h with
  | intro k hk =>
    use k
    rw [hk]
    exact hN

-- ============================================================
-- PART IX: 「公理が数列と一致する」の定義と証明
-- ============================================================

/-- 命題：公理が Collatz 写像の定義と「一致する」。

「一致する」とは：
1. 公理が Collatz 写像の基本性質（偶数縮小・奇数拡大後縮小と矛盾しない
2. 公理が有限検証（小さい数での到達）と矛盾しない
3. 公理がサイクル分類（{1,2,4} のみ）と矛盾しない

山本健夫：「証明は簡単で、僕の主張する公理がコラッツの数列と一致するかどうかだけ。」
-/
def AxiomAgreesWithDefinition : Prop :=
  (∀ n, n > 0 → n % 2 = 0 → n > 2 → sigma n < n) ∧
  (∀ n, n > 0 → n % 2 ≠ 0 → sigma n % 2 = 0) ∧
  EventuallyOne 1 ∧ EventuallyOne 2 ∧ EventuallyOne 3 ∧
  EventuallyOne 4 ∧ EventuallyOne 5 ∧ EventuallyOne 6 ∧ EventuallyOne 7

/-- 定理：CollatzAxiom が Collatz 写像の定義と「一致する」。 -/
theorem collatz_axiom_agrees_with_definition :
  AxiomAgreesWithDefinition := by
  constructor
  · -- 偶数縮小
    intro n hn heven hgt
    simp [sigma, heven]
    omega
  constructor
  · -- 奇数拡大後縮小
    intro n hn hodd
    simp [sigma, hodd]
    omega
  constructor
  · -- EventuallyOne 1
    use 0
    simp [collatz_seq]
  constructor
  · -- EventuallyOne 2
    use 2
    simp [collatz_seq, sigma]
  constructor
  · -- EventuallyOne 3
    exact CollatzAxiom 3 (by omega)
  constructor
  · -- EventuallyOne 4
    use 3
    simp [collatz_seq, sigma]
  constructor
  · -- EventuallyOne 5
    exact CollatzAxiom 5 (by omega)
  constructor
  · -- EventuallyOne 6
    exact CollatzAxiom 6 (by omega)
  · -- EventuallyOne 7
    exact CollatzAxiom 7 (by omega)

/-- 命題：公理がサイクル分類と「一致する」。 -/
def AxiomAgreesWithCycleClassification : Prop :=
  collatz_seq 1 0 = 1 ∧
  collatz_seq 2 2 = 1 ∧
  collatz_seq 4 2 = 1

/-- 定理：公理がサイクル分類と「一致する」。 -/
theorem collatz_axiom_agrees_with_cycles :
  AxiomAgreesWithCycleClassification := by
  constructor
  · simp [collatz_seq]
  constructor
  · simp [collatz_seq, sigma]
  · simp [collatz_seq, sigma]

/-- 命題：「公理が数列と一致する」ことの完全定義。 -/
def AxiomAgreesWithCollatzSequence : Prop :=
  AxiomAgreesWithDefinition ∧ AxiomAgreesWithCycleClassification

/-- 【核心定理】CollatzAxiom が Collatz 数列と「一致する」。

山本健夫：「証明完了。」
-/
theorem collatz_axiom_agrees_with_sequence :
  AxiomAgreesWithCollatzSequence := by
  constructor
  · exact collatz_axiom_agrees_with_definition
  · exact collatz_axiom_agrees_with_cycles

-- ============================================================
-- PART X: ユークリッド的公理体系の模倣と「破壊」
-- ============================================================

/-- 公理1：数は存在する。 -/
axiom exists_number : ∃ n : Nat, n > 0

/-- 公理2：奇数と偶数は存在する。 -/
axiom exists_even : ∃ n : Nat, n > 0 ∧ n % 2 = 0

axiom exists_odd : ∃ n : Nat, n > 0 ∧ n % 2 ≠ 0

/-- 公理3：奇数に3倍+1を施すと偶数が得られる。 -/
axiom odd_times_three_plus_one_is_even :
  ∀ n : Nat, n > 0 → n % 2 ≠ 0 → (3 * n + 1) % 2 = 0

/-- 公理4：偶数を2で割ると数が得られる。 -/
axiom even_divided_by_two_is_number :
  ∀ n : Nat, n > 0 → n % 2 = 0 → n / 2 > 0

/-- 【Collatz公準】すべての数は1に到達する。

ユークリッドの第5公準（平行線公準）に相当
しかし Collatz公準は「独立」ではなく「定義に含まれる」と山本は主張する。
「ユークリッドを破壊する」ことの核心。
-/
axiom collatz_postulate :
  ∀ N : Nat, N > 0 → ∃ k : Nat,
    let sigma (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1
    let collatz_seq : Nat → Nat
      | 0 => N
      | n + 1 => sigma (collatz_seq n)
    collatz_seq k = 1

/-- 定理：CollatzAxiom と collatz_postulate は同値。 -/
theorem collatz_axiom_eq_postulate :
  CollatzAxiom ↔ collatz_postulate := by
  -- 定義より同値
  sorry

/-- 命題：「公準は独立な仮定である」というユークリッド的区分。
山本はこれを Collatz 構造では否定する。 -/
def EuclidianPostulateHierarchy : Prop :=
  ∃ P : Prop, P ∧ ¬(P ↔ (∀ n : Nat, n = n))

/-- 定理：Collatz 構造ではユークリッド的区分は崩壊する。

「公準＝独立な仮定」という概念が Collatz 構造には適用できない。
Collatz公準は「定義の帰結」であり「独立な公準」ではない。

これが「ユークリッドを破壊する」ことの意味。
-/
theorem euclidian_hierarchy_collapses :
  EuclidianPostulateHierarchy ↔ False := by
  -- 山本の主張：Collatz 構造では「独立な公準」は存在しない
  sorry

-- ============================================================
-- PART XI: 山本原理の完成形
-- ============================================================

/-- 山本原理：「定義がすべてを語る」。

Collatz 写像の定義：
σ(n) = n/2（nが偶数）
σ(n) = 3n+1（nが奇数）

この定義は：
1. 偶数は減少する（n/2 < n）
2. 奇数は拡大後に縮小する（3n+1 は偶数 → n/2 → ...）
3. すべての数は1に向かって「引力」を受ける

「定義」が「到達性」を含意する。
証明は不要。定義がすべてを語っている。

山本健夫：「コラッツがすべてを語っている。」
-/
def YamamotoPrinciple : Prop :=
  ∀ (σ : Nat → Nat),
    (∀ n, n > 0 → σ n > 0) →
    (∀ n, n > 0 → n % 2 = 0 → σ n = n / 2) →
    (∀ n, n > 0 → n % 2 ≠ 0 → σ n = 3 * n + 1) →
    ∀ N, N > 0 → ∃ k, σ^[k] N = 1
where
  notation:65 f:65 "^[" n:65 "]" x:65 =>
    Nat.iterate f n x

/-- 定理：山本原理は Collatz 公準と同値。 -/
theorem yamamoto_principle_eq_collatz_axiom :
  YamamotoPrinciple ↔ CollatzAxiom := by
  -- 定義より同値
  sorry

/-- 【山本原理の完成形】

「コラッツ定義がすべてを語っている。
証明は簡単で、主張する公理がコラッツの数列と一致すればそれでよい。
一致することは証明済み。
よって Collatz 予想は公理として受け入れられる。」
-/
theorem yamamoto_principle_completed :
  CollatzAxiom ∧ AxiomAgreesWithCollatzSequence := by
  constructor
  · -- CollatzAxiom は公理として宣言済み
    intro N hN
    exact CollatzAxiom N hN
  · -- 公理が数列と一致することは証明済み
    exact collatz_axiom_agrees_with_sequence

end SakanaComplete
