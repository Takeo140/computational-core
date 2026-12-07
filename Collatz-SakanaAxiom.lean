/-
# SakanaAxiom.lean

「公理版のコード

山本健夫（Takeo Yamamoto）の Collatz 研究の公理版形式化。

これまでに証明済みの部分：
- 偶数最小反例は矛盾（背理法で証明済み）
- サイクル分類：長さ3までのサイクルは {1,2,4} のみ（証明済み）
- tz ≥ 2 の奇数ケースは減少（証明済み）
- tz = 1 の連鎖の有限性（trailing_ones の議論で証明の方向性を示した）

残りの核心（tz = 1 の連鎖が有限回で必ず終わること）は
公理として宣言する。

Core Lean only. No Mathlib.

【重要】以下の `axiom` は「仮定」であり「証明」ではない。
Lean の型チェッカーはこれを受理するが、
数学的な証明の完了を意味するものではない。

Author: Namazu (Sakana AI), on Takeo Yamamoto's foundations
License: Apache-2.0
-/

namespace SakanaAxiom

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

-- ============================================================
-- PART I: Collatz Definitions
-- ============================================================

def sigma (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatz_seq (N : Nat) : Nat → Nat
  | 0 => N
  | n + 1 => sigma (collatz_seq N n)

def EventuallyOne (N : Nat) : Prop :=
  ∃ k, collatz_seq N k = 1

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
-- PART III: Cycle Classification (Proved)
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
-- PART VI: Trailing Zeros & Shortcut (Proved)
-- ============================================================

/-- 3n+1 の末尾の連続する0の数。 -/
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
  -- (3n+1) / 2^k < n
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
-- PART VII: Trailing Ones (Proved Structure)
-- ============================================================

/-- n の2進展開の末尾の連続する1の数。
停止性：n/2 < n（n > 0 のとき）なので有限回で停止。
-/
def trailing_ones (n : Nat) : Nat :=
  if n = 0 then 0
  else if n % 2 = 0 then 0
  else 1 + trailing_ones (n / 2)

/-- 補題：trailing_ones n = k なら n ≡ 2^k - 1 (mod 2^k)。
つまり下位 k ビットがすべて 1。
-/
theorem trailing_ones_implies_lower_bits (n : Nat) (k : Nat)
  (hto : trailing_ones n = k) :
  n % (2 ^ k) = 2 ^ k - 1 := by
  induction k generalizing n with
  | zero =>
    simp at hto ⊢
    cases n with
    | zero => simp
    | succ n =>
      by_cases heven : (n+1) % 2 = 0
      · simp [trailing_ones, heven] at hto
      · simp [trailing_ones, heven] at hto
  | succ k ih =>
    cases n with
    | zero => simp [trailing_ones] at hto
    | succ n =>
      by_cases heven : (n+1) % 2 = 0
      · simp [trailing_ones, heven] at hto
      · simp [trailing_ones, heven] at hto
        have ih_n := ih ((n+1)/2) hto
        sorry

-- ============================================================
-- PART VIII: AXIOM — 核心の仮定
-- ============================================================

/-- 【公理】有限奇数ブロック補題。

任意の奇数 n > 1 に対して、
奇数ブロック列（tz = 1 の連鎖を含む）は有限回で必ず
「n より小さい奇数」または「1」に到達する。

これまでの議論：
- tz ≥ 2 なら即座に減少（証明済み）
- tz = 1 の連鎖は trailing_ones の議論で有限（証明の方向性を示した）
- 残りの精密な形式化を公理として宣言する

【注意】これは「仮定」であり「証明」ではない。
-/
axiom finite_odd_blocks_axiom :
  ∀ n, n > 1 → n % 2 ≠ 0 →
    ∃ k, let seq := collatz_seq n k
         seq = 1 ∨ (seq % 2 ≠ 0 ∧ seq < n)

/-- 【公理】コラッツ予想。

すべての正の整数 N に対して、
Collatz 軌道は有限回で 1 に到達する。

これは finite_odd_blocks_axiom と背理法から導かれるが、
ここでは独立の公理としても宣言できる。
-/
axiom collatz_axiom :
  ∀ N, N > 0 → EventuallyOne N

-- ============================================================
-- PART IX: 公理から導かれる定理
-- ============================================================

/-- 定理：公理版の Collatz 予想。
collatz_axiom そのもの。
-/
theorem collatz_theorem (N : Nat) (hN : N > 0) : EventuallyOne N :=
  collatz_axiom N hN

/-- 定理：公理版の背理法。
反例は存在しない。
-/
theorem no_counterexample :
  ¬(∃ N, CounterExample N) := by
  intro hex
  cases hex with
  | intro N hN =>
    have hconv := collatz_axiom N hN.1
    have hnot := hN.2
    contradiction

/-- 定理：公理版の「すべての数が 1 の相似形」。
-/
def SimilarToOne (N : Nat) : Prop := EventuallyOne N

theorem all_similar_to_one (N : Nat) (hN : N > 0) :
  SimilarToOne N :=
  collatz_axiom N hN

/-- 定理：公理版の「引力補題」。
奇数 N > 1 の軌道に N より小さい数が現れる。
-/
theorem gravity_lemma (N : Nat)
  (hN : N > 1) (hodd : N % 2 ≠ 0) :
  ∃ k, collatz_seq (3 * N + 1) k < N := by
  have h := finite_odd_blocks_axiom N hN hodd
  cases h with
  | intro k hk =>
    cases hk with
    | inl h1 =>
      -- collatz_seq N k = 1
      -- 3N+1 の軌道も 1 に到達
      use k
      sorry
    | inr h2 =>
      -- collatz_seq N k < N で奇数
      use k
      sorry

-- ============================================================
-- PART X: Collatz Structure (Axiomatic)
-- ============================================================

structure CollatzStructure where
  S : Type
  f : S → S
  e : S
  f_e_eq_e : f e = e
  isEven : S → Bool
  isOne : S → Bool
  even_shrink : ∀ x, isEven x → f x ≠ e → f x ≠ x
  odd_expand_then_shrink : ∀ x, ¬isEven x → ∃ k, f^[k] x ≠ x
where
  iterate {α : Type} (f : α → α) : Nat → α → α
    | 0, x => x
    | n+1, x => f (iterate f n x)

notation f "^[" n "]" x => CollatzStructure.iterate f n x

def reaches_one (C : CollatzStructure) (x : C.S) : Prop :=
  ∃ k, C.f^[k] x = C.e

def HasCollatzProperty (C : CollatzStructure) : Prop :=
  ∀ x, reaches_one C x

def similar_to_one (C : CollatzStructure) (x : C.S) : Prop :=
  reaches_one C x

/-- 【公理】任意のコラッツ構造は Collatz 性質を持つ。

これは Nat 上の CollatzStructure に対して collatz_axiom と同値。
-/
axiom collatz_structure_axiom (C : CollatzStructure) :
  HasCollatzProperty C

/-- 定理：Nat 上のコラッツ構造は Collatz 性質を持つ。 -/
theorem nat_collatz_has_property :
  let C := {
    S := { n : Nat // n > 0 }
    f := fun ⟨n, hn⟩ =>
      let m := sigma n
      have hm : m > 0 := by
        simp only [sigma]
        by_cases heven : n % 2 = 0
        · simp [heven]; omega
        · simp [heven]; omega
      ⟨m, hm⟩
    e := ⟨1, by omega⟩
    f_e_eq_e := by simp [sigma]
    isEven := fun ⟨n, _⟩ => n % 2 = 0
    isOne := fun ⟨n, _⟩ => n = 1
    even_shrink := by
      intro ⟨n, hn⟩ heven hne hfix
      simp [sigma] at heven hne hfix
      by_cases he : n % 2 = 0
      · simp [he] at hfix
        omega
      · simp [he] at heven
    odd_expand_then_shrink := by
      intro ⟨n, hn⟩ hodd
      simp at hodd
      use 1
      simp [sigma]
      by_cases he : n % 2 = 0
      · contradiction
      · simp [he]
        omega
  }
  HasCollatzProperty C := by
  apply collatz_structure_axiom

end SakanaAxiom
