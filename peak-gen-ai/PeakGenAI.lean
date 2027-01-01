/-!
  PeakGenAI.lean
  License: Apache 2.0
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PeakGenAI

def WIN_SIZE : Nat := 4

structure SSMParams where
  a : ℚ
  b : ℚ
  c : ℚ
  deriving Repr, DecidableEq

structure HybridGenState where
  h    : ℚ
  ring : List ℚ
  deriving Repr, DecidableEq

def pushRing (cap : Nat) (buf : List ℚ) (x : ℚ) : List ℚ :=
  (x :: buf).take cap

theorem pushRing_length_le (cap : Nat) (buf : List ℚ) (x : ℚ) :
    (pushRing cap buf x).length ≤ cap := by
  unfold pushRing
  exact List.length_take_le' cap (x :: buf)

def localRecall (buf : List ℚ) : ℚ :=
  match buf with
  | []      => 0
  | _ :: _  => buf.sum / (buf.length : ℚ)

def selectParams (x : ℚ) : SSMParams :=
  let a := if x ≥ 0 then (8 / 10 : ℚ) else (5 / 10 : ℚ)
  { a := a, b := (2 / 10 : ℚ), c := (1 : ℚ) }

theorem selectParams_stable (x : ℚ) :
    0 ≤ (selectParams x).a ∧ (selectParams x).a ≤ 1 := by
  unfold selectParams
  split_ifs <;> norm_num

def hybridStep (st : HybridGenState) (x : ℚ) : HybridGenState × ℚ :=
  let p      := selectParams x
  let h'     := p.a * st.h + p.b * x
  let recall := localRecall st.ring
  let y      := x + (7 / 10 : ℚ) * (p.c * h') + (3 / 10 : ℚ) * recall
  let ring'  := pushRing WIN_SIZE st.ring y
  ({ h := h', ring := ring' }, y)

theorem hybridStep_zero_contracts (st : HybridGenState) :
    |(hybridStep st 0).1.h| ≤ |st.h| := by
  unfold hybridStep selectParams
  simp only [mul_zero, add_zero, ge_iff_le, le_refl, ↓reduceIte]
  rw [abs_mul]
  have h8 : |(8 / 10 : ℚ)| = 8 / 10 := by norm_num
  rw [h8]
  have hnn : 0 ≤ |st.h| := abs_nonneg st.h
  linarith

theorem hybridStep_ring_bounded (st : HybridGenState) (x : ℚ) :
    (hybridStep st x).1.ring.length ≤ WIN_SIZE := by
  unfold hybridStep
  exact pushRing_length_le WIN_SIZE st.ring _

def hybridGenerate (st : HybridGenState) : List ℚ → HybridGenState × List ℚ
  | []      => (st, [])
  | x :: xs =>
      let (st', y)  := hybridStep st x
      let (stF, ys) := hybridGenerate st' xs
      (stF, y :: ys)

theorem hybridGenerate_length (st : HybridGenState) (xs : List ℚ) :
    (hybridGenerate st xs).2.length = xs.length := by
  induction xs generalizing st with
  | nil => simp [hybridGenerate]
  | cons x xs ih => simp [hybridGenerate, ih]

theorem hybridGenerate_ring_bounded (st : HybridGenState) (xs : List ℚ)
    (h0 : st.ring.length ≤ WIN_SIZE) :
    (hybridGenerate st xs).1.ring.length ≤ WIN_SIZE := by
  induction xs generalizing st with
  | nil => simpa [hybridGenerate] using h0
  | cons x xs ih =>
      simp only [hybridGenerate]
      exact ih (hybridStep st x).1 (hybridStep_ring_bounded st x)

namespace Demo

def initState : HybridGenState := { h := 0, ring := [] }

#eval
  let (stF, ys) := hybridGenerate initState [1, 4, -2, 3, 0, 5]
  (ys, stF.h, stF.ring.length, stF.ring)

#eval (hybridGenerate initState [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).1.ring.length

end Demo

end PeakGenAI
