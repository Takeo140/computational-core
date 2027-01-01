/-!
  NonTransformerAI.lean
  License: Apache 2.0
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace NonTransformerAI

structure SSMParams where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving Repr, DecidableEq

structure SSMState where
  h : ℚ
  deriving Repr, DecidableEq

def selectParams (x : ℚ) : SSMParams :=
  let a := if x ≥ 0 then (8 / 10 : ℚ) else (5 / 10 : ℚ)
  let b := (2 / 10 : ℚ)
  let c := (1 : ℚ)
  let d := (1 / 10 : ℚ)
  { a := a, b := b, c := c, d := d }

def ssmStep (st : SSMState) (x : ℚ) : SSMState × ℚ :=
  let p := selectParams x
  let h' := p.a * st.h + p.b * x
  let y  := p.c * h' + p.d * x
  (⟨h'⟩, y)

def ssmGenerate (st : SSMState) : List ℚ → SSMState × List ℚ
  | []      => (st, [])
  | x :: xs =>
      let (st', y) := ssmStep st x
      let (stF, ys) := ssmGenerate st' xs
      (stF, y :: ys)

theorem selectParams_stable (x : ℚ) :
    0 ≤ (selectParams x).a ∧ (selectParams x).a ≤ 1 := by
  unfold selectParams
  split_ifs <;> norm_num

theorem ssmStep_zero_contracts (st : SSMState) :
    |(ssmStep st 0).1.h| ≤ |st.h| := by
  unfold ssmStep selectParams
  simp only [mul_zero, add_zero, ge_iff_le, le_refl, ↓reduceIte]
  rw [abs_mul]
  have h8 : |(8 / 10 : ℚ)| = 8 / 10 := by norm_num
  rw [h8]
  have hnonneg : 0 ≤ |st.h| := abs_nonneg st.h
  linarith

theorem ssmGenerate_length (st : SSMState) (xs : List ℚ) :
    (ssmGenerate st xs).2.length = xs.length := by
  induction xs generalizing st with
  | nil => simp [ssmGenerate]
  | cons x xs ih =>
      simp [ssmGenerate, ih]

structure PhaseState where
  q : ℚ
  p : ℚ
  deriving Repr, DecidableEq

structure PhysicsParams where
  m  : ℚ
  k  : ℚ
  dt : ℚ
  deriving Repr, DecidableEq

def hamiltonian (pp : PhysicsParams) (s : PhaseState) : ℚ :=
  s.p * s.p / (2 * pp.m) + pp.k * s.q * s.q / 2

def symplecticStep (pp : PhysicsParams) (s : PhaseState) (u : ℚ) : PhaseState :=
  let p' := s.p + pp.dt * (-pp.k * s.q + u)
  let q' := s.q + pp.dt * (p' / pp.m)
  { q := q', p := p' }

def symplecticJacobianDet (pp : PhysicsParams) : ℚ :=
  let dq_dq := 1 - pp.dt * pp.dt * pp.k / pp.m
  let dq_dp := pp.dt / pp.m
  let dp_dq := -pp.dt * pp.k
  let dp_dp := (1 : ℚ)
  dq_dq * dp_dp - dq_dp * dp_dq

theorem symplectic_preserves_phase_volume (pp : PhysicsParams) :
    symplecticJacobianDet pp = 1 := by
  unfold symplecticJacobianDet
  ring

theorem hamiltonian_nonneg (pp : PhysicsParams) (s : PhaseState)
    (hm : 0 < pp.m) (hk : 0 ≤ pp.k) :
    0 ≤ hamiltonian pp s := by
  unfold hamiltonian
  have h1 : 0 ≤ s.p * s.p / (2 * pp.m) :=
    div_nonneg (mul_self_nonneg s.p) (by linarith)
  have h2 : 0 ≤ pp.k * s.q * s.q / 2 := by
    have hq : 0 ≤ pp.k * (s.q * s.q) := mul_nonneg hk (mul_self_nonneg s.q)
    have : pp.k * s.q * s.q = pp.k * (s.q * s.q) := by ring
    rw [this]
    linarith
  linarith

structure HybridState where
  gen  : SSMState
  phys : PhaseState
  deriving Repr, DecidableEq

def hybridStep (pp : PhysicsParams) (st : HybridState) : HybridState × ℚ :=
  let (gen', u) := ssmStep st.gen st.phys.q
  let phys' := symplecticStep pp st.phys u
  ({ gen := gen', phys := phys' }, u)

def runHybrid (pp : PhysicsParams) : Nat → HybridState → HybridState × List ℚ
  | 0,     st => (st, [])
  | n + 1, st =>
      let (st', u) := hybridStep pp st
      let (stF, us) := runHybrid pp n st'
      (stF, u :: us)

namespace Demo

def pp : PhysicsParams := { m := 1, k := 1, dt := 1 / 10 }
def initHybrid : HybridState := { gen := ⟨0⟩, phys := { q := 1, p := 0 } }

#eval ssmGenerate ⟨0⟩ [1, 2, -1, 0, 3]

#eval
  let s1 := symplecticStep pp initHybrid.phys 0
  (s1, hamiltonian pp initHybrid.phys, hamiltonian pp s1)

#eval runHybrid pp 5 initHybrid

end Demo

end NonTransformerAI
