/-!
  PeakPhysicsAI.lean
  License: Apache 2.0
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace PeakPhysicsAI

structure PhaseState where
  q : ℚ
  p : ℚ
  deriving Repr, DecidableEq

structure SystemParams where
  m     : ℚ
  k     : ℚ
  alpha : ℚ
  deriving Repr, DecidableEq

def potential (sys : SystemParams) (q : ℚ) : ℚ :=
  sys.k * q * q / 2 + sys.alpha * q * q * q * q / 4

def kinetic (sys : SystemParams) (p : ℚ) : ℚ :=
  p * p / (2 * sys.m)

def hamiltonian (sys : SystemParams) (s : PhaseState) : ℚ :=
  kinetic sys s.p + potential sys s.q

def force (sys : SystemParams) (q : ℚ) : ℚ :=
  -sys.k * q - sys.alpha * q * q * q

def timeReverse (s : PhaseState) : PhaseState :=
  { q := s.q, p := -s.p }

@[simp] theorem timeReverse_involutive (s : PhaseState) :
    timeReverse (timeReverse s) = s := by
  cases s; simp [timeReverse]

theorem hamiltonian_time_symmetric (sys : SystemParams) (s : PhaseState) :
    hamiltonian sys (timeReverse s) = hamiltonian sys s := by
  unfold hamiltonian kinetic potential timeReverse
  ring

theorem hamiltonian_nonneg (sys : SystemParams) (s : PhaseState)
    (hm : 0 < sys.m) (hk : 0 ≤ sys.k) (ha : 0 ≤ sys.alpha) :
    0 ≤ hamiltonian sys s := by
  unfold hamiltonian kinetic potential
  have hT : 0 ≤ s.p * s.p / (2 * sys.m) :=
    div_nonneg (mul_self_nonneg s.p) (by linarith)
  have hV1 : 0 ≤ sys.k * s.q * s.q / 2 := by
    have : sys.k * s.q * s.q = sys.k * (s.q * s.q) := by ring
    rw [this]
    have := mul_nonneg hk (mul_self_nonneg s.q)
    linarith
  have hV2 : 0 ≤ sys.alpha * s.q * s.q * s.q * s.q / 4 := by
    have : sys.alpha * s.q * s.q * s.q * s.q = sys.alpha * ((s.q * s.q) * (s.q * s.q)) := by ring
    rw [this]
    have := mul_nonneg ha (mul_self_nonneg (s.q * s.q))
    linarith
  linarith

def explicitEulerStep (sys : SystemParams) (dt : ℚ) (s : PhaseState) : PhaseState :=
  { q := s.q + dt * (s.p / sys.m)
    p := s.p + dt * force sys s.q }

def verletStep (sys : SystemParams) (dt : ℚ) (s : PhaseState) : PhaseState :=
  let p_half := s.p + (dt / 2) * force sys s.q
  let q_next := s.q + dt * (p_half / sys.m)
  let p_next := p_half + (dt / 2) * force sys q_next
  { q := q_next, p := p_next }

theorem verletStep_time_reversible (sys : SystemParams) (dt : ℚ) (s : PhaseState) :
    timeReverse (verletStep sys dt (timeReverse (verletStep sys dt s))) = s := by
  cases s with
  | mk q p =>
      simp only [verletStep, timeReverse, PhaseState.mk.injEq]
      constructor <;> ring

def verletHarmonicJacobianDet (m k dt : ℚ) : ℚ :=
  let a := 1 - dt * dt * k / (2 * m)
  let b := dt / m
  let c := -dt * k + dt * dt * dt * k * k / (4 * m)
  let d := 1 - dt * dt * k / (2 * m)
  a * d - b * c

theorem verlet_preserves_phase_volume (m k dt : ℚ) :
    verletHarmonicJacobianDet m k dt = 1 := by
  unfold verletHarmonicJacobianDet
  ring

def yoshidaW1 : ℚ := 135120719 / 100000000
def yoshidaW0 : ℚ := 1 - 2 * yoshidaW1

theorem yoshida_weights_sum_one :
    yoshidaW1 + yoshidaW0 + yoshidaW1 = 1 := by
  unfold yoshidaW0
  ring

def yoshida4Step (sys : SystemParams) (dt : ℚ) (s : PhaseState) : PhaseState :=
  let s1 := verletStep sys (yoshidaW1 * dt) s
  let s2 := verletStep sys (yoshidaW0 * dt) s1
  verletStep sys (yoshidaW1 * dt) s2

theorem yoshida4Step_time_reversible (sys : SystemParams) (dt : ℚ) (s : PhaseState) :
    timeReverse (yoshida4Step sys dt (timeReverse (yoshida4Step sys dt s))) = s := by
  unfold yoshida4Step
  have h1 := verletStep_time_reversible sys (yoshidaW1 * dt)
  have h0 := verletStep_time_reversible sys (yoshidaW0 * dt)
  rw [h1, h0, h1]

def rollout (stepFn : PhaseState → PhaseState) : Nat → PhaseState → PhaseState
  | 0,     s => s
  | n + 1, s => rollout stepFn n (stepFn s)

def energyDrift (sys : SystemParams) (s0 sn : PhaseState) : ℚ :=
  |hamiltonian sys sn - hamiltonian sys s0|

namespace Demo

def sys : SystemParams := { m := 1, k := 1, alpha := 1 / 2 }
def s0  : PhaseState   := { q := 1, p := 0 }
def dt  : ℚ            := 1 / 10
def N   : Nat          := 10

def sEuler   := rollout (explicitEulerStep sys dt) N s0
def sVerlet  := rollout (verletStep sys dt) N s0
def sYoshida := rollout (yoshida4Step sys dt) N s0

#eval hamiltonian sys s0
#eval ("ExplicitEuler",  sEuler,   energyDrift sys s0 sEuler)
#eval ("VelocityVerlet", sVerlet,  energyDrift sys s0 sVerlet)
#eval ("Yoshida4th",     sYoshida, energyDrift sys s0 sYoshida)

end Demo

end PeakPhysicsAI
