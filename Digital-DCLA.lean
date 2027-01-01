/-!
  Discrete Complex Linear Algebra (DCLA) — デジタル版 Lean 4 実装
  U64 := ZMod (2^64) 上の離散複素数（ガウス整数 mod 2^64）・ベクトル・行列・ユニタリ作用素
  License: Apache 2.0 Takeo Yamamoto
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Ring

open BigOperators

/-! ## 0. 基底環 U64 -/

abbrev U64 := ZMod (2 ^ 64)

instance : NeZero (2 ^ 64 : ℕ) := ⟨by norm_num⟩

/-! ## 1. 離散複素数 DC（U64[i] / (i^2 + 1)） -/

@[ext]
structure DC where
  re : U64
  im : U64
  deriving DecidableEq

namespace DC

def zero : DC := ⟨0, 0⟩
def one  : DC := ⟨1, 0⟩
def I    : DC := ⟨0, 1⟩

def add  (z w : DC) : DC := ⟨z.re + w.re, z.im + w.im⟩
def neg  (z : DC)   : DC := ⟨-z.re, -z.im⟩
def sub  (z w : DC) : DC := ⟨z.re - w.re, z.im - w.im⟩
def mul  (z w : DC) : DC :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- 複素共役 -/
def conj (z : DC) : DC := ⟨z.re, -z.im⟩

/-- ノルム二乗 |z|^2 = re^2 + im^2 (mod 2^64) -/
def normSq (z : DC) : U64 := z.re * z.re + z.im * z.im

instance : Zero DC := ⟨zero⟩
instance : One  DC := ⟨one⟩
instance : Add  DC := ⟨add⟩
instance : Neg  DC := ⟨neg⟩
instance : Sub  DC := ⟨sub⟩
instance : Mul  DC := ⟨mul⟩

@[simp] theorem zero_re : (0 : DC).re = 0 := rfl
@[simp] theorem zero_im : (0 : DC).im = 0 := rfl
@[simp] theorem one_re  : (1 : DC).re = 1 := rfl
@[simp] theorem one_im  : (1 : DC).im = 0 := rfl
@[simp] theorem I_re    : I.re = 0 := rfl
@[simp] theorem I_im    : I.im = 1 := rfl

@[simp] theorem add_re (z w : DC) : (z + w).re = z.re + w.re := rfl
@[simp] theorem add_im (z w : DC) : (z + w).im = z.im + w.im := rfl
@[simp] theorem neg_re (z : DC)   : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : DC)   : (-z).im = -z.im := rfl
@[simp] theorem sub_re (z w : DC) : (z - w).re = z.re - w.re := rfl
@[simp] theorem sub_im (z w : DC) : (z - w).im = z.im - w.im := rfl
@[simp] theorem mul_re (z w : DC) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem mul_im (z w : DC) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem conj_re (z : DC)  : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : DC)  : (conj z).im = -z.im := rfl

instance : CommRing DC where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a      := by ext <;> simp
  add_zero a      := by ext <;> simp
  nsmul           := nsmulRec
  zsmul           := zsmulRec
  add_left_neg a  := by ext <;> simp
  add_comm a b    := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a       := by ext <;> simp
  mul_one a       := by ext <;> simp
  zero_mul a      := by ext <;> simp
  mul_zero a      := by ext <;> simp
  left_distrib a b c  := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b    := by ext <;> simp <;> ring

@[simp] theorem I_sq : I * I = -1 := by
  ext <;> simp

@[simp] theorem conj_conj (z : DC) : conj (conj z) = z := by
  ext <;> simp

theorem conj_add (z w : DC) : conj (z + w) = conj z + conj w := by
  ext <;> simp <;> ring

theorem conj_mul (z w : DC) : conj (z * w) = conj z * conj w := by
  ext <;> simp <;> ring

theorem mul_conj (z : DC) : z * conj z = ⟨normSq z, 0⟩ := by
  ext <;> simp [normSq] <;> ring

theorem normSq_mul (z w : DC) : normSq (z * w) = normSq z * normSq w := by
  simp [normSq]; ring

def toPair (z : DC) : ℕ × ℕ := (z.re.val, z.im.val)

end DC

/-! ## 2. 離散複素ベクトル空間 DCVec n -/

@[ext]
structure DCVec (n : ℕ) where
  coords : Fin n → DC

namespace DCVec

variable {n : ℕ}

instance : Zero (DCVec n) := ⟨⟨fun _ => 0⟩⟩
instance : Add  (DCVec n) := ⟨fun x y => ⟨fun i => x.coords i + y.coords i⟩⟩
instance : Neg  (DCVec n) := ⟨fun x => ⟨fun i => -x.coords i⟩⟩
instance : Sub  (DCVec n) := ⟨fun x y => ⟨fun i => x.coords i - y.coords i⟩⟩
instance : SMul DC (DCVec n) := ⟨fun a x => ⟨fun i => a * x.coords i⟩⟩

@[simp] theorem zero_coords (i : Fin n) : (0 : DCVec n).coords i = 0 := rfl
@[simp] theorem add_coords (x y : DCVec n) (i : Fin n) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : DCVec n) (i : Fin n) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : DCVec n) (i : Fin n) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (a : DC) (x : DCVec n) (i : Fin n) :
    (a • x).coords i = a * x.coords i := rfl

instance : AddCommGroup (DCVec n) where
  add_assoc a b c := by ext i <;> simp [add_assoc]
  zero_add a      := by ext i <;> simp
  add_zero a      := by ext i <;> simp
  nsmul           := nsmulRec
  zsmul           := zsmulRec
  add_left_neg a  := by ext i <;> simp
  add_comm a b    := by ext i <;> simp [add_comm]
  sub_eq_add_neg a b := by ext i <;> simp [sub_eq_add_neg]

instance : Module DC (DCVec n) where
  one_smul a      := by ext i <;> simp
  mul_smul r s a  := by ext i <;> simp [mul_assoc]
  smul_zero r     := by ext i <;> simp
  smul_add r a b  := by ext i <;> simp [mul_add]
  add_smul r s a  := by ext i <;> simp [add_mul]
  zero_smul a     := by ext i <;> simp

/-- エルミート内積 ⟨x, y⟩ = Σ conj(x_i) * y_i -/
def inner (x y : DCVec n) : DC :=
  ∑ i : Fin n, DC.conj (x.coords i) * y.coords i

/-- ノルム二乗 ||x||^2 = Σ |x_i|^2 (mod 2^64) -/
def normSq (x : DCVec n) : U64 :=
  ∑ i : Fin n, DC.normSq (x.coords i)

theorem inner_conj_symm (x y : DCVec n) :
    DC.conj (inner x y) = inner y x := by
  unfold inner
  simp only [DC.conj_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [DC.conj_mul, DC.conj_conj, mul_comm]

theorem normSq_smul (a : DC) (x : DCVec n) :
    normSq (a • x) = DC.normSq a * normSq x := by
  simp only [normSq, smul_coords, DC.normSq_mul, Finset.mul_sum]

def toList (x : DCVec n) : List (ℕ × ℕ) :=
  (List.finRange n).map (fun i => DC.toPair (x.coords i))

end DCVec

/-! ## 3. 離散複素行列 DCMat m n -/

@[ext]
structure DCMat (m n : ℕ) where
  entries : Fin m → Fin n → DC

namespace DCMat

variable {m n k : ℕ}

def zero : DCMat m n := ⟨fun _ _ => 0⟩
def one  : DCMat n n := ⟨fun i j => if i = j then 1 else 0⟩

def add  (A B : DCMat m n) : DCMat m n := ⟨fun i j => A.entries i j + B.entries i j⟩
def smul (a : DC) (A : DCMat m n) : DCMat m n := ⟨fun i j => a * A.entries i j⟩

/-- 行列積 -/
def mul (A : DCMat m n) (B : DCMat n k) : DCMat m k :=
  ⟨fun i j => ∑ r : Fin n, A.entries i r * B.entries r j⟩

/-- 転置 -/
def transpose (A : DCMat m n) : DCMat n m :=
  ⟨fun i j => A.entries j i⟩

/-- 随伴（エルミート共役転置） A† -/
def dagger (A : DCMat m n) : DCMat n m :=
  ⟨fun i j => DC.conj (A.entries j i)⟩

/-- 行列のベクトルへの作用 A x -/
def mulVec (A : DCMat m n) (x : DCVec n) : DCVec m :=
  ⟨fun i => ∑ j : Fin n, A.entries i j * x.coords j⟩

/-- 離散ユニタリ行列：A† A = I かつ A A† = I -/
def IsUnitary (A : DCMat n n) : Prop :=
  mul (dagger A) A = one ∧ mul A (dagger A) = one

/-- 離散エルミート行列：A† = A -/
def IsHermitian (A : DCMat n n) : Prop :=
  dagger A = A

theorem dagger_dagger (A : DCMat m n) : dagger (dagger A) = A := by
  ext i j <;> simp [dagger]

theorem mulVec_add (A : DCMat m n) (x y : DCVec n) :
    mulVec A (x + y) = mulVec A x + mulVec A y := by
  ext i <;> simp [mulVec, mul_add, Finset.sum_add_distrib]

theorem mulVec_smul (A : DCMat m n) (a : DC) (x : DCVec n) :
    mulVec A (a • x) = a • mulVec A x := by
  ext i
  simp only [mulVec, DCVec.smul_coords, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem one_mulVec (x : DCVec n) : mulVec one x = x := by
  ext i
  simp [mulVec, one]

def toList (A : DCMat m n) : List (List (ℕ × ℕ)) :=
  (List.finRange m).map fun i =>
    (List.finRange n).map fun j => DC.toPair (A.entries i j)

end DCMat

/-! ## 4. 離散パウリ行列と実行テスト（#eval） -/

namespace DCLADemo

/-- パウリ X ゲート -/
def pauliX : DCMat 2 2 :=
  ⟨fun i j => if i ≠ j then 1 else 0⟩

/-- パウリ Y ゲート -/
def pauliY : DCMat 2 2 :=
  ⟨fun i j =>
    match i.val, j.val with
    | 0, 1 => -DC.I
    | 1, 0 =>  DC.I
    | _, _ =>  0⟩

/-- パウリ Z ゲート -/
def pauliZ : DCMat 2 2 :=
  ⟨fun i j =>
    match i.val, j.val with
    | 0, 0 =>  1
    | 1, 1 => -1
    | _, _ =>  0⟩

def psi : DCVec 2 :=
  ⟨fun i => match i.val with | 0 => ⟨1, 1⟩ | _ => ⟨0, 1⟩⟩

#eval DCVec.toList psi
#eval DCVec.toList (DCMat.mulVec pauliX psi)
#eval DCVec.toList (DCMat.mulVec pauliY psi)
#eval DCMat.toList (DCMat.mul (DCMat.dagger pauliY) pauliY)   -- 単位行列 I
#eval DCMat.toList (DCMat.mul pauliX pauliZ)                  -- -i * Y
#eval (DCVec.normSq psi).val                                  -- (1^2+1^2) + (0^2+1^2) = 3

end DCLADemo
