/-!
  UltraCore HyperAlgebra (UHA) — デジタル版 Lean 4 実装
  License: Apache 2.0
  Author: Takeo Yamamoto
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Tactic.Ring

open BigOperators

/-- UltraCore の基本スカラー：U64 有限環 -/
abbrev U64 := ZMod (2 ^ 64)

instance : NeZero (2 ^ 64 : ℕ) := ⟨by norm_num⟩

/-- UltraCore HyperAlgebra の n 次元キャリア -/
@[ext]
structure UHA (n : Nat) where
  coords : Fin n → U64

namespace UHA

variable {n : Nat}

/-- ゼロ元 -/
def zero : UHA n := ⟨fun _ => 0⟩

instance : Zero (UHA n) := ⟨zero⟩

/-- 加算（branchless） -/
def add (x y : UHA n) : UHA n :=
  ⟨fun i => x.coords i + y.coords i⟩

instance : Add (UHA n) := ⟨add⟩

/-- 符号反転 -/
def neg (x : UHA n) : UHA n :=
  ⟨fun i => -x.coords i⟩

instance : Neg (UHA n) := ⟨neg⟩

/-- 減算 -/
def sub (x y : UHA n) : UHA n :=
  ⟨fun i => x.coords i - y.coords i⟩

instance : Sub (UHA n) := ⟨sub⟩

/-- スカラー倍 -/
def smul (a : U64) (x : UHA n) : UHA n :=
  ⟨fun i => a * x.coords i⟩

instance : SMul U64 (UHA n) := ⟨smul⟩

@[simp] theorem zero_coords (i : Fin n) : (0 : UHA n).coords i = 0 := rfl
@[simp] theorem add_coords (x y : UHA n) (i : Fin n) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : UHA n) (i : Fin n) :
    (-x).coords i = -x.coords i := rfl
@[simp] theorem sub_coords (x y : UHA n) (i : Fin n) :
    (x - y).coords i = x.coords i - y.coords i := rfl
@[simp] theorem smul_coords (a : U64) (x : UHA n) (i : Fin n) :
    (a • x).coords i = a * x.coords i := rfl

instance : AddCommGroup (UHA n) where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_left_neg a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

instance : Module U64 (UHA n) where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

/-- 多元代数の乗法（構造定数を外部から与える） -/
def mulWith (c : Fin n → Fin n → UHA n) (x y : UHA n) : UHA n :=
  ⟨fun i => ∑ j, ∑ k, x.coords j * y.coords k * (c j k).coords i⟩

theorem mulWith_add_left (c : Fin n → Fin n → UHA n) (x x' y : UHA n) :
    mulWith c (x + x') y = mulWith c x y + mulWith c x' y := by
  ext i
  simp [mulWith, add_mul, Finset.sum_add_distrib]

theorem mulWith_add_right (c : Fin n → Fin n → UHA n) (x y y' : UHA n) :
    mulWith c x (y + y') = mulWith c x y + mulWith c x y' := by
  ext i
  simp [mulWith, mul_add, add_mul, Finset.sum_add_distrib]

theorem mulWith_smul_left (c : Fin n → Fin n → UHA n) (a : U64) (x y : UHA n) :
    mulWith c (a • x) y = a • mulWith c x y := by
  ext i
  simp only [mulWith, smul_coords, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mulWith_smul_right (c : Fin n → Fin n → UHA n) (a : U64) (x y : UHA n) :
    mulWith c x (a • y) = a • mulWith c x y := by
  ext i
  simp only [mulWith, smul_coords, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- ノルム（量子状態の離散版：mod 2^64 のノルム二乗） -/
def norm (x : UHA n) : U64 :=
  ∑ i, x.coords i * x.coords i

@[simp] theorem norm_zero : norm (0 : UHA n) = 0 := by
  simp [norm]

theorem norm_neg (x : UHA n) : norm (-x) = norm x := by
  simp [norm]

theorem norm_smul (a : U64) (x : UHA n) :
    norm (a • x) = a * a * norm x := by
  simp only [norm, smul_coords, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- ユニタリ作用素（量子ゲートの離散版） -/
structure UOp (n : Nat) where
  f : UHA n → UHA n
  unitary_like : ∀ v, norm (f v) = norm v

namespace UOp

/-- 恒等作用素 -/
def id : UOp n := ⟨fun v => v, fun _ => rfl⟩

/-- 作用素の合成 -/
def comp (g h : UOp n) : UOp n :=
  ⟨fun v => g.f (h.f v), fun v => by rw [g.unitary_like, h.unitary_like]⟩

/-- 符号反転ゲート -/
def negGate : UOp n := ⟨fun v => -v, norm_neg⟩

/-- 座標置換ゲート -/
def permGate (σ : Equiv.Perm (Fin n)) : UOp n :=
  ⟨fun v => ⟨fun i => v.coords (σ i)⟩, fun v => by
    unfold norm
    exact Equiv.sum_comp σ (fun i => v.coords i * v.coords i)⟩

end UOp

/-- 自然数リストとしての座標表示 -/
def toList (x : UHA n) : List Nat :=
  (List.finRange n).map (fun i => (x.coords i).val)

end UHA

/-! ## 実行テスト（#eval） -/

namespace UHADemo

def x : UHA 3 := ⟨fun i => ((i.val + 1 : Nat) : U64)⟩       -- [1, 2, 3]
def y : UHA 3 := ⟨fun i => ((i.val + 4 : Nat) : U64)⟩       -- [4, 5, 6]

/-- 成分ごとのアダマール積に相当する構造定数 -/
def hadamardC : Fin 3 → Fin 3 → UHA 3 :=
  fun j k => ⟨fun i => if j = i ∧ k = i then (1 : U64) else (0 : U64)⟩

#eval UHA.toList (x + y)                                     -- [5, 7, 9]
#eval UHA.toList ((2 : U64) • x)                             -- [2, 4, 6]
#eval UHA.toList (UHA.mulWith hadamardC x y)                 -- [4, 10, 18]
#eval (UHA.norm x).val                                       -- 1^2 + 2^2 + 3^2 = 14
#eval (UHA.norm ((UHA.UOp.negGate (n := 3)).f x)).val        -- 14

end UHADemo
