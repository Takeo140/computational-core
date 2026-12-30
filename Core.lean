/-
  離散型量子計算核 基底核 (Base Core of the Discrete Quantum Computation Kernel)
  UHA-DComplex-64
  License: Apache 2.0
  Author: Takeo Yamamoto

  スカラー環は U64 = ZMod (2^64)（uint64_t の mod 2^64 演算と一致）。
  注意：この環は体ではなく零因子を持つ。norm は「保存量」であり、
  大きさ（閾値比較）や正規化の根拠としては使わないこと。
-/
import Mathlib

open BigOperators

/-- 基本スカラー：U64 有限環 -/
abbrev U64 := ZMod (2^64)

/-- UltraCore HyperAlgebra の n 次元キャリア -/
@[ext]
structure UHA (n : Nat) where
  coords : Fin n → U64

namespace UHA

variable {n : Nat}

instance : Zero (UHA n) := ⟨⟨fun _ => 0⟩⟩
instance : Add (UHA n) := ⟨fun x y => ⟨fun i => x.coords i + y.coords i⟩⟩
instance : Neg (UHA n) := ⟨fun x => ⟨fun i => - x.coords i⟩⟩
instance : SMul U64 (UHA n) := ⟨fun a x => ⟨fun i => a * x.coords i⟩⟩

@[simp] theorem zero_coords (i : Fin n) : (0 : UHA n).coords i = 0 := rfl
@[simp] theorem add_coords (x y : UHA n) (i : Fin n) :
    (x + y).coords i = x.coords i + y.coords i := rfl
@[simp] theorem neg_coords (x : UHA n) (i : Fin n) :
    (-x).coords i = - x.coords i := rfl
@[simp] theorem smul_coords (a : U64) (x : UHA n) (i : Fin n) :
    (a • x).coords i = a * x.coords i := rfl

instance : AddCommGroup (UHA n) where
  add_assoc := fun x y z => by ext i; simp [add_assoc]
  zero_add := fun x => by ext i; simp
  add_zero := fun x => by ext i; simp
  add_comm := fun x y => by ext i; simp [add_comm]
  neg_add_cancel := fun x => by ext i; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module U64 (UHA n) where
  one_smul := fun x => by ext i; simp
  mul_smul := fun a b x => by ext i; simp [mul_assoc]
  smul_zero := fun a => by ext i; simp
  smul_add := fun a x y => by ext i; simp [mul_add]
  add_smul := fun a b x => by ext i; simp [add_mul]
  zero_smul := fun x => by ext i; simp

/-- 多元代数の乗法（構造定数 c を外部から与える） -/
def mulWith (c : Fin n → Fin n → UHA n) (x y : UHA n) : UHA n :=
  ⟨fun i => ∑ j, ∑ k, x.coords j * y.coords k * (c j k).coords i⟩

/-- 内積（対称双線形形式） -/
def inner (x y : UHA n) : U64 :=
  ∑ i, x.coords i * y.coords i

/-- ノルム（量子状態の離散版）= 自己内積 -/
def norm (x : UHA n) : U64 :=
  ∑ i, x.coords i * x.coords i

theorem norm_eq_inner (x : UHA n) : norm x = inner x x := rfl

theorem inner_comm (x y : UHA n) : inner x y = inner y x :=
  Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem inner_add_left (x y z : UHA n) :
    inner (x + y) z = inner x z + inner y z := by
  unfold inner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

theorem inner_smul_left (a : U64) (x y : UHA n) :
    inner (a • x) y = a * inner x y := by
  unfold inner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_coords]
  ring

theorem norm_smul (a : U64) (x : UHA n) :
    norm (a • x) = (a * a) * norm x := by
  unfold norm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_coords]
  ring

/-- ユニタリ作用素（量子ゲートの離散版）：ノルム保存 -/
structure UOp (n : Nat) where
  f : UHA n → UHA n
  unitary_like : ∀ v, norm (f v) = norm v

/-- 恒等作用素 -/
def UOp.id : UOp n := ⟨fun v => v, fun _ => rfl⟩

/-- 合成：ノルム保存作用素は合成で閉じる -/
def UOp.comp (g h : UOp n) : UOp n :=
  ⟨fun v => g.f (h.f v), fun v => by rw [g.unitary_like, h.unitary_like]⟩

end UHA


/-! ## Refinements of the core algebra

The declarations above are unchanged.  This section adds the working
lemmas that downstream files need in order to compute with `UHA`:
bilinearity of `inner` and of the structure-constant product `mulWith`,
polarisation identities for `norm`, the standard basis and the
expansion of a vector in it, and the monoid laws and elementary
examples for norm-preserving operators `UOp`.  No `sorry` and no new
axioms are introduced. -/

namespace UHA

variable {n : Nat}

@[simp] theorem sub_coords (x y : UHA n) (i : Fin n) :
    (x - y).coords i = x.coords i - y.coords i := by
  simp [sub_eq_add_neg]

/-- Coordinates commute with finite sums; the key to computing with
sums of vectors coordinatewise. -/
theorem sum_coords {ι : Type*} (s : Finset ι) (f : ι → UHA n) (i : Fin n) :
    (∑ j ∈ s, f j).coords i = ∑ j ∈ s, (f j).coords i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Bilinearity of `inner` -/

@[simp] theorem inner_zero_left (y : UHA n) : inner 0 y = 0 := by
  simp [inner]

@[simp] theorem inner_zero_right (x : UHA n) : inner x 0 = 0 := by
  simp [inner]

theorem inner_add_right (x y z : UHA n) :
    inner z (x + y) = inner z x + inner z y := by
  rw [inner_comm z, inner_add_left, inner_comm x z, inner_comm y z]

theorem inner_smul_right (a : U64) (x y : UHA n) :
    inner x (a • y) = a * inner x y := by
  rw [inner_comm x, inner_smul_left, inner_comm y x]

theorem neg_eq_neg_one_smul (x : UHA n) : -x = (-1 : U64) • x := by
  ext i
  simp

@[simp] theorem inner_neg_left (x y : UHA n) : inner (-x) y = -inner x y := by
  rw [neg_eq_neg_one_smul, inner_smul_left]
  simp

@[simp] theorem inner_neg_right (x y : UHA n) : inner x (-y) = -inner x y := by
  rw [inner_comm x, inner_neg_left, inner_comm y x]

theorem inner_sub_left (x y z : UHA n) :
    inner (x - y) z = inner x z - inner y z := by
  rw [sub_eq_add_neg, inner_add_left, inner_neg_left, sub_eq_add_neg]

theorem inner_sub_right (x y z : UHA n) :
    inner z (x - y) = inner z x - inner z y := by
  rw [sub_eq_add_neg, inner_add_right, inner_neg_right, sub_eq_add_neg]

/-! ### Polarisation identities for `norm` -/

@[simp] theorem norm_zero : norm (0 : UHA n) = 0 := by
  simp [norm]

@[simp] theorem norm_neg (x : UHA n) : norm (-x) = norm x := by
  simp [norm_eq_inner]

/-- Polarisation: the norm of a sum, in terms of the inner product.
Over `ZMod (2^64)` the factor `2` is not cancellable, so this identity
(rather than a formula recovering `inner` from `norm`) is the usable
form. -/
theorem norm_add (x y : UHA n) :
    norm (x + y) = norm x + 2 * inner x y + norm y := by
  rw [norm_eq_inner, norm_eq_inner, norm_eq_inner, inner_add_left,
    inner_add_right, inner_add_right, inner_comm y x]
  ring

theorem norm_sub (x y : UHA n) :
    norm (x - y) = norm x - 2 * inner x y + norm y := by
  rw [sub_eq_add_neg, norm_add, norm_neg, inner_neg_right]
  ring

/-! ### The standard basis -/

/-- The `i`-th standard basis vector. -/
def basis (i : Fin n) : UHA n :=
  ⟨fun j => if j = i then 1 else 0⟩

@[simp] theorem basis_coords (i j : Fin n) :
    (basis i).coords j = if j = i then 1 else 0 := rfl

/-- Pairing with a basis vector extracts the corresponding coordinate. -/
@[simp] theorem inner_basis (x : UHA n) (i : Fin n) :
    inner x (basis i) = x.coords i := by
  simp [inner, basis]

@[simp] theorem basis_inner (x : UHA n) (i : Fin n) :
    inner (basis i) x = x.coords i := by
  rw [inner_comm, inner_basis]

@[simp] theorem norm_basis (i : Fin n) : norm (basis i) = 1 := by
  simp [norm_eq_inner]

theorem basis_ne_zero (i : Fin n) : basis i ≠ 0 := by
  intro h
  have hi := congrFun (congrArg coords h) i
  simp only [basis_coords, if_pos rfl, zero_coords] at hi
  exact one_ne_zero hi

/-- Every vector is the sum of its coordinates times the basis vectors. -/
theorem eq_sum_basis (x : UHA n) :
    x = ∑ i, x.coords i • basis i := by
  ext j
  rw [sum_coords]
  simp [basis]

/-! ### Bilinearity of the structure-constant product -/

theorem mulWith_coords (c : Fin n → Fin n → UHA n) (x y : UHA n) (i : Fin n) :
    (mulWith c x y).coords i =
      ∑ j, ∑ k, x.coords j * y.coords k * (c j k).coords i := rfl

@[simp] theorem mulWith_zero_left (c : Fin n → Fin n → UHA n) (y : UHA n) :
    mulWith c 0 y = 0 := by
  ext i
  simp [mulWith_coords]

@[simp] theorem mulWith_zero_right (c : Fin n → Fin n → UHA n) (x : UHA n) :
    mulWith c x 0 = 0 := by
  ext i
  simp [mulWith_coords]

theorem mulWith_add_left (c : Fin n → Fin n → UHA n) (x y z : UHA n) :
    mulWith c (x + y) z = mulWith c x z + mulWith c y z := by
  ext i
  simp only [mulWith_coords, add_coords]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mulWith_add_right (c : Fin n → Fin n → UHA n) (x y z : UHA n) :
    mulWith c x (y + z) = mulWith c x y + mulWith c x z := by
  ext i
  simp only [mulWith_coords, add_coords]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mulWith_smul_left (c : Fin n → Fin n → UHA n) (a : U64) (x y : UHA n) :
    mulWith c (a • x) y = a • mulWith c x y := by
  ext i
  simp only [mulWith_coords, smul_coords]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mulWith_smul_right (c : Fin n → Fin n → UHA n) (a : U64) (x y : UHA n) :
    mulWith c x (a • y) = a • mulWith c x y := by
  ext i
  simp only [mulWith_coords, smul_coords]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem mulWith_neg_left (c : Fin n → Fin n → UHA n) (x y : UHA n) :
    mulWith c (-x) y = -mulWith c x y := by
  rw [neg_eq_neg_one_smul, mulWith_smul_left, ← neg_eq_neg_one_smul]

theorem mulWith_neg_right (c : Fin n → Fin n → UHA n) (x y : UHA n) :
    mulWith c x (-y) = -mulWith c x y := by
  rw [neg_eq_neg_one_smul, mulWith_smul_right, ← neg_eq_neg_one_smul]

theorem mulWith_sub_left (c : Fin n → Fin n → UHA n) (x y z : UHA n) :
    mulWith c (x - y) z = mulWith c x z - mulWith c y z := by
  rw [sub_eq_add_neg, mulWith_add_left, mulWith_neg_left, sub_eq_add_neg]

theorem mulWith_sub_right (c : Fin n → Fin n → UHA n) (x y z : UHA n) :
    mulWith c x (y - z) = mulWith c x y - mulWith c x z := by
  rw [sub_eq_add_neg, mulWith_add_right, mulWith_neg_right, sub_eq_add_neg]

/-- Zero structure constants give the zero product. -/
@[simp] theorem mulWith_zero_const (x y : UHA n) :
    mulWith (fun _ _ => 0) x y = 0 := by
  ext i
  simp [mulWith_coords]

/-! ### Norm-preserving operators -/

/-- Two operators are equal as soon as their underlying maps are;
the norm-preservation field is a proof. -/
theorem UOp.ext {g h : UOp n} (hf : g.f = h.f) : g = h := by
  cases g
  cases h
  simp only [] at hf
  subst hf
  rfl

@[simp] theorem UOp.id_apply (v : UHA n) : UOp.id.f v = v := rfl

@[simp] theorem UOp.comp_apply (g h : UOp n) (v : UHA n) :
    (UOp.comp g h).f v = g.f (h.f v) := rfl

@[simp] theorem UOp.comp_id (g : UOp n) : UOp.comp g UOp.id = g :=
  UOp.ext rfl

@[simp] theorem UOp.id_comp (g : UOp n) : UOp.comp UOp.id g = g :=
  UOp.ext rfl

theorem UOp.comp_assoc (g h k : UOp n) :
    UOp.comp (UOp.comp g h) k = UOp.comp g (UOp.comp h k) :=
  UOp.ext rfl

/-- Negation is norm-preserving. -/
def negOp : UOp n :=
  ⟨fun v => -v, fun v => norm_neg v⟩

@[simp] theorem negOp_apply (v : UHA n) : negOp.f v = -v := rfl

theorem negOp_comp_negOp : UOp.comp negOp negOp = UOp.id := by
  apply UOp.ext
  funext v
  simp

/-- Scaling by a unit-norm scalar (`a * a = 1`, e.g. `a = ±1`) is
norm-preserving. -/
def smulOp (a : U64) (ha : a * a = 1) : UOp n :=
  ⟨fun v => a • v, fun v => by rw [norm_smul, ha, one_mul]⟩

@[simp] theorem smulOp_apply (a : U64) (ha : a * a = 1) (v : UHA n) :
    (smulOp a ha).f v = a • v := rfl

theorem smulOp_comp_smulOp_apply (a b : U64) (ha : a * a = 1) (hb : b * b = 1)
    (v : UHA n) :
    (UOp.comp (smulOp a ha) (smulOp b hb)).f v = (a * b) • v := by
  simp [mul_smul]

theorem smulOp_one : smulOp (1 : U64) (by simp) = UOp.id := by
  apply UOp.ext
  funext v
  simp

end UHA
