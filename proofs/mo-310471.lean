import OMAStatements.S_mo_310471

-- Problem: Question on $n$-regular modules
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_310471.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo310471

open CategoryTheory

/-- The 7-dimensional algebra: upper triangular 3x3 matrices plus a square-zero
element `ae` at the (3,3) corner. -/
structure Alg where
  a11 : ℚ
  a12 : ℚ
  a13 : ℚ
  a22 : ℚ
  a23 : ℚ
  a33 : ℚ
  ae : ℚ

theorem Alg.ext {x y : Alg} (h0 : x.a11 = y.a11) (h1 : x.a12 = y.a12) (h2 : x.a13 = y.a13) (h3 : x.a22 = y.a22) (h4 : x.a23 = y.a23) (h5 : x.a33 = y.a33) (h6 : x.ae = y.ae) : x = y := by
  cases x; cases y; simp_all

namespace Alg

instance : Zero Alg := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One Alg := ⟨⟨1, 0, 0, 1, 0, 1, 0⟩⟩
instance : Add Alg := ⟨fun x y => ⟨x.a11 + y.a11, x.a12 + y.a12, x.a13 + y.a13,
  x.a22 + y.a22, x.a23 + y.a23, x.a33 + y.a33, x.ae + y.ae⟩⟩
instance : Neg Alg := ⟨fun x => ⟨-x.a11, -x.a12, -x.a13, -x.a22, -x.a23, -x.a33, -x.ae⟩⟩
instance : Mul Alg := ⟨fun x y => ⟨x.a11 * y.a11, x.a11 * y.a12 + x.a12 * y.a22,
  x.a11 * y.a13 + x.a12 * y.a23 + x.a13 * y.a33, x.a22 * y.a22,
  x.a22 * y.a23 + x.a23 * y.a33, x.a33 * y.a33, x.a33 * y.ae + x.ae * y.a33⟩⟩

@[simp] theorem zero_def : (0 : Alg) = ⟨0, 0, 0, 0, 0, 0, 0⟩ := rfl
@[simp] theorem one_def : (1 : Alg) = ⟨1, 0, 0, 1, 0, 1, 0⟩ := rfl
@[simp] theorem add_def (x y : Alg) : x + y = ⟨x.a11 + y.a11, x.a12 + y.a12, x.a13 + y.a13,
  x.a22 + y.a22, x.a23 + y.a23, x.a33 + y.a33, x.ae + y.ae⟩ := rfl
@[simp] theorem neg_def (x : Alg) :
    -x = ⟨-x.a11, -x.a12, -x.a13, -x.a22, -x.a23, -x.a33, -x.ae⟩ := rfl
@[simp] theorem mul_def (x y : Alg) : x * y = ⟨x.a11 * y.a11, x.a11 * y.a12 + x.a12 * y.a22,
  x.a11 * y.a13 + x.a12 * y.a23 + x.a13 * y.a33, x.a22 * y.a22,
  x.a22 * y.a23 + x.a23 * y.a33, x.a33 * y.a33, x.a33 * y.ae + x.ae * y.a33⟩ := rfl

instance : Ring Alg where
  add_assoc := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_comm := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  neg_add_cancel := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  mul_assoc := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  one_mul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  mul_one := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  left_distrib := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  right_distrib := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_mul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  mul_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Scalars. -/
def scHom : ℚ →+* Alg where
  toFun c := ⟨c, 0, 0, c, 0, c, 0⟩
  map_one' := rfl
  map_mul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_zero' := rfl
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

@[simp] theorem scHom_apply (c : ℚ) : scHom c = ⟨c, 0, 0, c, 0, c, 0⟩ := rfl

instance : Algebra ℚ Alg := RingHom.toAlgebra' scHom (by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring)

theorem qsmul_def (c : ℚ) (x : Alg) : c • x = scHom c * x := rfl

def toProd : Alg →ₗ[ℚ] (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) where
  toFun x := (x.a11, x.a12, x.a13, x.a22, x.a23, x.a33, x.ae)
  map_add' := by intros; simp
  map_smul' := by intros; simp [qsmul_def]

instance : FiniteDimensional ℚ Alg :=
  Module.Finite.of_injective toProd (by
    intro x y h
    simp only [toProd, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> assumption)

end Alg

abbrev Rop := Algᵐᵒᵖ

/-! ### The modules -/

structure P1 where
  x1 : ℚ
  x2 : ℚ
  x3 : ℚ

theorem P1.ext {x y : P1} (h0 : x.x1 = y.x1) (h1 : x.x2 = y.x2) (h2 : x.x3 = y.x3) : x = y := by
  cases x; cases y; simp_all

namespace P1
instance : Zero P1 := ⟨⟨0, 0, 0⟩⟩
instance : Add P1 := ⟨fun x y => ⟨x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3⟩⟩
instance : Neg P1 := ⟨fun x => ⟨-x.x1, -x.x2, -x.x3⟩⟩
instance : SMul Rop P1 := ⟨fun a x => ⟨x.x1 * a.unop.a11, x.x1 * a.unop.a12 + x.x2 * a.unop.a22,
  x.x1 * a.unop.a13 + x.x2 * a.unop.a23 + x.x3 * a.unop.a33⟩⟩
@[simp] theorem zero_def : (0 : P1) = ⟨0, 0, 0⟩ := rfl
@[simp] theorem add_def (x y : P1) : x + y = ⟨x.x1 + y.x1, x.x2 + y.x2, x.x3 + y.x3⟩ := rfl
@[simp] theorem neg_def (x : P1) : -x = ⟨-x.x1, -x.x2, -x.x3⟩ := rfl
@[simp] theorem smul_def (a : Rop) (x : P1) : a • x = ⟨x.x1 * a.unop.a11,
  x.x1 * a.unop.a12 + x.x2 * a.unop.a22,
  x.x1 * a.unop.a13 + x.x2 * a.unop.a23 + x.x3 * a.unop.a33⟩ := rfl
instance : AddCommGroup P1 where
  add_assoc := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_comm := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  neg_add_cancel := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Module Rop P1 where
  one_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  mul_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  smul_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  smul_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  add_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
end P1

structure P2 where
  y2 : ℚ
  y3 : ℚ

theorem P2.ext {x y : P2} (h0 : x.y2 = y.y2) (h1 : x.y3 = y.y3) : x = y := by
  cases x; cases y; simp_all

namespace P2
instance : Zero P2 := ⟨⟨0, 0⟩⟩
instance : Add P2 := ⟨fun x y => ⟨x.y2 + y.y2, x.y3 + y.y3⟩⟩
instance : Neg P2 := ⟨fun x => ⟨-x.y2, -x.y3⟩⟩
instance : SMul Rop P2 := ⟨fun a x => ⟨x.y2 * a.unop.a22, x.y2 * a.unop.a23 + x.y3 * a.unop.a33⟩⟩
@[simp] theorem zero_def : (0 : P2) = ⟨0, 0⟩ := rfl
@[simp] theorem add_def (x y : P2) : x + y = ⟨x.y2 + y.y2, x.y3 + y.y3⟩ := rfl
@[simp] theorem neg_def (x : P2) : -x = ⟨-x.y2, -x.y3⟩ := rfl
@[simp] theorem smul_def (a : Rop) (x : P2) : a • x = ⟨x.y2 * a.unop.a22,
  x.y2 * a.unop.a23 + x.y3 * a.unop.a33⟩ := rfl
instance : AddCommGroup P2 where
  add_assoc := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_comm := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  neg_add_cancel := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Module Rop P2 where
  one_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  mul_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  smul_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  smul_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  add_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
end P2

structure P3 where
  z3 : ℚ
  ze : ℚ

theorem P3.ext {x y : P3} (h0 : x.z3 = y.z3) (h1 : x.ze = y.ze) : x = y := by
  cases x; cases y; simp_all

namespace P3
instance : Zero P3 := ⟨⟨0, 0⟩⟩
instance : Add P3 := ⟨fun x y => ⟨x.z3 + y.z3, x.ze + y.ze⟩⟩
instance : Neg P3 := ⟨fun x => ⟨-x.z3, -x.ze⟩⟩
instance : SMul Rop P3 := ⟨fun a x => ⟨x.z3 * a.unop.a33, x.z3 * a.unop.ae + x.ze * a.unop.a33⟩⟩
@[simp] theorem zero_def : (0 : P3) = ⟨0, 0⟩ := rfl
@[simp] theorem add_def (x y : P3) : x + y = ⟨x.z3 + y.z3, x.ze + y.ze⟩ := rfl
@[simp] theorem neg_def (x : P3) : -x = ⟨-x.z3, -x.ze⟩ := rfl
@[simp] theorem smul_def (a : Rop) (x : P3) : a • x = ⟨x.z3 * a.unop.a33,
  x.z3 * a.unop.ae + x.ze * a.unop.a33⟩ := rfl
instance : AddCommGroup P3 where
  add_assoc := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_comm := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  neg_add_cancel := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Module Rop P3 where
  one_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  mul_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  smul_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  smul_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  add_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
end P3

/-- The simple module at vertex 3. -/
structure N3 where
  v : ℚ

theorem N3.ext {x y : N3} (h0 : x.v = y.v) : x = y := by
  cases x; cases y; simp_all

namespace N3
instance : Zero N3 := ⟨⟨0⟩⟩
instance : Add N3 := ⟨fun x y => ⟨x.v + y.v⟩⟩
instance : Neg N3 := ⟨fun x => ⟨-x.v⟩⟩
instance : SMul Rop N3 := ⟨fun a x => ⟨x.v * a.unop.a33⟩⟩
@[simp] theorem zero_def : (0 : N3) = ⟨0⟩ := rfl
@[simp] theorem add_def (x y : N3) : x + y = ⟨x.v + y.v⟩ := rfl
@[simp] theorem neg_def (x : N3) : -x = ⟨-x.v⟩ := rfl
@[simp] theorem smul_def (a : Rop) (x : N3) : a • x = ⟨x.v * a.unop.a33⟩ := rfl
instance : AddCommGroup N3 where
  add_assoc := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_comm := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  neg_add_cancel := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Module Rop N3 where
  one_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  mul_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  smul_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  smul_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  add_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
end N3

/-- The simple module at vertex 1. -/
structure S1 where
  u : ℚ

theorem S1.ext {x y : S1} (h0 : x.u = y.u) : x = y := by
  cases x; cases y; simp_all

namespace S1
instance : Zero S1 := ⟨⟨0⟩⟩
instance : Add S1 := ⟨fun x y => ⟨x.u + y.u⟩⟩
instance : Neg S1 := ⟨fun x => ⟨-x.u⟩⟩
instance : SMul Rop S1 := ⟨fun a x => ⟨x.u * a.unop.a11⟩⟩
@[simp] theorem zero_def : (0 : S1) = ⟨0⟩ := rfl
@[simp] theorem add_def (x y : S1) : x + y = ⟨x.u + y.u⟩ := rfl
@[simp] theorem neg_def (x : S1) : -x = ⟨-x.u⟩ := rfl
@[simp] theorem smul_def (a : Rop) (x : S1) : a • x = ⟨x.u * a.unop.a11⟩ := rfl
instance : AddCommGroup S1 where
  add_assoc := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  add_comm := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  neg_add_cancel := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
instance : Module Rop S1 where
  one_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  mul_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  smul_zero := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  smul_add := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  add_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> ring
  zero_smul := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
end S1

/-! ### Linear maps -/

def emb1 : P1 →ₗ[Rop] Rop where
  toFun x := MulOpposite.op ⟨x.x1, x.x2, x.x3, 0, 0, 0, 0⟩
  map_add' := by intros; apply MulOpposite.unop_injective; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; apply MulOpposite.unop_injective; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def pr1 : Rop →ₗ[Rop] P1 where
  toFun a := ⟨a.unop.a11, a.unop.a12, a.unop.a13⟩
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def emb2 : P2 →ₗ[Rop] Rop where
  toFun x := MulOpposite.op ⟨0, 0, 0, x.y2, x.y3, 0, 0⟩
  map_add' := by intros; apply MulOpposite.unop_injective; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; apply MulOpposite.unop_injective; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def pr2 : Rop →ₗ[Rop] P2 where
  toFun a := ⟨a.unop.a22, a.unop.a23⟩
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def emb3 : P3 →ₗ[Rop] Rop where
  toFun x := MulOpposite.op ⟨0, 0, 0, 0, 0, x.z3, x.ze⟩
  map_add' := by intros; apply MulOpposite.unop_injective; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; apply MulOpposite.unop_injective; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def pr3 : Rop →ₗ[Rop] P3 where
  toFun a := ⟨a.unop.a33, a.unop.ae⟩
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def g1 : P2 →ₗ[Rop] P1 where
  toFun x := ⟨0, x.y2, x.y3⟩
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def g2 : N3 →ₗ[Rop] P2 where
  toFun x := ⟨0, x.v⟩
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def g3 : N3 →ₗ[Rop] P3 where
  toFun x := ⟨0, x.v⟩
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def pi3 : P3 →ₗ[Rop] N3 where
  toFun x := ⟨x.z3⟩
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

def pi1 : P1 →ₗ[Rop] S1 where
  toFun x := ⟨x.x1⟩
  map_add' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  map_smul' := by intros; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

@[simp] theorem emb1_apply (x : P1) : emb1 x = MulOpposite.op ⟨x.x1, x.x2, x.x3, 0, 0, 0, 0⟩ := rfl
@[simp] theorem pr1_apply (a : Rop) : pr1 a = ⟨a.unop.a11, a.unop.a12, a.unop.a13⟩ := rfl
@[simp] theorem emb2_apply (x : P2) : emb2 x = MulOpposite.op ⟨0, 0, 0, x.y2, x.y3, 0, 0⟩ := rfl
@[simp] theorem pr2_apply (a : Rop) : pr2 a = ⟨a.unop.a22, a.unop.a23⟩ := rfl
@[simp] theorem emb3_apply (x : P3) : emb3 x = MulOpposite.op ⟨0, 0, 0, 0, 0, x.z3, x.ze⟩ := rfl
@[simp] theorem pr3_apply (a : Rop) : pr3 a = ⟨a.unop.a33, a.unop.ae⟩ := rfl
@[simp] theorem g1_apply (x : P2) : g1 x = ⟨0, x.y2, x.y3⟩ := rfl
@[simp] theorem g2_apply (x : N3) : g2 x = ⟨0, x.v⟩ := rfl
@[simp] theorem g3_apply (x : N3) : g3 x = ⟨0, x.v⟩ := rfl
@[simp] theorem pi3_apply (x : P3) : pi3 x = ⟨x.z3⟩ := rfl
@[simp] theorem pi1_apply (x : P1) : pi1 x = ⟨x.x1⟩ := rfl

/-! ### Elementary facts -/

theorem gen1 (x : P1) : emb1 x • (⟨1, 0, 0⟩ : P1) = x := by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
theorem gen2 (x : P2) : emb2 x • (⟨1, 0⟩ : P2) = x := by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
theorem gen3 (x : P3) : emb3 x • (⟨1, 0⟩ : P3) = x := by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

/-- A homomorphism `P1 → A` sends the generator to a multiple of `e11`. -/
theorem hom1 (θ : P1 →ₗ[Rop] Rop) :
    ∃ t : ℚ, θ ⟨1, 0, 0⟩ = MulOpposite.op ⟨t, 0, 0, 0, 0, 0, 0⟩ := by
  obtain ⟨w, hw⟩ : ∃ w, θ ⟨1, 0, 0⟩ = MulOpposite.op w := ⟨_, (MulOpposite.op_unop _).symm⟩
  have h := θ.map_smul (MulOpposite.op ⟨1, 0, 0, 0, 0, 0, 0⟩) ⟨1, 0, 0⟩
  have e : (MulOpposite.op (⟨1, 0, 0, 0, 0, 0, 0⟩ : Alg) : Rop) • (⟨1, 0, 0⟩ : P1) = ⟨1, 0, 0⟩ := by
    (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  rw [e, hw] at h
  refine ⟨w.a11, ?_⟩
  rw [hw, h]
  apply MulOpposite.unop_injective
  (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

/-- A homomorphism `P2 → A` is left multiplication by `d e12 + c e22`. -/
theorem hom2 (φ : P2 →ₗ[Rop] Rop) :
    ∃ c d : ℚ, ∀ x : P2, φ x = MulOpposite.op ⟨0, d * x.y2, d * x.y3, c * x.y2, c * x.y3, 0, 0⟩ := by
  obtain ⟨w, hw⟩ : ∃ w, φ ⟨1, 0⟩ = MulOpposite.op w := ⟨_, (MulOpposite.op_unop _).symm⟩
  refine ⟨w.a22, w.a12, fun x => ?_⟩
  have h := φ.map_smul (emb2 x) ⟨1, 0⟩
  rw [gen2, hw] at h
  rw [h]
  apply MulOpposite.unop_injective
  (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

theorem range_g1 (x : P1) : x ∈ LinearMap.range g1 ↔ x.x1 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩; simp
  · intro h; exact ⟨⟨x.x2, x.x3⟩, by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp [h]⟩

theorem range_g2 (x : P2) : x ∈ LinearMap.range g2 ↔ x.y2 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩; simp
  · intro h; exact ⟨⟨x.y3⟩, by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp [h]⟩

theorem range_g3 (x : P3) : x ∈ LinearMap.range g3 ↔ x.z3 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩; simp
  · intro h; exact ⟨⟨x.ze⟩, by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp [h]⟩

theorem g1_inj : Function.Injective g1 := by
  intro x y h; simp at h; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> tauto
theorem g2_inj : Function.Injective g2 := by
  intro x y h; simp at h; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext); exact h
theorem g3_inj : Function.Injective g3 := by
  intro x y h; simp at h; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext); exact h

section kernels
variable {T : Type} [AddCommGroup T] [Module Rop T] [IsSimpleModule Rop T]

theorem surj_of_ne {M : Type} [AddCommGroup M] [Module Rop M] (f : M →ₗ[Rop] T) (m : M)
    (hm : f m ≠ 0) : Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  refine (eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun hb => hm ?_
  have : f m ∈ LinearMap.range f := LinearMap.mem_range_self f m
  rw [hb] at this
  simpa using this

theorem ker1 (f : P1 →ₗ[Rop] T) (hf : Function.Surjective f) :
    LinearMap.range g1 = LinearMap.ker f := by
  have hco := LinearMap.isCoatom_ker_of_surjective hf
  have hT : Nontrivial T := IsSimpleModule.nontrivial Rop T
  have hle : LinearMap.ker f ≤ LinearMap.range g1 := by
    intro x hx
    rw [range_g1]
    by_contra h0
    have e : (MulOpposite.op (⟨x.x1⁻¹, 0, 0, 0, 0, 0, 0⟩ : Alg) : Rop) • x = ⟨1, 0, 0⟩ := by
      (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp [h0]
    have h1 : f ⟨1, 0, 0⟩ = 0 := by
      rw [← e, f.map_smul, LinearMap.mem_ker.mp hx, smul_zero]
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    obtain ⟨y, rfl⟩ := hf t
    apply ht
    rw [← gen1 y, f.map_smul, h1, smul_zero]
  have hne : LinearMap.range g1 ≠ ⊤ := by
    intro h
    have : (⟨1, 0, 0⟩ : P1) ∈ LinearMap.range g1 := by rw [h]; trivial
    rw [range_g1] at this
    simp at this
  exact ((hco.le_iff.mp hle).resolve_left hne)

theorem ker2 (f : P2 →ₗ[Rop] T) (hf : Function.Surjective f) :
    LinearMap.range g2 = LinearMap.ker f := by
  have hco := LinearMap.isCoatom_ker_of_surjective hf
  have hT : Nontrivial T := IsSimpleModule.nontrivial Rop T
  have hle : LinearMap.ker f ≤ LinearMap.range g2 := by
    intro x hx
    rw [range_g2]
    by_contra h0
    have e : (MulOpposite.op (⟨0, 0, 0, x.y2⁻¹, 0, 0, 0⟩ : Alg) : Rop) • x = ⟨1, 0⟩ := by
      (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp [h0]
    have h1 : f ⟨1, 0⟩ = 0 := by
      rw [← e, f.map_smul, LinearMap.mem_ker.mp hx, smul_zero]
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    obtain ⟨y, rfl⟩ := hf t
    apply ht
    rw [← gen2 y, f.map_smul, h1, smul_zero]
  have hne : LinearMap.range g2 ≠ ⊤ := by
    intro h
    have : (⟨1, 0⟩ : P2) ∈ LinearMap.range g2 := by rw [h]; trivial
    rw [range_g2] at this
    simp at this
  exact ((hco.le_iff.mp hle).resolve_left hne)

theorem ker3 (f : P3 →ₗ[Rop] T) (hf : Function.Surjective f) :
    LinearMap.range g3 = LinearMap.ker f := by
  have hco := LinearMap.isCoatom_ker_of_surjective hf
  have hT : Nontrivial T := IsSimpleModule.nontrivial Rop T
  have hle : LinearMap.ker f ≤ LinearMap.range g3 := by
    intro x hx
    rw [range_g3]
    by_contra h0
    have e : (MulOpposite.op (⟨0, 0, 0, 0, 0, x.z3⁻¹, -(x.ze * x.z3⁻¹ * x.z3⁻¹)⟩ : Alg) : Rop) • x
        = ⟨1, 0⟩ := by
      (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext)
      · simp [h0]
      · simp; field_simp; ring
    have h1 : f ⟨1, 0⟩ = 0 := by
      rw [← e, f.map_smul, LinearMap.mem_ker.mp hx, smul_zero]
    obtain ⟨t, ht⟩ := exists_ne (0 : T)
    obtain ⟨y, rfl⟩ := hf t
    apply ht
    rw [← gen3 y, f.map_smul, h1, smul_zero]
  have hne : LinearMap.range g3 ≠ ⊤ := by
    intro h
    have : (⟨1, 0⟩ : P3) ∈ LinearMap.range g3 := by rw [h]; trivial
    rw [range_g3] at this
    simp at this
  exact ((hco.le_iff.mp hle).resolve_left hne)

end kernels

theorem connected : OMA.S_mo_310471.IsConnectedAlgebra Alg := by
  refine ⟨⟨⟨0, 1, by intro h; have := congrArg Alg.a11 h; simp at this⟩⟩, fun e hc hi => ?_⟩
  have c1 := hc ⟨1, 0, 0, 0, 0, 0, 0⟩
  have c2 := hc ⟨0, 0, 0, 1, 0, 0, 0⟩
  have c3 := hc ⟨0, 1, 0, 0, 0, 0, 0⟩
  have c4 := hc ⟨0, 0, 0, 0, 1, 0, 0⟩
  have k12 : e.a12 = 0 := by
    have k := congrArg Alg.a12 c1
    simp only [Alg.mul_def] at k
    linarith
  have k13 : e.a13 = 0 := by
    have k := congrArg Alg.a13 c1
    simp only [Alg.mul_def] at k
    linarith
  have k23 : e.a23 = 0 := by
    have k := congrArg Alg.a23 c2
    simp only [Alg.mul_def] at k
    linarith
  have k22 : e.a22 = e.a11 := by
    have k := congrArg Alg.a12 c3
    simp only [Alg.mul_def] at k
    linarith
  have k33 : e.a33 = e.a11 := by
    have k := congrArg Alg.a23 c4
    simp only [Alg.mul_def] at k
    linarith
  have i1 : e.a11 * e.a11 = e.a11 := congrArg Alg.a11 hi
  have i7 : e.a33 * e.ae + e.ae * e.a33 = e.ae := congrArg Alg.ae hi
  have h01 : e.a11 = 0 ∨ e.a11 = 1 := by
    have : e.a11 * (e.a11 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith
  rcases h01 with h | h
  · left
    rw [k33, h] at i7
    (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> linarith
  · right
    rw [k33, h] at i7
    (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp <;> linarith

theorem S1_simple : IsSimpleModule Rop S1 := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨⟨⟨0⟩, ⟨1⟩, by intro h; have := congrArg S1.u h; simp at this⟩, fun x hx y => ?_⟩
  have hu : x.u ≠ 0 := by
    intro h; apply hx; (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext); simpa using h
  refine ⟨MulOpposite.op ⟨y.u / x.u, 0, 0, 0, 0, 0, 0⟩, ?_⟩
  (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext)
  simp [LinearMap.toSpanSingleton_apply]
  field_simp

theorem N3_not_proj : ¬ Module.Projective Rop N3 := by
  intro hp
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property pi3 (LinearMap.id : N3 →ₗ[Rop] N3)
    (fun y => ⟨⟨y.v, 0⟩, by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext); simp⟩)
  have h1 : (σ ⟨1⟩).z3 = 1 := by
    have := congrArg N3.v (LinearMap.congr_fun hσ ⟨1⟩)
    simpa using this
  have h2 := σ.map_smul (MulOpposite.op ⟨0, 0, 0, 0, 0, 0, 1⟩) ⟨1⟩
  have e : (MulOpposite.op (⟨0, 0, 0, 0, 0, 0, 1⟩ : Alg) : Rop) • (⟨1⟩ : N3) = 0 := by
    (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext); simp
  rw [e, map_zero] at h2
  have := congrArg P3.ze h2
  simp [h1] at this

/-! ### Homological part -/

abbrev AA : ModuleCat.{0} Rop := ModuleCat.of Rop Rop

theorem proj_of_retract {M : Type} [AddCommGroup M] [Module Rop M] (i : M →ₗ[Rop] Rop)
    (p : Rop →ₗ[Rop] M) (h : ∀ x, p (i x) = x) : Projective (ModuleCat.of Rop M) := by
  rw [← IsProjective.iff_projective]
  exact Module.Projective.of_split i p (LinearMap.ext h)

instance projP1 : Projective (ModuleCat.of Rop P1) :=
  proj_of_retract emb1 pr1 (fun x => by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp)
instance projP2 : Projective (ModuleCat.of Rop P2) :=
  proj_of_retract emb2 pr2 (fun x => by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp)
instance projP3 : Projective (ModuleCat.of Rop P3) :=
  proj_of_retract emb3 pr3 (fun x => by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp)

theorem N3_not_proj' : ¬ Projective (ModuleCat.of Rop N3) := fun h =>
  N3_not_proj ((IsProjective.iff_projective N3).mpr h)

abbrev mkSc {X1 X2 X3 : Type} [AddCommGroup X1] [Module Rop X1] [AddCommGroup X2] [Module Rop X2]
    [AddCommGroup X3] [Module Rop X3] (f : X1 →ₗ[Rop] X2) (g : X2 →ₗ[Rop] X3)
    (h : LinearMap.range f = LinearMap.ker g) : ShortComplex (ModuleCat.{0} Rop) :=
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    ext x
    have : f x ∈ LinearMap.ker g := h ▸ LinearMap.mem_range_self f x
    simpa using this)

theorem mkSc_se {X1 X2 X3 : Type} [AddCommGroup X1] [Module Rop X1] [AddCommGroup X2]
    [Module Rop X2] [AddCommGroup X3] [Module Rop X3] (f : X1 →ₗ[Rop] X2) (g : X2 →ₗ[Rop] X3)
    (h : LinearMap.range f = LinearMap.ker g) (hf : Function.Injective f)
    (hg : Function.Surjective g) : (mkSc f g h).ShortExact := by
  have h1 : Mono (mkSc f g h).f := (ModuleCat.mono_iff_injective _).2 hf
  have h2 : Epi (mkSc f g h).g := (ModuleCat.epi_iff_surjective _).2 hg
  exact { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 h, mono_f := h1, epi_g := h2 }

theorem not_lt_two {S : ShortComplex (ModuleCat.{0} Rop)} (hS : S.ShortExact)
    (h1 : ¬ Projective S.X₁) (h2 : Projective S.X₂) : ¬ HasProjectiveDimensionLT S.X₃ 2 := by
  intro h
  apply h1
  rw [projective_iff_hasProjectiveDimensionLT_one]
  exact (hS.hasProjectiveDimensionLT_X₃_iff 0 h2).mp h

section case1
variable {T : Type} [AddCommGroup T] [Module Rop T] (f : P1 →ₗ[Rop] T)
  (hf : Function.Surjective f) (h : LinearMap.range g1 = LinearMap.ker f)

include hf h in
theorem hom_T_zero (ψ : ModuleCat.of Rop T ⟶ AA) : ψ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  obtain ⟨x, rfl⟩ := hf t
  obtain ⟨c, hc⟩ := hom1 (ψ.hom ∘ₗ f)
  have h0 : f ⟨0, 1, 0⟩ = 0 := by
    have : (⟨0, 1, 0⟩ : P1) ∈ LinearMap.range g1 := (range_g1 _).2 rfl
    rw [h] at this
    exact this
  have e : (MulOpposite.op (⟨0, 1, 0, 0, 0, 0, 0⟩ : Alg) : Rop) • (⟨1, 0, 0⟩ : P1) = ⟨0, 1, 0⟩ := by
    (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
  have h2 := (ψ.hom ∘ₗ f).map_smul (MulOpposite.op ⟨0, 1, 0, 0, 0, 0, 0⟩) ⟨1, 0, 0⟩
  rw [e, hc] at h2
  simp only [LinearMap.comp_apply, h0, map_zero] at h2
  have hc0 : c = 0 := by
    have := congrArg (fun a : Rop => a.unop.a12) h2
    simpa using this.symm
  have h3 := (ψ.hom ∘ₗ f).map_smul (emb1 x) ⟨1, 0, 0⟩
  rw [gen1, hc, hc0] at h3
  simp only [LinearMap.comp_apply] at h3
  rw [h3]
  apply MulOpposite.unop_injective
  (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp

open CategoryTheory.Abelian in
include hf h in
theorem case1_main :
    CategoryTheory.projectiveDimension (ModuleCat.of Rop T) = ((1 : ℕ) : WithBot ℕ∞) ∧
      OMA.S_mo_310471.IsNRegular Alg 1 (ModuleCat.of Rop T) := by
  let Sc := mkSc g1 f h
  have hS : Sc.ShortExact := mkSc_se g1 f h g1_inj hf
  let ι : ModuleCat.of Rop P2 ⟶ AA := ModuleCat.ofHom emb2
  let L : ℚ → (AA ⟶ AA) := fun c => OMA.S_mo_310471.leftMulEnd (Alg.scHom c)
  let ξ : Ext.{0} (ModuleCat.of Rop T) AA 1 := hS.extClass.comp (Ext.mk₀ ι) (add_zero 1)
  have key : ∀ e : Ext.{0} (ModuleCat.of Rop T) AA 1,
      ∃ c : ℚ, e = ξ.comp (Ext.mk₀ (L c)) (add_zero 1) := by
    intro e
    obtain ⟨x₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS AA e
      (Ext.eq_zero_of_projective _) (n₀ := 0) rfl
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₁
    obtain ⟨c, d, hcd⟩ := hom2 φ.hom
    refine ⟨c, ?_⟩
    have hφ : φ = ι ≫ L c + Sc.f ≫ (ModuleCat.ofHom emb1 ≫ L d) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rw [hcd x]
      apply MulOpposite.unop_injective
      simp [ι, L, Sc, OMA.S_mo_310471.leftMulEnd]
    rw [hφ, Ext.mk₀_add, Ext.comp_add, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀ Sc.f,
      hS.extClass_comp_assoc, add_zero]
    exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
  have hξ : ξ ≠ 0 := by
    intro h0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS AA (Ext.mk₀ ι) (n₁ := 1) rfl h0
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
    rw [Ext.mk₀_comp_mk₀] at hx₂
    have hx := (Ext.mk₀_bijective _ _).1 hx₂
    obtain ⟨t, ht⟩ := hom1 ψ.hom
    have e : (MulOpposite.op (⟨0, 1, 0, 0, 0, 0, 0⟩ : Alg) : Rop) • (⟨1, 0, 0⟩ : P1)
        = ⟨0, 1, 0⟩ := by
      (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
    have h2 := ψ.hom.map_smul (MulOpposite.op ⟨0, 1, 0, 0, 0, 0, 0⟩) ⟨1, 0, 0⟩
    rw [e, ht] at h2
    have h3 : ψ.hom ⟨0, 1, 0⟩ = MulOpposite.op ⟨0, 0, 0, 1, 0, 0, 0⟩ := by
      have := congrArg (fun k => k.hom (⟨1, 0⟩ : P2)) hx
      simpa [ι, Sc] using this
    rw [h3] at h2
    have := congrArg (fun a : Rop => a.unop.a22) h2
    simp at this
  have hpd : CategoryTheory.projectiveDimension (ModuleCat.of Rop T) = ((1 : ℕ) : WithBot ℕ∞) := by
    apply le_antisymm
    · rw [projectiveDimension_le_iff]
      exact hS.hasProjectiveDimensionLT_X₃ 1
        (inferInstance : HasProjectiveDimensionLT (ModuleCat.of Rop P2) 1)
        (inferInstance : HasProjectiveDimensionLT (ModuleCat.of Rop P1) (1 + 1))
    · rw [projectiveDimension_ge_iff]
      intro hlt
      have := HasProjectiveDimensionLT.subsingleton.{0} (ModuleCat.of Rop T) 1 1 le_rfl AA
      exact hξ (Subsingleton.elim _ _)
  refine ⟨hpd, hpd, ?_, ?_⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    have : Subsingleton (ModuleCat.of Rop T ⟶ AA) :=
      ⟨fun a b => by rw [hom_T_zero f hf h a, hom_T_zero f hf h b]⟩
    exact Ext.homEquiv₀.subsingleton
  · letI := OMA.S_mo_310471.extLeftModule (ModuleCat.of Rop T) 1
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨⟨ξ, 0, hξ⟩, fun x hx y => ?_⟩
    have hsm : ∀ c : ℚ, ξ.comp (Ext.mk₀ (L c)) (add_zero 1) = (Alg.scHom c) • ξ := fun c => rfl
    obtain ⟨c, rfl⟩ := key x
    obtain ⟨d, rfl⟩ := key y
    rw [hsm] at hx
    rw [hsm, hsm]
    have hc : c ≠ 0 := by
      rintro rfl
      apply hx
      rw [map_zero, zero_smul]
    refine ⟨Alg.scHom (d / c), ?_⟩
    rw [LinearMap.toSpanSingleton_apply, ← mul_smul, ← map_mul, div_mul_cancel₀ d hc]

end case1

end Mo310471

open Mo310471 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_310471.main := by
  intro H
  have hs1 : Function.Surjective pi1 := fun y => ⟨⟨y.u, 0, 0⟩, by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext); simp⟩
  have hex : ∃ S : ModuleCat.{0} Algᵐᵒᵖ, IsSimpleModule Algᵐᵒᵖ S ∧
      projectiveDimension S = ((1 : ℕ) : WithBot ℕ∞) := by
    haveI := S1_simple
    exact ⟨ModuleCat.of Rop S1, S1_simple, (case1_main pi1 hs1 (ker1 pi1 hs1)).1⟩
  have hreg : ∀ S : ModuleCat.{0} Algᵐᵒᵖ, IsSimpleModule Algᵐᵒᵖ S →
      projectiveDimension S = ((1 : ℕ) : WithBot ℕ∞) → OMA.S_mo_310471.IsNRegular Alg 1 S := by
    intro S hS hpd
    have hnt : Nontrivial S := IsSimpleModule.nontrivial Rop S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    have hlt : HasProjectiveDimensionLT S 2 := (projectiveDimension_le_iff S 1).mp hpd.le
    by_cases h1 : (MulOpposite.op (⟨1, 0, 0, 0, 0, 0, 0⟩ : Alg) : Rop) • s = 0
    · by_cases h2 : (MulOpposite.op (⟨0, 0, 0, 1, 0, 0, 0⟩ : Alg) : Rop) • s = 0
      · by_cases h3 : (MulOpposite.op (⟨0, 0, 0, 0, 0, 1, 0⟩ : Alg) : Rop) • s = 0
        · exfalso
          apply hs
          have e : (MulOpposite.op (⟨1, 0, 0, 0, 0, 0, 0⟩ : Alg) : Rop)
              + MulOpposite.op (⟨0, 0, 0, 1, 0, 0, 0⟩ : Alg)
              + MulOpposite.op (⟨0, 0, 0, 0, 0, 1, 0⟩ : Alg) = 1 := by
            apply MulOpposite.unop_injective
            (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext) <;> simp
          rw [← one_smul Rop s, ← e, add_smul, add_smul, h1, h2, h3, add_zero, add_zero]
        · exfalso
          let f : P3 →ₗ[Rop] S := (LinearMap.toSpanSingleton Rop S s) ∘ₗ emb3
          have hf : Function.Surjective f := surj_of_ne f ⟨1, 0⟩ (by
            simpa [f, LinearMap.toSpanSingleton_apply] using h3)
          exact not_lt_two (mkSc_se g3 f (ker3 f hf) g3_inj hf) N3_not_proj' inferInstance hlt
      · exfalso
        let f : P2 →ₗ[Rop] S := (LinearMap.toSpanSingleton Rop S s) ∘ₗ emb2
        have hf : Function.Surjective f := surj_of_ne f ⟨1, 0⟩ (by
          simpa [f, LinearMap.toSpanSingleton_apply] using h2)
        exact not_lt_two (mkSc_se g2 f (ker2 f hf) g2_inj hf) N3_not_proj' inferInstance hlt
    · let f : P1 →ₗ[Rop] S := (LinearMap.toSpanSingleton Rop S s) ∘ₗ emb1
      have hf : Function.Surjective f := surj_of_ne f ⟨1, 0, 0⟩ (by
        simpa [f, LinearMap.toSpanSingleton_apply] using h1)
      exact (case1_main f hf (ker1 f hf)).2
  have hfin := H ℚ Alg 1 Nat.one_pos connected hex hreg (ModuleCat.of Rop N3)
  rw [projectiveDimension_le_iff] at hfin
  have hpi : Function.Surjective pi3 := fun y => ⟨⟨y.v, 0⟩, by (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext); simp⟩
  have hk : LinearMap.range g3 = LinearMap.ker pi3 := by
    ext x
    rw [range_g3, LinearMap.mem_ker]
    constructor
    · intro h
      (first | apply Alg.ext | apply P1.ext | apply P2.ext | apply P3.ext | apply N3.ext | apply S1.ext)
      simpa using h
    · intro h
      simpa using congrArg N3.v h
  exact not_lt_two (mkSc_se g3 pi3 hk g3_inj hpi) N3_not_proj' inferInstance hfin
