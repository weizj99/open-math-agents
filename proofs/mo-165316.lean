import OMAStatements.S_mo_165316

-- Problem: mo-165316
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_165316.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

namespace MO165316

open Matrix
open scoped Matrix commutatorElement

abbrev F := ZMod 3
abbrev H := Matrix.SpecialLinearGroup (Fin 2) F

def mat (a b c d : F) (h : a * d - b * c = 1) : H :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

lemma determinant (x : H) :
    x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using x.property

lemma entry_mul (x y : H) (i j : Fin 2) :
    (x * y) i j = x i 0 * y 0 j + x i 1 * y 1 j := by
  change (x.val * y.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

def upper : Subgroup H where
  carrier := {x | x 1 0 = 0}
  one_mem' := by decide
  mul_mem' {x y} hx hy := by
    change x 1 0 = 0 at hx
    change y 1 0 = 0 at hy
    change (x * y) 1 0 = 0
    simp [entry_mul, hx, hy]
  inv_mem' {x} hx := by
    change x 1 0 = 0 at hx
    change x.val.adjugate 1 0 = 0
    rw [Matrix.adjugate_fin_two]
    change -(x 1 0) = 0
    simp [hx]

lemma upper_diag (x : H) (hx : x ∈ upper) : x 1 1 = x 0 0 := by
  have inv₃ : ∀ a d : F, a * d = 1 → d = a := by decide
  apply inv₃
  have hz : x 1 0 = 0 := hx
  simpa [hz] using determinant x

lemma upper_comm {x y : H} (hx : x ∈ upper) (hy : y ∈ upper) : x * y = y * x := by
  have hxd := upper_diag x hx
  have hyd := upper_diag y hy
  change x 1 0 = 0 at hx
  change y 1 0 = 0 at hy
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [entry_mul, hx, hy, hxd, hyd] <;> ring

def w : H := mat 0 2 1 0 (by decide)

lemma w_out : w ∉ upper := by
  change (1 : F) ≠ 0
  decide

lemma double_coset (x : H) (hx : x ∉ upper) :
    ∃ l ∈ upper, ∃ r ∈ upper, x = l * w * r := by
  change x 1 0 ≠ 0 at hx
  have sq : ∀ c : F, c ≠ 0 → c * c = 1 := by decide
  have coords : ∀ a b c d : F, a*d - b*c = 1 → c ≠ 0 →
      a*(c*d) + c*2 = b ∧ c*(c*d) = d := by decide
  have h := coords _ _ _ _ (determinant x) hx
  let l := mat (x 1 0) (x 0 0) 0 (x 1 0) (by simpa using sq _ hx)
  let r := mat 1 (x 1 0 * x 1 1) 0 1 (by simp)
  refine ⟨l, rfl, r, rfl, ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change x.val i j = ((l.val * w.val) * r.val) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [l, r, w, mat] <;> first | exact h.1.symm | exact h.2.symm

lemma upper_coatom : IsCoatom upper := by
  constructor
  · intro ht
    apply w_out
    rw [ht]
    exact Subgroup.mem_top _
  · intro K hK
    obtain ⟨x, hxK, hx⟩ := SetLike.exists_of_lt hK
    obtain ⟨l, hl, r, hr, e⟩ := double_coset x hx
    have hw : w ∈ K := by
      have hm := K.mul_mem (K.mul_mem (K.inv_mem (hK.le hl)) hxK) (K.inv_mem (hK.le hr))
      simpa [e, mul_assoc] using hm
    apply top_unique
    intro y _
    by_cases hy : y ∈ upper
    · exact hK.le hy
    · obtain ⟨a, ha, b, hb, rfl⟩ := double_coset y hy
      exact K.mul_mem (K.mul_mem (hK.le ha) hw) (hK.le hb)

def t : H := mat 2 2 0 2 (by decide)
def s : H := mat 2 1 0 2 (by decide)
def p : H := mat 1 2 2 2 (by decide)
def q : H := mat 1 1 1 2 (by decide)
def z : H := mat 2 0 0 2 (by decide)

lemma comm_of_mul {x y k : H} (h : x*y = k*(y*x)) : ⁅x, y⁆ = k := by
  rw [commutatorElement_def, h]
  group

lemma comm_values : ⁅w, t⁆ = p ∧ ⁅w, s⁆ = q ∧ ⁅p, q⁆ = z := by
  refine ⟨comm_of_mul ?_, comm_of_mul ?_, comm_of_mul ?_⟩ <;>
    apply Matrix.SpecialLinearGroup.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> simp only [entry_mul] <;> decide

lemma derived_ne_bot : derivedSeries H 2 ≠ ⊥ := by
  intro he
  have first_mem (a b : H) : ⁅a, b⁆ ∈ derivedSeries H 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  obtain ⟨hp, hq, hz⟩ := comm_values
  have hm : ⁅⁅w, t⁆, ⁅w, s⁆⁆ ∈ derivedSeries H 2 :=
    Subgroup.commutator_mem_commutator (first_mem w t) (first_mem w s)
  rw [hp, hq, hz, he, Subgroup.mem_bot] at hm
  have heq := congrArg (fun x : H => x 0 0) hm
  exact (by decide : (2 : F) ≠ 1) heq

universe u

theorem counterexample : ¬ (∀ (G : Type u) [Group G] [Infinite G],
    (∃ M : Subgroup G, IsCoatom M ∧ IsMulCommutative M) →
      Group.IsSolvable G ∧ derivedSeries G 2 = ⊥) := by
  intro universal
  let A := ULift.{u} (Multiplicative ℤ)
  let f := MonoidHom.fst H A
  have hf : Function.Surjective f := fun x => ⟨(x, 1), rfl⟩
  have hmax := Subgroup.isCoatom_comap_of_surjective hf upper_coatom
  have hab : IsMulCommutative (upper.comap f) := by
    apply IsMulCommutative.of_setLike_mul_comm
    intro x hx y hy
    exact Prod.ext (upper_comm hx hy) (mul_comm x.2 y.2)
  have he := (universal (H × A) ⟨upper.comap f, hmax, hab⟩).2
  have hm := map_derivedSeries_eq hf 2
  rw [he, Subgroup.map_bot] at hm
  exact derived_ne_bot hm.symm

end MO165316

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165316.main) :=
  MO165316.counterexample
