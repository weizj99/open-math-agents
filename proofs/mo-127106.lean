import OMAStatements.S_mo_127106

-- Problem: Elements of minimal length in normal closures of elements in free groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_127106.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace CommutatorNormalRoot

open OMA.S_mo_127106

/-- Sign map: `x ↦ -1`, `y ↦ 1`, into the commutative group `ℤˣ`. -/
def sgn : FreeGroup (Fin 2) →* ℤˣ :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then (-1 : ℤˣ) else 1)

/-- Map to `S₃`: `x ↦ (0 1)`, `y ↦ (1 2)`. -/
def toPerm : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2)

theorem sgn_c : sgn c = 1 := by
  simp [sgn, c, x, y]

theorem sgn_w : sgn w = -1 := by
  simp [sgn, w, x, y]

theorem c_eq : c = w * (y * w⁻¹ * y⁻¹) := by
  simp only [c, w]
  group

theorem not_conj_of_sgn {a b : FreeGroup (Fin 2)} (ha : sgn a = 1) (hb : sgn b ≠ 1) :
    ¬ IsConj a b := by
  intro h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  apply hb
  rw [← hg]
  simp [ha]

theorem c_ne_one : c ≠ 1 := by
  intro h
  have h2 : toPerm c = 1 := by rw [h, map_one]
  have h3 : toPerm c = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 *
      (Equiv.swap (0 : Fin 3) 1)⁻¹ * (Equiv.swap (1 : Fin 3) 2)⁻¹ := by
    simp [toPerm, c, x, y]
  rw [h3] at h2
  revert h2
  decide

theorem mem_of_conj (a b d : FreeGroup (Fin 2)) (h : d = a * (b * a⁻¹ * b⁻¹)) :
    d ∈ Subgroup.normalClosure ({a} : Set (FreeGroup (Fin 2))) := by
  subst h
  have ha : a ∈ Subgroup.normalClosure ({a} : Set (FreeGroup (Fin 2))) :=
    Subgroup.subset_normalClosure (Set.mem_singleton a)
  exact Subgroup.mul_mem _ ha
    (Subgroup.normalClosure_normal.conj_mem _ (Subgroup.inv_mem _ ha) b)

end CommutatorNormalRoot

open CommutatorNormalRoot OMA.S_mo_127106 in
theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  refine ⟨?_, c_ne_one, ?_, ?_⟩
  · have h := c_eq
    exact mem_of_conj _ _ _ h
  · exact not_conj_of_sgn sgn_c (by rw [sgn_w]; decide)
  · exact not_conj_of_sgn sgn_c (by rw [map_inv, sgn_w]; decide)
