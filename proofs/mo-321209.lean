import OMAStatements.S_mo_321209

-- Problem: Dimensions of Lie algebra powers of irreducible representations
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_321209.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

/-!
Witness: the two-dimensional abelian complex Lie algebra `ℂ × ℂ` (commutator
bracket of a commutative algebra, which vanishes).  The adjoint action is
trivial, so every tensor in the cube is invariant, and `2 * 2 * 2 = 8`.
-/

open scoped TensorProduct

namespace AbelianPlane

/-- The plane `ℂ × ℂ`, to carry the (zero) commutator bracket. -/
def Plane : Type := ℂ × ℂ

noncomputable instance : CommRing Plane := inferInstanceAs (CommRing (ℂ × ℂ))
noncomputable instance : Algebra ℂ Plane := inferInstanceAs (Algebra ℂ (ℂ × ℂ))
noncomputable instance : LieRing Plane := LieRing.ofAssociativeRing
noncomputable instance : LieAlgebra ℂ Plane := LieAlgebra.ofAssociativeAlgebra

theorem lie_zero (x y : Plane) : ⁅x, y⁆ = 0 := by
  rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

theorem act_zero (x : Plane) (t : Plane ⊗[ℂ] (Plane ⊗[ℂ] Plane)) : ⁅x, t⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, lie_zero]
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => rw [TensorProduct.LieModule.lie_tmul_right, lie_zero, lie_zero]; simp
    | add p q hp hq =>
      simp only [TensorProduct.zero_tmul, zero_add] at hp hq ⊢
      rw [lie_add, TensorProduct.tmul_add, hp, hq, add_zero]
  | add p q hp hq => rw [lie_add, hp, hq, add_zero]

theorem finrank_plane : Module.finrank ℂ Plane = 2 := by
  show Module.finrank ℂ (ℂ × ℂ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

theorem not_semisimple : ¬ LieAlgebra.IsSemisimple ℂ Plane := by
  intro h
  have hab : IsLieAbelian Plane := ⟨fun x y => lie_zero x y⟩
  have hs : Subsingleton Plane :=
    LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian ℂ Plane
  have h2 := finrank_plane
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact absurd h2 (by norm_num)

theorem rank8 :
    Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ Plane (Plane ⊗[ℂ] (Plane ⊗[ℂ] Plane))) = 8 := by
  have ht : LieModule.IsTrivial Plane (Plane ⊗[ℂ] (Plane ⊗[ℂ] Plane)) := ⟨act_zero⟩
  have h := (LieModule.isTrivial_iff_max_triv_eq_top ℂ Plane
    (Plane ⊗[ℂ] (Plane ⊗[ℂ] Plane))).1 ht
  rw [h]
  show Module.finrank ℂ (⊤ : Submodule ℂ (Plane ⊗[ℂ] (Plane ⊗[ℂ] Plane))) = 8
  rw [finrank_top, Module.finrank_tensorProduct, Module.finrank_tensorProduct, finrank_plane]

end AbelianPlane

theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  refine ⟨AbelianPlane.Plane, inferInstance, inferInstance, ?_, AbelianPlane.not_semisimple,
    AbelianPlane.rank8⟩
  exact inferInstanceAs (Module.Finite ℂ (ℂ × ℂ))
