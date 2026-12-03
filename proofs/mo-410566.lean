import OMAStatements.S_mo_410566

-- Problem: Matrix-free linear solve for nullspace
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_410566.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

namespace LTS410566

open Matrix

/-- The product `A (v₁, 1)` written blockwise. -/
lemma block_mulVec {m : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ) (a12 a21 v1 : Fin m → ℝ) (α : ℝ) :
    (fromBlocks A11 (replicateCol Unit a12) (replicateRow Unit a21)
        (Matrix.of fun _ _ => α)).mulVec (Sum.elim v1 (fun _ => (1 : ℝ)))
      = Sum.elim (A11.mulVec v1 + a12) (fun _ => a21 ⬝ᵥ v1 + α) := by
  rw [fromBlocks_mulVec]
  ext (i | i) <;> simp [mulVec, dotProduct]

/-- The (1,1) entry of the Schur complement term. -/
lemma schur_entry {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (a12 a21 : Fin m → ℝ) :
    (replicateRow Unit a21 * B * replicateCol Unit a12) () ()
      = a21 ⬝ᵥ (B.mulVec a12) := by
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, dotProduct, mulVec]

end LTS410566

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA hdet v1
  unfold OMA.S_mo_410566.blockA at *
  rw [LTS410566.block_mulVec]
  constructor
  · intro h
    funext i
    simpa using congrFun h (Sum.inl i)
  · intro h
    let hinv : Invertible A11 := A11.invertibleOfIsUnitDet (Ne.isUnit hA)
    rw [det_fromBlocks₁₁, mul_eq_zero] at hdet
    have h2 := hdet.resolve_left hA
    rw [det_unique] at h2
    have h3 : α - a21 ⬝ᵥ ((⅟A11).mulVec a12) = 0 := by
      have e := LTS410566.schur_entry (⅟A11) a12 a21
      have h4 : α - (replicateRow Unit a21 * ⅟A11 * replicateCol Unit a12) () () = 0 := by
        simpa using h2
      rw [e] at h4
      exact h4
    have h5 : A11.mulVec v1 = -a12 := eq_neg_of_add_eq_zero_left h
    have hv : v1 = -((⅟A11).mulVec a12) := by
      calc v1 = (⅟A11 * A11).mulVec v1 := by rw [invOf_mul_self, one_mulVec]
        _ = (⅟A11).mulVec (A11.mulVec v1) := (mulVec_mulVec _ _ _).symm
        _ = -((⅟A11).mulVec a12) := by rw [h5, mulVec_neg]
    have h6 : a21 ⬝ᵥ v1 + α = 0 := by
      rw [hv, dotProduct_neg]
      linarith
    ext (i | i)
    · simpa using congrFun h i
    · simpa using h6
