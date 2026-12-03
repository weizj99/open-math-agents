import OMAStatements.S_mo_230836

-- Problem: Exponential analogue of formal connections
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_230836.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

namespace Mo230836

open Matrix

/-- Leibniz rule for the entrywise derivative of a matrix product. -/
theorem map_mul_D {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem map_one_D {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
  ext i j
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

end Mo230836

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  refine ⟨?_, fun g h => ?_⟩
  · unfold OMA.S_mo_230836.act
    simp [Mo230836.map_one_D]
  · unfold OMA.S_mo_230836.act
    have hh : (h : Matrix (Fin n) (Fin n) R) * ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)
        = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, Mo230836.map_mul_D]
    generalize (g : Matrix (Fin n) (Fin n) R) = G at *
    generalize (h : Matrix (Fin n) (Fin n) R) = H at *
    generalize ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = G' at *
    generalize ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = H' at *
    have key : G.map D * H * (H' * G') = G.map D * G' := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (G.map D), hh, Matrix.mul_one]
    rw [add_mul (G.map D * H), key]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
