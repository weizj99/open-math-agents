import OMAStatements.S_mo_488984

-- Problem: Alternating sign in a formula for the Euler class
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_488984.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo488984

open OMA.S_mo_488984

theorem pairedSum_transpose {R : Type*} [CommRing R] [Algebra ℝ R] (n : ℕ)
    (Ω : Matrix (Fin (2*n)) (Fin (2*n)) R) (hΩ : Ω.transpose = -Ω) :
    pairedSum Ω.transpose = (-1 : R)^n * pairedSum Ω := by
  rw [hΩ]
  unfold pairedSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.neg_apply]
  rw [Finset.prod_neg]
  simp only [Finset.card_univ, Fintype.card_fin]
  ring

theorem coeff_eq (n : ℕ) :
    ((-4 * Real.pi)⁻¹ ^ n / n.factorial : ℝ)
      = (-1)^n * ((4 * Real.pi)⁻¹ ^ n / n.factorial) := by
  have h : (-4 * Real.pi)⁻¹ = (-1) * (4 * Real.pi)⁻¹ := by
    rw [neg_mul, inv_neg]; ring
  rw [h, mul_pow]; ring

end Mo488984

theorem OMA.solution : type_of% @OMA.S_mo_488984.main := by
  intro R _ _ n _ Ω hΩ
  have h1 := Mo488984.pairedSum_transpose n Ω hΩ
  refine ⟨h1, ?_⟩
  unfold OMA.S_mo_488984.rowEuler
  rw [h1, Mo488984.coeff_eq, mul_smul, ← mul_smul_comm, Algebra.smul_def ((-1 : ℝ)^n)]
  simp
