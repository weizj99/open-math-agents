import OMAStatements.S_mo_443809

-- Problem: efficient numerical algorithm for matrix determinant
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_443809.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace DiagonalSignCounterexample

/-- Both `1 - c` and `1 + c` are eigenvalues of `I - c • diag(1, -1)`. -/
theorem mem_spectrum (c μ : ℂ) (hμ : μ = 1 - c ∨ μ = 1 + c) :
    μ ∈ spectrum ℂ (1 - c • Matrix.diagonal ![(1 : ℂ), -1]) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have h0 : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ
      - (1 - c • Matrix.diagonal ![(1 : ℂ), -1])).det = 0 := by
    rw [Matrix.det_fin_two]
    rcases hμ with rfl | rfl <;> simp [Matrix.algebraMap_matrix_apply]
  rw [h0]
  simp

end DiagonalSignCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 2 (Matrix.diagonal ![(1 : ℂ), -1]) (by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp)
  have h1 := hc _ (DiagonalSignCounterexample.mem_spectrum c (1 - c) (Or.inl rfl))
  have h2 := hc _ (DiagonalSignCounterexample.mem_spectrum c (1 + c) (Or.inr rfl))
  have h3 : ‖(1 - c) + (1 + c)‖ ≤ ‖1 - c‖ + ‖1 + c‖ := norm_add_le _ _
  have e : (1 - c) + (1 + c) = (2 : ℂ) := by ring
  rw [e] at h3
  have h4 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h4] at h3
  linarith
