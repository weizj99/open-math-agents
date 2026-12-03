import OMAStatements.S_mo_284505

-- Problem: When can we integrate a distribution over a smooth domain?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_284505.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := fun h => lt_irrefl _ h.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Icc]
    simp [h0]
  · rw [Measure.dirac_apply' _ measurableSet_Ioo]
    simp [h1]
  · rw [integral_dirac]
    simp [h0]
  · rw [integral_dirac]
    simp [h1]
