import OMAStatements.S_mo_441973

-- Problem: Tangential basepoint of a log singular local system
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_441973.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id' (0 : ℝ)).pow 2).mul
      ((hasDerivAt_id' (0 : ℝ)).sub_const 1)).const_sub ((0 : ℝ) ^ 2)
    exact h.congr_deriv (by norm_num)
  · have h := ((hasDerivAt_id' (0 : ℝ)).pow 2).sub_const ((0 : ℝ) ^ 2 * (0 - 1))
    exact h.congr_deriv (by norm_num)
  · intro x y
    ring
