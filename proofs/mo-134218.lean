import OMAStatements.S_mo_134218

-- Problem: Mappings between Banach spaces
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_134218.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨fun x => ?_, continuous_abs, not_differentiableAt_abs_zero⟩
  rw [abs_abs]
  have h := Real.one_le_exp (abs_nonneg x)
  exact le_mul_of_one_le_left (abs_nonneg x) h
