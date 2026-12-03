import OMAStatements.S_mo_194272

-- Problem: Volume of bounded regions in hyperplane arrangements
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_194272.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  refine ⟨fun v hv => ?_, fun a b => ?_⟩
  · exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hv
  · rw [Real.volume_Icc, max_sub_min_eq_abs']
    rw [show -a - b = -(a + b) by ring, abs_neg]
