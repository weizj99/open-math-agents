import OMAStatements.S_mo_382704

-- Problem: Dimension of pre-image of variety
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_382704.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_382704.main := by
  refine ⟨by simp, by simp, ?_, Module.finrank_self ℂ⟩
  ext x
  simp
