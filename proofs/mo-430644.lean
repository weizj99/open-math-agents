import OMAStatements.S_mo_430644

-- Problem: Dimension of the determinantal variety
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_430644.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring
