import OMAStatements.S_mo_343127

-- Problem: Étale group scheme exact sequence
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_343127.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_343127.main := by
  intro T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
