import OMAStatements.S_mo_132093

-- Problem: Degree and Family of Scheme
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_132093.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_132093.main := by
  refine ⟨fun x0 x1 y0 y1 => by ring, fun a b c d h => ?_⟩
  have h1 := h 1 0 1 0
  have h2 := h 1 0 0 1
  have h3 := h 0 1 1 0
  have h4 := h 0 1 0 1
  simp at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩
