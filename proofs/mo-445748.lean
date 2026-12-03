import OMAStatements.S_mo_445748

-- Problem: Is the square of a primitive cohomology class always primitive?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_445748.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  subst hdiv
  refine ⟨hne, ?_, ?_⟩
  · have h : y + y + y + y = (y + y) + (y + y) := by abel
    rw [h]
    exact ht
  · intro hy
    apply hne
    rw [hy, add_zero]
