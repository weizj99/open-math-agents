import OMAStatements.S_mo_181931

-- Problem: On a property of the Grothendieck group of a smooth projective curve
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_181931.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  have h2 : det (v + line target - line (det v)) = target := by
    rw [map_sub, map_add, hd, hd, add_sub_cancel_left]
  refine ⟨v + line target - line (det v), ?_, h2, ?_⟩
  · rw [map_sub, map_add, hr, hr, add_sub_cancel_right]
  · rw [h2, hdeg]
