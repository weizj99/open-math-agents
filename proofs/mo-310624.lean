import OMAStatements.S_mo_310624

-- Problem: About Hopf invariant
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_310624.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_310624.main := by
  intro X Y Z _ _ _ B x₁ x₂ y₁ y₂
  simp only [map_add, AddMonoidHom.add_apply]
  abel
