import OMAStatements.S_mo_440773

-- Problem: Discreteness of volumes of boundary-parabolic representations
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_440773.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  have h : Set.range f ⊆
      Set.range (fun c : ConnectedComponents X => f (Quotient.out c)) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(x : ConnectedComponents X), ?_⟩
    have hx : ((Quotient.out (x : ConnectedComponents X) : X) : ConnectedComponents X) = x :=
      Quotient.out_eq _
    exact hf _ _ (ConnectedComponents.coe_eq_coe'.1 hx)
  exact (Set.finite_range _).subset h
