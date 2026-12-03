import OMAStatements.S_mo_92455

-- Problem: Cartesian and strictly associative Path Object.
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_92455.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := by
  intro X Y _ _
  refine ⟨{ toFun := fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p)
            invFun := fun q => q.1.prodMk q.2
            left_inv := fun p => by ext t <;> rfl
            right_inv := fun q => by
              rcases q with ⟨f, g⟩
              rfl }, ?_⟩
  intro p t
  rfl
