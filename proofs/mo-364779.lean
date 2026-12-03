import OMAStatements.S_mo_364779

-- Problem: Going from a class of path functions to a topology
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_364779.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_364779.main := by
  intro S F
  constructor
  · rintro ⟨T, hT⟩ f hf
    rw [hT, continuous_def]
    intro U hU
    apply hf U
    intro g hg
    exact (continuous_def.1 ((hT g).1 hg)) U hU
  · intro h
    refine ⟨⨆ g : F, TopologicalSpace.coinduced g.1 inferInstance,
      fun f => ⟨fun hf => ?_, fun hf => ?_⟩⟩
    · rw [continuous_def]
      intro U hU
      rw [isOpen_iSup_iff] at hU
      exact isOpen_coinduced.1 (hU ⟨f, hf⟩)
    · apply h f
      intro U hU
      rw [continuous_def] at hf
      apply hf
      rw [isOpen_iSup_iff]
      intro g
      exact isOpen_coinduced.2 (hU g.1 g.2)
