import OMAStatements.S_mo_328425

-- Problem: component group of Neron models
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_328425.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hsurj
  constructor
  · refine (injective_iff_map_eq_one _).2 ?_
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      intro hg
      rw [QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hg
      rw [QuotientGroup.eq_one_iff, h]
      exact hg
  · intro y
    obtain ⟨g, hg⟩ := hsurj y
    exact ⟨(g : G ⧸ K), hg⟩
