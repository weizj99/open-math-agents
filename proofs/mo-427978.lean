import OMAStatements.S_mo_427978

-- Problem: how to efficiently find level sets (using a modification of a root-finding algorithm)?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_427978.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have h : ∀ i, ∃ x, x ∈ Set.Icc (0:ℝ) 1 ∧ f x = c i := by
    intro i
    have hiv := intermediate_value_Icc (zero_le_one (α := ℝ)) hf
    obtain ⟨x, hx, hfx⟩ := hiv ⟨(hlo i).le, (hhi i).le⟩
    exact ⟨x, hx, hfx⟩
  choose a ha using h
  refine ⟨a, ha, ?_⟩
  intro i j hij
  by_contra hcon
  have hle : a j ≤ a i := not_lt.mp hcon
  have hmon := hm (ha j).1 (ha i).1 hle
  rw [(ha j).2, (ha i).2] at hmon
  exact absurd (hc hij) (not_lt.mpr hmon)
