import OMAStatements.S_mo_152194

-- Problem: Lattices achieving best density
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_152194.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_152194.main := by
  intro a ha
  have hpos : 0 < |a| := abs_pos.mpr ha
  have hne : |a| ≠ 0 := hpos.ne'
  refine ⟨fun k hk => ?_, ⟨1, one_ne_zero, by simp⟩, by field_simp⟩
  rw [abs_mul]
  have h1 : (1:ℝ) ≤ |(k:ℝ)| := by
    have h0 := Int.one_le_abs hk
    exact_mod_cast h0
  exact le_mul_of_one_le_left hpos.le h1
