import OMAStatements.S_mo_335417

-- Problem: Complexity of existence of simple polygonalization with prescribed area?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_335417.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  refine ⟨⟨|D|, by simp⟩, ?_⟩
  intro h
  rw [div_eq_div_iff (by norm_num) (by norm_num)] at h
  have h3 : |D| * 3 = 1 * 2 := by exact_mod_cast h
  omega
