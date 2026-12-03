import OMAStatements.S_mo_415474

-- Problem: Subquotients of representations and character
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_415474.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have h1 : Module.finrank K U ≤ Module.finrank K V :=
    LinearMap.finrank_le_finrank_of_injective hf
  have h2 : Module.finrank K W ≤ Module.finrank K U := by
    have h := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg, finrank_top] at h
    omega
  have e1 : Module.finrank K U = Module.finrank K V := by omega
  have e2 : Module.finrank K U = Module.finrank K W := by omega
  exact ⟨⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e1).mp hf⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e2).mpr hg, hg⟩⟩
