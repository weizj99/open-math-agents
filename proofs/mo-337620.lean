import OMAStatements.S_mo_337620

-- Problem: Del Pezzo surfaces and Picard--Lefschetz theory
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_337620.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  refine ⟨fun hd h => ?_, fun h => ?_⟩
  · have h0 : OMA.S_mo_337620.transform b d d = 0 := by
      show d + (b d d) • d = 0
      rw [h]; simp
    refine ⟨h0, fun hinj => hd (hinj ?_)⟩
    rw [h0]
    show (0 : V) = 0 + (b 0 d) • d
    simp
  · show d + (b d d) • d = -d
    rw [h, neg_smul, two_smul]; abel
