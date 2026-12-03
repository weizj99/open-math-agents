import OMAStatements.S_mo_355437

-- Problem: Moments of the prime counting function given the moments of the second Chebyshev function
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_355437.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  have hn0 : 0 < n := hh.trans hn
  exact ⟨mul_neg_of_pos_of_neg hh
      (Real.log_neg (div_pos hh hn0) ((div_lt_one hn0).mpr hn)),
    MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)⟩
