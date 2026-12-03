import OMAStatements.S_mo_362083

-- Problem: Calculate Radon-Nikodym derivative
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_362083.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h1 : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have h2 : -(2 : ℝ) * ((1 : ℝ) / 2 - 1) = 1 := by norm_num
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, h2]
  · rw [h1, h2, ← Real.exp_add]
    intro h
    have h3 := Real.exp_injective h
    norm_num at h3
