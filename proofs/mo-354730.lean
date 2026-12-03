import OMAStatements.S_mo_354730

-- Problem: Positive solutions for semilinear parabolic equations
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_354730.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, fun s t => by rw [neg_add, Real.exp_add], fun t => ?_,
    fun t ht => ⟨Real.exp_pos _, by
      have h := Real.exp_lt_exp.mpr (show -t < 0 by linarith)
      rwa [Real.exp_zero] at h⟩⟩
  have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
    ((hasDerivAt_id t).neg).exp
  have e : Real.exp (-t) * (-1) = -Real.exp (-t) := by ring
  rw [e] at h
  exact h
