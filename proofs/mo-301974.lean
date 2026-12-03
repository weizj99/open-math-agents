import OMAStatements.S_mo_301974

-- Problem: Harmonic Differential forms with respect to different metrics
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_301974.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨fun x => Real.exp_pos _, fun x => by rw [Real.sin_add_two_pi], ?_,
    fun x => hasDerivAt_const x 1⟩
  have h : HasDerivAt (fun x : ℝ => Real.exp (-Real.sin x))
      (Real.exp (-Real.sin 0) * -Real.cos 0) 0 :=
    ((Real.hasDerivAt_sin 0).neg).exp
  refine h.congr_deriv ?_
  simp
