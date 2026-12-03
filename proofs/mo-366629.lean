import OMAStatements.S_mo_366629

-- Problem: Expansion of the Riemann-Liouville integral
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_366629.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
    (u := fun s => t - s) (u' := fun _ => (-1 : ℝ))
    (v := fun s => ∫ u in (0 : ℝ)..s, x u) (v' := x)
    (fun s _ => by simpa using (hasDerivAt_id s).const_sub t)
    (fun s _ => (hx.integral_hasStrictDerivAt 0 s).hasDerivAt)
    intervalIntegrable_const (hx.intervalIntegrable 0 t)
  beta_reduce at h
  rw [h]
  simp
