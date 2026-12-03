import OMAStatements.S_mo_413328

-- Problem: When exponential map is 1-1 from vector fields to diffeomorphisms
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_413328.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨?_, ?_, ?_, mul_ne_zero two_ne_zero Real.pi_ne_zero⟩
  · intro t x y
    simp only [OMA.S_mo_413328.flow]
    linear_combination (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  · intro x y
    simp [OMA.S_mo_413328.flow]
  · have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
    have h2 := (Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0 h1
    have h3 : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * t))
        (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)) 0 := h2
    have e : (fun t => (OMA.S_mo_413328.flow t 1 0).2)
        = fun t : ℝ => Real.sin (2 * Real.pi * t) := by
      funext t
      simp [OMA.S_mo_413328.flow]
    rw [e]
    exact h3.congr_deriv (by simp)
