import OMAStatements.S_mo_338454

-- Problem: Decay of Laplace (or Mellin) transform beyond region of convergence?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_338454.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have h1 : (-s).re < 0 := by simp [hs]
  have h2 : (-(s+1)).re < 0 := by simp; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have e : ∀ t : ℝ, Complex.exp (-s * t) * (1 - Complex.exp (-t)) =
      Complex.exp (-s * t) - Complex.exp (-(s+1) * t) := by
    intro t; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; ring
  simp_rw [e]
  rw [MeasureTheory.integral_sub (integrableOn_exp_mul_complex_Ioi h1 0)
    (integrableOn_exp_mul_complex_Ioi h2 0), integral_exp_mul_complex_Ioi h1,
    integral_exp_mul_complex_Ioi h2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  try ring
