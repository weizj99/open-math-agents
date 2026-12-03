import OMAStatements.S_mo_336378

-- Problem: fractional compact Sobolev embedding on lipschitz domain
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_336378.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_336378.main := by
  intro d₀ d₁ dh M hM h₀ hh h₁ hint hweak ε hε
  have hM1 : 0 < M + 1 := by linarith
  obtain ⟨N, hN⟩ := hweak (ε ^ 2 / (M + 1)) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  have h1 := hN i j hi hj
  have h2 : dh i j ^ 2 < ε ^ 2 := by
    calc dh i j ^ 2 ≤ d₀ i j * d₁ i j := hint i j
      _ ≤ d₀ i j * M := mul_le_mul_of_nonneg_left (h₁ i j) (h₀ i j)
      _ ≤ ε ^ 2 / (M + 1) * M := mul_le_mul_of_nonneg_right h1.le hM
      _ < ε ^ 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM1]
        nlinarith [sq_pos_of_pos hε]
  exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h2 hε.le)
