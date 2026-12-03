import OMAStatements.S_mo_450065

-- Problem: Asymptotic behaviour of the solution to some delayed stochastic differential equation
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_450065.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  intro X
  refine ⟨by norm_num [X], by norm_num [X], ?_⟩
  intro t ht
  have hm : max (t - 1) 0 = 0 := max_eq_right (by linarith [ht.2])
  rw [hm]
  refine ⟨by norm_num [X], ?_⟩
  have h := ((hasDerivAt_id' t).const_mul (9 / 4 : ℝ)).const_sub (1 / 2 : ℝ)
  exact h.congr_deriv (by norm_num [X])
