import OMAStatements.S_mo_150330

-- Problem: Integral values of rational map
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_150330.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have h1 : (0:ℚ) < t^2+1 := by positivity
  have h2 : (0:ℚ) < 2*t^2+3 := by positivity
  have a : 0 < (t^2+1)/(2*t^2+3) := div_pos h1 h2
  have b : (t^2+1)/(2*t^2+3) < 1 := by
    rw [div_lt_one h2]
    nlinarith [sq_nonneg t]
  refine ⟨a, b, fun z hz => ?_⟩
  rw [hz] at a b
  have a' : (0:ℤ) < z := by exact_mod_cast a
  have b' : z < 1 := by exact_mod_cast b
  omega
