import OMAStatements.S_mo_417927

-- Problem: A pde inequality
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_417927.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_417927.main := by
  intro X f g lap x₀ B hB hnonneg hmax hg hlap hpde x
  have h0 := hnonneg x₀
  have hx := hmax x
  have h1 : 0 ≤ f x₀ * (g x₀ - f x₀) := by nlinarith
  rcases eq_or_lt_of_le h0 with h | h
  · linarith
  · have h2 : f x₀ ≤ g x₀ := by
      refine not_lt.mp fun hc => ?_
      nlinarith
    linarith
