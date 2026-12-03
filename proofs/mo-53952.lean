import OMAStatements.S_mo_53952

-- Problem: Maximal ideals in polynomial rings over algebraically closed fields - when Weak Nullstellensatz does not apply
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_53952.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_53952.main := by
  intro K _ _ n I
  exact MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton
