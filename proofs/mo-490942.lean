import OMAStatements.S_mo_490942

-- Problem: Tonelli's theorem for Riemann integration
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_490942.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_490942.main := by
  intro f hf
  exact MeasureTheory.lintegral_lintegral_swap hf
