import OMAStatements.S_mo_420110

-- Problem: Projections in von Neumann algebra tensor product
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_420110.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, fun x => ?_⟩
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single (F x)
