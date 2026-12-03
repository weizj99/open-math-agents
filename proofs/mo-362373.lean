import OMAStatements.S_mo_362373

-- Problem: Central simple algebras via cohomology
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_362373.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_362373.main := by
  intro K _ m n A A' B B' a b ha hb
  refine ⟨Matrix.mul_kronecker_mul _ _ _ _, a * b, mul_ne_zero ha hb, ?_⟩
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
