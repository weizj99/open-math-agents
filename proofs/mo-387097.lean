import OMAStatements.S_mo_387097

-- Problem: Non-trivial $\mathbb{R^3}\rightarrow\mathbb{R^3}$ maps with constant singular values
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_387097.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  intro A
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hA : Matrix.trace (Matrix.transpose A * A) =
      2 * 2 + (2 * 2) + (Real.sqrt 3 / 4 * (Real.sqrt 3 / 4) + Real.sqrt 2 * Real.sqrt 2) := by
    simp only [A, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diag_apply]
    simp
  rw [hA, h8]
  intro h
  nlinarith [h, h2, h3]
