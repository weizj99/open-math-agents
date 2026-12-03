import OMAStatements.S_mo_441390

-- Problem: Representation determined by traces
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_441390.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_441390.main := by
  intro a b c d e f g h h1 h2 A B Binv
  refine ⟨?_, ?_, ?_⟩
  · simp only [A, B, Binv, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    ring
  · simp only [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    linear_combination (-2 : ℝ) * h1
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h2
    · simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
      try ring
    · simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
      try ring
    · simp [B, Binv, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination h2
