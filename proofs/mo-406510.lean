import OMAStatements.S_mo_406510

-- Problem: L^1-norm of the trace on the unitary group
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_406510.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_406510.main := by
  intro _ μ hμ
  have h : ∀ U : Matrix.unitaryGroup (Fin 1) ℂ,
      ‖Matrix.trace (U : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    intro U
    have h1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have h2 := congrFun (congrFun h1 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq] at h2
    have h3 := congrArg norm h2
    rw [norm_mul, norm_star, norm_one] at h3
    rw [Matrix.trace_fin_one]
    nlinarith [norm_nonneg ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0)]
  simp_rw [h]
  simp
