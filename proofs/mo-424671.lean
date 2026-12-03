import OMAStatements.S_mo_424671

-- Problem: The $\pi_1(BM)$ action on $H^*(BH,R)$ in a Serre fibration $BH\to BG\to BM$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_424671.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_424671.main := by
  intro J L R
  refine ⟨?_, ?_, ?_, by decide⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J, L, Matrix.mul_apply, Fin.sum_univ_two]
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, R, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
