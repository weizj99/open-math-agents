import OMAStatements.S_mo_460581

-- Problem: Closed form solutions to polynomial operator equations
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_460581.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h
  dsimp only
  have hb : b ^ 2 = 1 - a ^ 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  · have hPP : (!![a ^ 2, a * b; a * b, b ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) *
        !![a ^ 2, a * b; a * b, b ^ 2] = !![a ^ 2, a * b; a * b, b ^ 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (a ^ 2) * h
      · linear_combination (a * b) * h
      · linear_combination (a * b) * h
      · linear_combination (b ^ 2) * h
    rw [hPP, hPP, sub_self]
  · intro v
    have e : ∑ i, ∑ j, v i * (!![a ^ 2, a * b; a * b, b ^ 2] : Matrix (Fin 2) (Fin 2) ℝ) i j * v j
        = (a * v 0 + b * v 1) ^ 2 := by
      simp [Fin.sum_univ_two]
      ring
    rw [e]
    positivity
