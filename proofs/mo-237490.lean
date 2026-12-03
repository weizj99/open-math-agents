import OMAStatements.S_mo_237490

-- Problem: Eigenvalues of the imaginary part of the Symplectic action on Siegel upper half plane
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_237490.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237490.main) := by
  intro h
  have hd : ∀ j : Fin 2, 1 < (![2, 3] : Fin 2 → ℝ) j := by
    intro j; fin_cases j <;> norm_num
  have hU : (!![Complex.I, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) *
      (!![Complex.I, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hV : (!![1, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
      (!![1, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have hc : (!![Complex.I, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (!![1, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, add_comm]
  have key := h 2 ![2, 3] hd _ _ hU hV hc
  have hdet : (OMA.S_mo_237490.weighted ![2, 3] !![Complex.I, 0; 0, 1]).det =
      (OMA.S_mo_237490.weighted ![2, 3] !![1, 0; 0, Complex.I]).det := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff, key]
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdet
  simp [OMA.S_mo_237490.weighted] at hdet
  have him := congrArg Complex.im hdet
  simp at him
  norm_num at him
