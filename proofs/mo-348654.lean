import OMAStatements.S_mo_348654

-- Problem: Representations of $\mathbb Z^2$ in ${\rm Symp}(S^2)$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_348654.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_348654 in
theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  have hc : ∀ γ : ℝ, Continuous (fun t : ℝ => axisRotation (t * γ)) := by
    intro γ
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [axisRotation] <;> fun_prop
  have ho : ∀ θ : ℝ, (axisRotation θ).transpose * axisRotation θ = 1 := by
    intro θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linarith [Real.sin_sq_add_cos_sq θ]
  have hdet : ∀ θ : ℝ, (axisRotation θ).det = 1 := by
    intro θ
    simp [axisRotation, Matrix.det_fin_three]
    try linarith [Real.sin_sq_add_cos_sq θ]
  have hcomm : ∀ a b : ℝ, axisRotation a * axisRotation b = axisRotation b * axisRotation a := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;> try ring1
  have h0 : axisRotation 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisRotation]
  exact ⟨hc α, hc β, h0, fun t => ⟨ho _, hdet _, ho _, hdet _, hcomm _ _⟩⟩
