import OMAStatements.S_mo_348073

-- Problem: The log transform turns scalar multiplication into addition. Is there an analogous transformation for matrix-vector multiplication?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_348073.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix

namespace Mo348073

/-- The shear matrix fixes the first basis vector. -/
theorem shear_e1 :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The shear matrix sends the second basis vector to (1, 1). -/
theorem shear_e2 :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, 1] = ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Mo348073

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _ hex
  obtain ⟨f, hf, h⟩ := hex
  obtain ⟨c, hc⟩ := h !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have h1 := hc ![1, 0] (by
    intro h0
    have := congrFun h0 0
    simp at this)
  have h2 := hc ![0, 1] (by
    intro h0
    have := congrFun h0 1
    simp at this)
  rw [Mo348073.shear_e1] at h1
  rw [Mo348073.shear_e2] at h2
  have hc0 : c = 0 := by
    have h3 : f ![1, 0] + 0 = f ![1, 0] + c := by rw [add_zero]; exact h1
    exact (add_left_cancel h3).symm
  rw [hc0, add_zero] at h2
  have h4 := congrFun (hf h2) 0
  simp at h4
