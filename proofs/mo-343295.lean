import OMAStatements.S_mo_343295

-- Problem: Do these Zariski-dense subgroups of complex Chevalley group have non-empty intersection with this Bruhat cell?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_343295.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo343295

open OMA.S_mo_343295

noncomputable def P : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1, 0; 0, ((Real.sqrt 2 : ℝ) : ℂ), 1]

theorem P_det : P.det = 1 := by
  simp [Matrix.det_fin_three, P]

end Mo343295

open OMA.S_mo_343295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343295.main) := by
  intro h
  obtain ⟨a, -, U, V, ⟨hU, hUt⟩, ⟨hV, hVt⟩, e⟩ :=
    h ⊤ inferInstance inferInstance Mo343295.P Mo343295.P_det
  have hU10 : U 1 0 = 0 := hUt 1 0 (by decide)
  have hU20 : U 2 0 = 0 := hUt 2 0 (by decide)
  have hU21 : U 2 1 = 0 := hUt 2 1 (by decide)
  have hV10 : V 1 0 = 0 := hVt 1 0 (by decide)
  have hV20 : V 2 0 = 0 := hVt 2 0 (by decide)
  have hV21 : V 2 1 = 0 := hVt 2 1 (by decide)
  have hU' : U 0 0 * U 1 1 * U 2 2 = 1 := by
    rw [Matrix.det_fin_three] at hU
    simp [hU10, hU20, hU21] at hU
    linear_combination hU
  have hV' : V 0 0 * V 1 1 * V 2 2 = 1 := by
    rw [Matrix.det_fin_three] at hV
    simp [hV10, hV20, hV21] at hV
    linear_combination hV
  have e1 : ((a.val 1 0 : ℤ) : ℂ) = -(U 1 1 * V 0 0) := by
    have := congrFun (congrFun e 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, Mo343295.P, c, matC,
      hU10, hU20, hU21, hV10, hV20, hV21] at this
    linear_combination this
  have e2 : ((a.val 2 0 : ℤ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) * (-(U 1 1 * V 0 0)) := by
    have := congrFun (congrFun e 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, Mo343295.P, c, matC,
      hU10, hU20, hU21, hV10, hV20, hV21] at this
    linear_combination this
  have h3 : ((a.val 2 0 : ℤ) : ℂ) = ((Real.sqrt 2 * ((a.val 1 0 : ℤ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [e2, e1]
  have h4 : ((a.val 2 0 : ℤ) : ℝ) = Real.sqrt 2 * ((a.val 1 0 : ℤ) : ℝ) := by
    exact_mod_cast h3
  have h0 : a.val 1 0 ≠ 0 := by
    intro h0
    rw [h0] at e1
    simp at e1
    rcases e1 with h | h
    · rw [h] at hU'
      simp at hU'
    · rw [h] at hV'
      simp at hV'
  have h0' : ((a.val 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast h0
  apply irrational_sqrt_two
  refine ⟨(a.val 2 0 : ℚ) / (a.val 1 0 : ℚ), ?_⟩
  push_cast
  rw [h4]
  field_simp
