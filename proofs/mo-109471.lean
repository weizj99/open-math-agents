import OMAStatements.S_mo_109471

-- Problem: Expectation of a multivariate Gaussian over a plane
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_109471.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb v
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have h1 : inner ℝ b v = c := by
    show inner ℝ b ((c / ‖b‖ ^ 2) • b) = c
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨h1, fun hx => ?_⟩
  have h2 : inner ℝ v (x - v) = 0 := by
    show inner ℝ ((c / ‖b‖ ^ 2) • b) (x - v) = 0
    rw [real_inner_smul_left, inner_sub_right, hx, h1, sub_self, mul_zero]
  have h3 := norm_add_sq_real v (x - v)
  rw [add_sub_cancel, h2] at h3
  linarith
