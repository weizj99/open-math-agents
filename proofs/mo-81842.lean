import OMAStatements.S_mo_81842

-- Problem: Heat equation bounds
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_81842.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81842.main := by
  intro Ω _ μ t a w _ht h hw hf
  constructor
  · rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_mono_ae (hw.const_mul _) hf
    filter_upwards [h] with x hx
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2.1])) hx.2.2
  · apply MeasureTheory.integral_mono_ae hf hw
    filter_upwards [h] with x hx
    have h1 : Real.exp (-a x) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith [hx.1])
    calc Real.exp (-a x) * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right h1 hx.2.2
      _ = w x := one_mul _
