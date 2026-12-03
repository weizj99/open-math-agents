import OMAStatements.S_mo_257399

-- Problem: An almost continuous map from the $n$-dimensional ball to the unit circle
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_257399.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace CircleAngle

open Complex

theorem arg_quot :
    arg ((-I) / exp (Real.pi / 4 * I)) = -(3 * Real.pi / 4) := by
  have h : (-I) / exp ((Real.pi : ℂ) / 4 * I)
      = cos ((-(3 * Real.pi / 4) : ℝ) : ℂ) + sin ((-(3 * Real.pi / 4) : ℝ) : ℂ) * I := by
    rw [← Complex.exp_mul_I, div_eq_iff (exp_ne_zero _), ← Complex.exp_add]
    have h2 : ((-(3 * Real.pi / 4) : ℝ) : ℂ) * I + (Real.pi : ℂ) / 4 * I
        = (-((Real.pi : ℂ) / 2)) * I := by
      push_cast; ring
    rw [h2, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  rw [h, Complex.arg_cos_add_sin_mul_I
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

end CircleAngle

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro hm
  unfold OMA.S_mo_257399.e at hm
  have hp := Real.pi_pos
  have h3 := Real.two_le_pi
  rw [CircleAngle.arg_quot, abs_neg, abs_of_pos (by positivity),
    div_eq_iff (by positivity)] at hm
  nlinarith [mul_pos hp (by linarith : (0 : ℝ) < 2 * Real.pi - 1)]
