import OMAStatements.S_mo_450199

-- Problem: Confusion about proof of $C^0$ bounds for Floer curves on cotangent bundles
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_450199.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace FloerComparison

/-- At `μ = 1, ν = 0, s₁ = 0, s₂ = 2` the comparison function is `s - s²/2`. -/
theorem v_eq : OMA.S_mo_450199.v 1 0 0 2 = fun s : ℝ => s - 1 / 2 * s ^ 2 := by
  funext s
  simp only [OMA.S_mo_450199.v]
  ring

theorem hasDerivAt_v (s : ℝ) : HasDerivAt (fun s : ℝ => s - 1 / 2 * s ^ 2) (1 - s) s := by
  refine HasDerivAt.congr_deriv
    ((hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ))) ?_
  simp

theorem deriv_v : deriv (fun s : ℝ => s - 1 / 2 * s ^ 2) = fun s : ℝ => 1 - s := by
  funext s
  exact (hasDerivAt_v s).deriv

theorem deriv2_v (s : ℝ) : deriv (deriv (fun s : ℝ => s - 1 / 2 * s ^ 2)) s = -1 := by
  rw [deriv_v]
  have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
    refine HasDerivAt.congr_deriv ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)) ?_
    norm_num
  exact h2.deriv

end FloerComparison

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have h1 := h 1 0 0 2 (by norm_num) (by norm_num) (by norm_num) 1 (by constructor <;> norm_num)
  rw [FloerComparison.v_eq, FloerComparison.deriv2_v] at h1
  norm_num at h1
