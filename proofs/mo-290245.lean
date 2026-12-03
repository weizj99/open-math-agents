import OMAStatements.S_mo_290245

-- Problem: Non-linear first order ODE $ \frac{\mathrm{d}y}{\mathrm{d}x} = \frac{Axy \ + \ By^2 \ + \ Cy}{Dxy \ + Ey \ +\ Fx \ + G}$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_290245.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace LineCounterexample

open OMA.S_mo_290245

/-- For A = B = 1, D = 0, y₀ = 1 the line is `y = -x + 1`, with slope `-1`. -/
theorem hasDerivAt_line (x : ℝ) : HasDerivAt (line 1 1 0 1) (-1) x := by
  have h : HasDerivAt (fun x : ℝ => -1 * x / (1 - 0) + 1) (-1 * 1 / (1 - 0)) x :=
    (((hasDerivAt_id' x).const_mul (-1 : ℝ)).div_const (1 - 0)).add_const 1
  have e : line 1 1 0 1 = fun x : ℝ => -1 * x / (1 - 0) + 1 := by
    funext t
    simp [line]
  rw [e]
  convert h using 1
  norm_num

theorem line_zero : line 1 1 0 1 0 = 1 := by
  simp [line]

end LineCounterexample

/-- Counterexample: A = B = 1, C = D = E = 0, F = G = 1, y₀ = 1, x = 0.
The condition reads 1 - 1 = 0; the line is y = 1 - x; at x = 0 the left side is -1
and the right side is (0 + 1 + 0)/(0 + 0 + 0 + 1) = 1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have h1 := h 1 1 0 0 0 1 1 1 (by norm_num) (by norm_num) 0
    (by rw [LineCounterexample.line_zero]; norm_num)
  rw [(LineCounterexample.hasDerivAt_line 0).deriv, LineCounterexample.line_zero] at h1
  norm_num at h1
