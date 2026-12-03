import OMAStatements.S_mo_204369

-- Problem: Functions whose Laplace transforms have prescribed behavior at minus infinity
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_204369.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

namespace Mo204369
open OMA.S_mo_204369

theorem gl (s : ℝ) : gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s ^ 2 / 4) := by
  unfold gaussianLaplace
  have h1 : ∀ t : ℝ, Real.exp (-t ^ 2 - s * t)
      = Real.exp (s ^ 2 / 4) * Real.exp (-1 * (t + s / 2) ^ 2) := by
    intro t
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h1]
  rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_add_right_eq_self (fun t : ℝ => Real.exp (-1 * t ^ 2)) (s / 2)]
  rw [integral_gaussian 1]
  simp [mul_comm]

theorem d3 : deriv (deriv (deriv (fun x => Real.log (gaussianLaplace x)))) = fun _ => 0 := by
  have h0 : (fun x => Real.log (gaussianLaplace x))
      = fun x => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4 := by
    funext x
    rw [gl, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h1 : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x ^ 2 / 4) = fun x => x / 2 := by
    funext x
    have h := ((hasDerivAt_pow 2 x).div_const 4).const_add (Real.log (Real.sqrt Real.pi))
    rw [h.deriv]
    norm_num
    ring
  have h2 : deriv (fun x : ℝ => x / 2) = fun _ => 1 / 2 := by
    funext x
    exact ((hasDerivAt_id' x).div_const 2).deriv
  rw [h0, h1, h2]
  funext x
  simp

theorem iter (n : ℕ) : (Nat.iterate deriv n) (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp

end Mo204369

theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  refine ⟨Mo204369.gl, fun s => by rw [Mo204369.d3], fun n => ?_⟩
  rw [Mo204369.d3]
  exact Mo204369.iter n
