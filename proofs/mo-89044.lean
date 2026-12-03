import OMAStatements.S_mo_89044

-- Problem: Integrability of ground state solution for elliptic equation
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_89044.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo89044

lemma deriv_u (c : ℝ) :
    deriv (fun x : ℝ => c / Real.cosh x) =
      fun x => (0 * Real.cosh x - c * Real.sinh x) / Real.cosh x ^ 2 := by
  funext x
  exact ((hasDerivAt_const x c).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').deriv

lemma deriv2_u (c : ℝ) : deriv (deriv (fun x : ℝ => c / Real.cosh x)) 0 = -c := by
  rw [deriv_u]
  have h1 : HasDerivAt (fun x : ℝ => 0 * Real.cosh x - c * Real.sinh x)
      (0 * Real.sinh 0 - c * Real.cosh 0) 0 :=
    ((Real.hasDerivAt_cosh 0).const_mul 0).sub ((Real.hasDerivAt_sinh 0).const_mul c)
  have h2 := (Real.hasDerivAt_cosh 0).pow 2
  have h3 := h1.div h2 (by simp)
  have h4 : HasDerivAt (fun x : ℝ => (0 * Real.cosh x - c * Real.sinh x) / Real.cosh x ^ 2)
      (-c) 0 :=
    h3.congr_deriv (by norm_num [Real.cosh_zero, Real.sinh_zero])
  exact h4.deriv

end Mo89044

theorem OMA.solution : type_of% @OMA.S_mo_89044.main := by
  intro u
  have hu0 : u 0 = 1 / Real.sqrt 2 := by simp [u]
  have hd : deriv (deriv u) 0 = -(1 / Real.sqrt 2) := Mo89044.deriv2_u _
  rw [hd, hu0]
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hc : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hc2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc3 : (1 / Real.sqrt 2) ^ 3 = (1 / Real.sqrt 2) / 2 := by
    rw [pow_succ, hc2]; ring
  intro h
  rw [hc3] at h
  linarith
