import OMAStatements.S_mo_407813

-- Problem: Explicit solution for a simple SDE?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_407813.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo407813

theorem tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 - (Real.tanh x)^2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have h2 : HasDerivAt Real.tanh
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => Real.tanh_eq_sinh_div_cosh y)
  refine h2.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

end Mo407813

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  refine ⟨Mo407813.tanh_deriv x, ?_⟩
  have h := ((Mo407813.tanh_deriv x).pow 2).const_sub 1
  have h2 : HasDerivAt (fun y : ℝ => 1 - (Real.tanh y)^2)
      (-(((2:ℕ):ℝ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2))) x := h
  refine h2.congr_deriv ?_
  norm_num
