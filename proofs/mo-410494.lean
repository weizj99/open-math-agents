import OMAStatements.S_mo_410494

-- Problem: Minimal surface enclosing two congruent balls
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_410494.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo410494

theorem aux (a u : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x : ℝ => a * Real.cosh (x / a)) (Real.sinh u) (a * u) := by
  have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) (a * u) :=
    (hasDerivAt_id (a * u)).div_const a
  have h2 := ((Real.hasDerivAt_cosh ((a * u) / a)).comp (a * u) h1).const_mul a
  have h3 : HasDerivAt (fun x : ℝ => a * Real.cosh (x / a))
      (a * (Real.sinh (a * u / a) * (1 / a))) (a * u) := h2
  have e : a * u / a = u := by field_simp
  rw [e] at h3
  refine h3.congr_deriv ?_
  field_simp

end Mo410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  have hs : Real.cosh u ^ 2 = Real.sinh u ^ 2 + 1 := Real.cosh_sq u
  have ha : 0 < 1 / (Real.cosh u) ^ 2 := by positivity
  have key : 1 / (Real.cosh u) ^ 2 * Real.cosh u = 1 / Real.cosh u := by field_simp
  have hr : 0 < 1 / (Real.cosh u) ^ 2 * Real.cosh u := by positivity
  show 0 < 1 / (Real.cosh u) ^ 2 ∧ 0 < 1 / (Real.cosh u) ^ 2 * Real.cosh u ∧
    (1 / (Real.cosh u) ^ 2 * Real.cosh u) ^ 2
      + (1 / (Real.cosh u) ^ 2 * Real.cosh u * Real.sinh u) ^ 2 = 1 ∧
    (1 / (Real.cosh u) ^ 2 * Real.cosh u * Real.sinh u)
      / (1 / (Real.cosh u) ^ 2 * Real.cosh u) = Real.sinh u ∧
    HasDerivAt (fun x : ℝ => 1 / (Real.cosh u) ^ 2 * Real.cosh (x / (1 / (Real.cosh u) ^ 2)))
      (Real.sinh u) (1 / (Real.cosh u) ^ 2 * u)
  refine ⟨ha, hr, ?_, ?_, Mo410494.aux _ u ha.ne'⟩
  · rw [key]
    rw [show (1 / Real.cosh u) ^ 2 + (1 / Real.cosh u * Real.sinh u) ^ 2
        = (Real.sinh u ^ 2 + 1) / Real.cosh u ^ 2 by ring, ← hs]
    exact div_self (by positivity)
  · exact mul_div_cancel_left₀ _ hr.ne'
