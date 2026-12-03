import OMAStatements.S_mo_289993

-- Problem: Is there an explicit version of Morse Lemma used in stationary phase method?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_289993.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS289993

theorem deriv_cubic (a z : ℝ) :
    HasDerivAt (fun z : ℝ => z^2-a*z^3) (2*z-3*a*z^2) z := by
  have h : HasDerivAt (fun z : ℝ => z^2-a*z^3)
      (((2 : ℕ) : ℝ) * z^(2-1) - a * (((3 : ℕ) : ℝ) * z^(3-1))) z :=
    (hasDerivAt_pow 2 z).sub ((hasDerivAt_pow 3 z).const_mul a)
  refine h.congr_deriv ?_
  norm_num
  ring

theorem deriv_quad (a z : ℝ) :
    HasDerivAt (fun z : ℝ => 2*z-3*a*z^2) (2-3*a*(2*z)) z := by
  have h : HasDerivAt (fun z : ℝ => 2*z-3*a*z^2)
      (2 * 1 - 3*a * (((2 : ℕ) : ℝ) * z^(2-1))) z :=
    ((hasDerivAt_id' z).const_mul 2).sub ((hasDerivAt_pow 2 z).const_mul (3*a))
  refine h.congr_deriv ?_
  norm_num

end LTS289993

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  have hne : ε ≠ 0 := hε.ne'
  refine ⟨4/(3*ε), ε/2, by positivity, by linarith, ?_, ?_, ?_⟩
  · exact (LTS289993.deriv_cubic _ 0).congr_deriv (by norm_num)
  · refine (LTS289993.deriv_cubic _ (ε/2)).congr_deriv ?_
    field_simp
    ring
  · exact (LTS289993.deriv_quad _ 0).congr_deriv (by norm_num)
