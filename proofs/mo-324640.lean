import OMAStatements.S_mo_324640

-- Problem: mo-324640
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_324640.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO324640

open OMA.S_mo_324640 MvPolynomial

variable {K : Type*} [Field K] [CharZero K]

theorem explicit_eq_minors (a b c d e x y : K) :
    explicitH a b c d e x y = 48 * gM (minorMatrix (cat a b c d e)) x y := by
  simp only [explicitH, gM, Fin.sum_univ_three, minorMatrix, Matrix.of_apply,
    Matrix.det_fin_two, Matrix.submatrix_apply]
  change _ = 48 * (
    ((c / 6 * e - d / 4 * (d / 4)) * y ^ 4 * x ^ 0 +
      (b / 4 * e - d / 4 * (c / 6)) * y ^ 3 * x ^ 1 +
      (b / 4 * (d / 4) - c / 6 * (c / 6)) * y ^ 2 * x ^ 2) +
    ((b / 4 * e - c / 6 * (d / 4)) * y ^ 3 * x ^ 1 +
      (a * e - c / 6 * (c / 6)) * y ^ 2 * x ^ 2 +
      (a * (d / 4) - b / 4 * (c / 6)) * y ^ 1 * x ^ 3) +
    ((b / 4 * (d / 4) - c / 6 * (c / 6)) * y ^ 2 * x ^ 2 +
      (a * (d / 4) - c / 6 * (b / 4)) * y ^ 1 * x ^ 3 +
      (a * (c / 6) - b / 4 * (b / 4)) * y ^ 0 * x ^ 4))
  field_simp
  ring

theorem hessian_eq_explicit (a b c d e x y : K) :
    (1 / 3 : K) * eval ![x, y] (hessDet (quartic a b c d e)) =
      explicitH a b c d e x y := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 := h01.symm
  simp [explicitH, hessDet, quartic, pow_succ, Derivation.leibniz, smul_eq_mul,
    MvPolynomial.pderiv_X, h01, h10]
  field_simp
  ring

end MO324640

theorem OMA.solution : type_of% @OMA.S_mo_324640.main := by
  intro K _ _ a b c d e x y
  have h := MO324640.explicit_eq_minors a b c d e x y
  exact ⟨h, (MO324640.hessian_eq_explicit a b c d e x y).trans h⟩
