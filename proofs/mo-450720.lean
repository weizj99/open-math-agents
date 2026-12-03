import OMAStatements.S_mo_450720

-- Problem: Polar decomposition with respect to the nonstandard involution of quaternionic matrices?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_450720.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Algebra.Quaternion

namespace LTS450720

open Quaternion OMA.S_mo_450720

theorem phi_re (q : ℍ[ℝ]) : (φ q).re = q.re := rfl
theorem phi_imI (q : ℍ[ℝ]) : (φ q).imI = -q.imI := rfl
theorem phi_imJ (q : ℍ[ℝ]) : (φ q).imJ = q.imJ := rfl
theorem phi_imK (q : ℍ[ℝ]) : (φ q).imK = q.imK := rfl
theorem qi_re : (qi : ℍ[ℝ]).re = 0 := rfl
theorem qi_imI : (qi : ℍ[ℝ]).imI = 1 := rfl
theorem qi_imJ : (qi : ℍ[ℝ]).imJ = 0 := rfl
theorem qi_imK : (qi : ℍ[ℝ]).imK = 0 := rfl

theorem qi_inv : (qi : ℍ[ℝ])⁻¹ = -qi := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp [qi_re, qi_imI, qi_imJ, qi_imK]

end LTS450720

open Quaternion OMA.S_mo_450720 LTS450720 in
theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    ext <;> simp [phi_re, phi_imI, phi_imJ, phi_imK] <;> ring
  · intro r q
    ext <;> simp [phi_re, phi_imI, phi_imJ, phi_imK]
  · ext <;> simp [phi_re, phi_imI, phi_imJ, phi_imK]
  · intro p q
    ext <;> simp [phi_re, phi_imI, phi_imJ, phi_imK] <;> ring
  · intro q
    ext <;> simp [phi_re, phi_imI, phi_imJ, phi_imK]
  · intro q
    rw [qi_inv]
    ext <;> simp [phi_re, phi_imI, phi_imJ, phi_imK, qi_re, qi_imI, qi_imJ, qi_imK]
