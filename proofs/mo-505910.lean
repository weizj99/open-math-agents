import OMAStatements.S_mo_505910

-- Problem: Jacobian ideal of an ideal
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_505910.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

namespace JacobianExample

open MvPowerSeries OMA.S_mo_505910

theorem minor_a : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  have h10 : pderiv ℂ (1 : Fin 2) (X 0 : R) = 0 := pderiv_X_of_ne (by decide)
  have h01 : pderiv ℂ (0 : Fin 2) (X 1 : R) = 0 := pderiv_X_of_ne (by decide)
  unfold minor x y
  simp only [Derivation.leibniz_pow, pderiv_X_self, h10, h01, smul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

theorem minor_b : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  have h10 : pderiv ℂ (1 : Fin 2) (X 0 : R) = 0 := pderiv_X_of_ne (by decide)
  have h01 : pderiv ℂ (0 : Fin 2) (X 1 : R) = 0 := pderiv_X_of_ne (by decide)
  unfold minor x y
  simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, h10, h01, smul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

theorem minor_c : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  have h10 : pderiv ℂ (1 : Fin 2) (X 0 : R) = 0 := pderiv_X_of_ne (by decide)
  have h01 : pderiv ℂ (0 : Fin 2) (X 1 : R) = 0 := pderiv_X_of_ne (by decide)
  unfold minor x y
  simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self, h10, h01, smul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

theorem jac_two : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  unfold Jac
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro p ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [minor_a]
    exact Ideal.subset_span rfl
  · rw [Ideal.span_le]
    rintro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact Ideal.subset_span ⟨0, 1, by decide, by simpa using minor_a.symm⟩

theorem jac_three : Jac ![x ^ 2, y ^ 2, x * y ^ 2] =
    Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  unfold Jac
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro p ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij
    · have : minor ((![x ^ 2, y ^ 2, x * y ^ 2] : Fin 3 → R) 0)
          ((![x ^ 2, y ^ 2, x * y ^ 2] : Fin 3 → R) 1) = 4 * x * y := minor_a
      exact Ideal.subset_span (by rw [Set.mem_insert_iff]; exact Or.inl this)
    · have : minor ((![x ^ 2, y ^ 2, x * y ^ 2] : Fin 3 → R) 0)
          ((![x ^ 2, y ^ 2, x * y ^ 2] : Fin 3 → R) 2) = 4 * x ^ 2 * y := minor_b
      exact Ideal.subset_span (by
        rw [Set.mem_insert_iff, Set.mem_insert_iff]; exact Or.inr (Or.inl this))
    · have : minor ((![x ^ 2, y ^ 2, x * y ^ 2] : Fin 3 → R) 1)
          ((![x ^ 2, y ^ 2, x * y ^ 2] : Fin 3 → R) 2) = -2 * y ^ 3 := minor_c
      exact Ideal.subset_span (by
        rw [Set.mem_insert_iff, Set.mem_insert_iff]; exact Or.inr (Or.inr this))
  · rw [Ideal.span_le]
    rintro p hp
    rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact Ideal.subset_span ⟨0, 1, by decide, minor_a.symm⟩
    · exact Ideal.subset_span ⟨0, 2, by decide, minor_b.symm⟩
    · exact Ideal.subset_span ⟨1, 2, by decide, minor_c.symm⟩

theorem not_mem : (-2 * y ^ 3 : R) ∉ Ideal.span {4 * x * y} := by
  intro h
  rw [Ideal.mem_span_singleton] at h
  have hx : (X 0 : R) ∣ -2 * y ^ 3 := dvd_trans ⟨4 * y, by unfold x; ring⟩ h
  rw [X_dvd_iff] at hx
  have h0 := hx (Finsupp.single 1 3) (by simp)
  have e : (-2 : R) = C (-2 : ℂ) := by rw [map_neg, map_ofNat]
  unfold y at h0
  rw [e, coeff_C_mul, coeff_X_pow] at h0
  simp at h0

end JacobianExample

open OMA.S_mo_505910 in
theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, JacobianExample.jac_two, JacobianExample.jac_three, ?_⟩
  · apply le_antisymm
    · exact Ideal.span_mono (by intro a ha; simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha ⊢; tauto)
    · rw [Ideal.span_le]
      rintro p hp
      rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [JacobianExample.jac_two, JacobianExample.jac_three]
    refine lt_of_le_of_ne (Ideal.span_mono (by simp)) ?_
    intro h
    apply JacobianExample.not_mem
    rw [h]
    exact Ideal.subset_span (by simp)
