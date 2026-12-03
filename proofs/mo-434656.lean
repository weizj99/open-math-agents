import OMAStatements.S_mo_434656

-- Problem: Is this FFT algorithm known?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_434656.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

namespace FoldAux

open Polynomial

theorem coprime_folds (n : ℕ) (s : ℂ) (hs : s ≠ 0) :
    IsCoprime (X ^ n + C s : ℂ[X]) (X ^ n - C s) := by
  have h0 : (s + s) ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hs
  have h2s : (C ((s + s)⁻¹) : ℂ[X]) * (C s + C s) = 1 := by
    rw [← C_add, ← C_mul, inv_mul_cancel₀ h0, C_1]
  refine ⟨C ((s + s)⁻¹), -C ((s + s)⁻¹), ?_⟩
  linear_combination h2s

theorem fold_prod (n : ℕ) (s : ℂ) :
    (X ^ n + C s : ℂ[X]) * (X ^ n - C s) = X ^ (2 * n) - C (s ^ 2) := by
  rw [C_pow]
  ring

end FoldAux

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_434656.main := by
  intro n s hn hs P Q h1 h2
  have hA : (X ^ n + C s : ℂ[X]).Monic := monic_X_pow_add_C s hn.ne'
  have hB : (X ^ n - C s : ℂ[X]).Monic := monic_X_pow_sub_C s hn.ne'
  have hM : (X ^ (2 * n) - C (s ^ 2) : ℂ[X]).Monic :=
    monic_X_pow_sub_C (s ^ 2) (by omega)
  have d1 : (X ^ n + C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd hA, sub_modByMonic, h1, sub_self]
  have d2 : (X ^ n - C s : ℂ[X]) ∣ P - Q := by
    rw [← modByMonic_eq_zero_iff_dvd hB, sub_modByMonic, h2, sub_self]
  have d := (FoldAux.coprime_folds n s hs).mul_dvd d1 d2
  rw [FoldAux.fold_prod] at d
  have h := (modByMonic_eq_zero_iff_dvd hM).2 d
  rw [sub_modByMonic] at h
  exact sub_eq_zero.1 h
