import OMAStatements.S_mo_309609

-- Problem: Cohen structure theorem with explicit equations
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_309609.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace PowerSeriesSqrt

open Finset

variable {k : Type} [Field k]

/-- Coefficients of the square root with constant term `1` of the series with coefficients `w`. -/
noncomputable def sq (w : ℕ → k) : ℕ → k
  | n => if n = 0 then 1 else
      (w n - ∑ i : Fin n, if h : (i : ℕ) = 0 then 0 else sq w i * sq w (n - i)) / 2
  decreasing_by
    · exact i.isLt
    · have := i.isLt
      omega

theorem sq_zero (w : ℕ → k) : sq w 0 = 1 := by
  rw [sq]; simp

theorem sq_pos (w : ℕ → k) (n : ℕ) (hn : n ≠ 0) :
    sq w n = (w n - ∑ i ∈ range n, if i = 0 then 0 else sq w i * sq w (n - i)) / 2 := by
  rw [sq, if_neg hn]
  simp only [dite_eq_ite]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = 0 then 0 else sq w i * sq w (n - i)) n]

theorem sq_mul (w : ℕ → k) (h2 : (2 : k) ≠ 0) (hw : w 0 = 1) (n : ℕ) :
    ∑ p ∈ antidiagonal n, sq w p.1 * sq w p.2 = w n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => sq w i * sq w j) n]
  have h0 := sq_zero w
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0, hw]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hS : ∑ i ∈ range (m + 1), sq w i * sq w (m + 1 - i) = sq w (m + 1) +
        ∑ i ∈ range (m + 1), (if i = 0 then 0 else sq w i * sq w (m + 1 - i)) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ' _ m]
      simp [h0]
      ring
    have hp := sq_pos w (m + 1) (by omega)
    rw [Finset.sum_range_succ, hS, Nat.sub_self, h0, mul_one]
    have : 2 * sq w (m + 1) = w (m + 1) -
        ∑ i ∈ range (m + 1), (if i = 0 then 0 else sq w i * sq w (m + 1 - i)) := by
      rw [hp]; field_simp
    linear_combination this

end PowerSeriesSqrt

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  refine ⟨PowerSeries.mk (PowerSeriesSqrt.sq
    (fun n => (PowerSeries.constantCoeff u)⁻¹ * PowerSeries.coeff n u)), ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeriesSqrt.sq_zero]
  · ext n
    rw [pow_two, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    rw [PowerSeriesSqrt.sq_mul _ h2 (by
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact inv_mul_cancel₀ hu) n]
    field_simp
