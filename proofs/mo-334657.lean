import OMAStatements.S_mo_334657

-- Problem: Is there an algorithm to compute a Belyi map for the Riemann surface?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_334657.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace BelyiCriticalValues

open Polynomial

theorem eval_P (c : ℂ) : (OMA.S_mo_334657.P).eval c = (c ^ 5 - c) ^ 4 := by
  simp [OMA.S_mo_334657.P]

theorem eval_dP (c : ℂ) :
    (derivative OMA.S_mo_334657.P).eval c = 4 * (c ^ 5 - c) ^ 3 * (5 * c ^ 4 - 1) := by
  simp [OMA.S_mo_334657.P, derivative_pow]

theorem value_at_quartic (c : ℂ) (h : 5 * c ^ 4 - 1 = 0) :
    (c ^ 5 - c) ^ 4 = 256 / 3125 := by
  have h4 : c ^ 4 = 1 / 5 := by
    have : 5 * c ^ 4 = 1 := by linear_combination h
    field_simp
    linear_combination this
  have e : (c ^ 5 - c) ^ 4 = c ^ 4 * (c ^ 4 - 1) ^ 4 := by ring
  rw [e, h4]
  norm_num

end BelyiCriticalValues

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_334657.main := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      rw [BelyiCriticalValues.eval_dP] at hc
      rw [BelyiCriticalValues.eval_P]
      rcases mul_eq_zero.mp hc with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · left
          have h0 : c ^ 5 - c = 0 := pow_eq_zero_iff (by norm_num) |>.mp h
          rw [h0]; norm_num
      · right
        exact BelyiCriticalValues.value_at_quartic c h
    · rintro (rfl | rfl)
      · refine ⟨0, ?_, ?_⟩
        · rw [BelyiCriticalValues.eval_dP]; norm_num
        · rw [BelyiCriticalValues.eval_P]; norm_num
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 5 : ℂ) (n := 4) (by norm_num)
        have h : 5 * c ^ 4 - 1 = 0 := by rw [hc]; norm_num
        refine ⟨c, ?_, ?_⟩
        · rw [BelyiCriticalValues.eval_dP, h]; ring
        · rw [BelyiCriticalValues.eval_P]
          exact BelyiCriticalValues.value_at_quartic c h
  · intro x hx
    rw [BelyiCriticalValues.eval_P]
    have : x ^ 5 - x = 1 := by linear_combination hx
    rw [this]; norm_num
