import OMAStatements.S_mo_500727

-- Problem: Weighted blow-ups: graph closure vs. toric definition
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_500727.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS500727

open OMA.S_mo_500727

theorem wt_b {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (m : Fin n → ℤ) :
    wt w (fun j => (w i : ℤ) * m j - if j = i then wt w m else 0) = 0 := by
  have key : ∀ j : Fin n, (w j : ℤ) * ((w i : ℤ) * m j - if j = i then wt w m else 0)
      = (w i : ℤ) * ((w j : ℤ) * m j) - if j = i then (w i : ℤ) * wt w m else 0 := by
    intro j
    by_cases h : j = i
    · subst h
      simp only [if_true]
      ring
    · simp only [if_neg h]
      ring
  have h1 : wt w (fun j => (w i : ℤ) * m j - if j = i then wt w m else 0)
      = ∑ j, ((w i : ℤ) * ((w j : ℤ) * m j) - if j = i then (w i : ℤ) * wt w m else 0) := by
    unfold wt
    exact Finset.sum_congr rfl (fun j _ => key j)
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, if_true]
  unfold wt
  ring

theorem wt_smul {n : ℕ} (w : Fin n → ℕ) (k : ℕ) (m : Fin n → ℤ) :
    wt w (k • m) = (k : ℤ) * wt w m := by
  unfold wt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Pi.smul_apply, nsmul_eq_mul]
  ring

theorem wt_add {n : ℕ} (w : Fin n → ℕ) (a b : Fin n → ℤ) :
    wt w (a + b) = wt w a + wt w b := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Pi.add_apply]
  ring

theorem wt_nonneg {n : ℕ} (w : Fin n → ℕ) (a : Fin n → ℤ) (ha : ∀ j, 0 ≤ a j) :
    0 ≤ wt w a := by
  unfold wt
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (Int.natCast_nonneg _) (ha j))

theorem part1 (n : ℕ) (w : Fin n → ℕ) (hw : ∀ j, 0 < w j) (i : Fin n) (m : Fin n → ℤ) :
    m ∈ toricChart w i ↔ ∃ k : ℕ, 0 < k ∧ k • m ∈ graphChart w i := by
  simp only [toricChart, graphChart, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨w i, hw i, fun j => if j = i then wt w m else 0,
      fun j => (w i : ℤ) * m j - if j = i then wt w m else 0, ?_, ?_, ?_, wt_b w i m⟩
    · funext j
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply]
      ring
    · intro j
      by_cases h : j = i
      · simp only [if_pos h]
        exact h2
      · simp only [if_neg h]
        exact le_refl 0
    · intro j hj
      simp only [if_neg hj, sub_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (h1 j hj)
  · rintro ⟨k, hk, a, b, hab, ha, hb, hwb⟩
    have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
    constructor
    · intro j hj
      have h := congrFun hab j
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.add_apply] at h
      have h3 : 0 ≤ (k : ℤ) * m j := by
        rw [h]
        exact add_nonneg (ha j) (hb j hj)
      exact nonneg_of_mul_nonneg_right h3 hk'
    · have h := congrArg (wt w) hab
      rw [wt_smul, wt_add, hwb, add_zero] at h
      have h3 : 0 ≤ (k : ℤ) * wt w m := by
        rw [h]
        exact wt_nonneg w a ha
      exact nonneg_of_mul_nonneg_right h3 hk'

theorem part2 : graphChart (![2, 3] : Fin 2 → ℕ) 0 ≠ toricChart (![2, 3] : Fin 2 → ℕ) 0 := by
  intro h
  have hm : (![-1, 1] : Fin 2 → ℤ) ∈ toricChart (![2, 3] : Fin 2 → ℕ) 0 := by
    simp only [toricChart, Set.mem_setOf_eq]
    constructor
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp
    · simp [wt, Fin.sum_univ_two]
  rw [← h] at hm
  simp only [graphChart, Set.mem_setOf_eq] at hm
  obtain ⟨a, b, hab, ha, hb, hwb⟩ := hm
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  have a0 := ha 0
  have a1 := ha 1
  have b1 := hb 1 (by decide)
  simp [wt, Fin.sum_univ_two] at hwb h0 h1
  omega

end LTS500727

theorem OMA.solution : type_of% @OMA.S_mo_500727.main := by
  refine ⟨?_, ?_⟩
  · intro n _ w hw i m
    exact LTS500727.part1 n w hw i m
  · exact LTS500727.part2
