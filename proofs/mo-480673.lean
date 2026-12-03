import OMAStatements.S_mo_480673

-- Problem: What is the Hausdorff dimension of the set on which this exponential sum is bounded?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_480673.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Mo480673

open Real

theorem cosint (n m : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * π * ((2 : ℝ) ^ n - 2 ^ m) * x)
      = if n = m then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have h2 : (2 : ℝ) ^ n ≠ 2 ^ m := by
      intro h'
      have h3 : (2 : ℕ) ^ n = 2 ^ m := by exact_mod_cast h'
      exact h (Nat.pow_right_injective le_rfl h3)
    have hc : 2 * π * ((2 : ℝ) ^ n - 2 ^ m) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (sub_ne_zero.mpr h2)
    have hs : Real.sin (2 * π * ((2 : ℝ) ^ n - 2 ^ m) * 1) = 0 := by
      rw [Real.sin_eq_zero_iff]
      exact ⟨2 * ((2 : ℤ) ^ n - 2 ^ m), by push_cast; ring⟩
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    rw [mul_one] at hs
    simp [hs]

theorem pt (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range (N + 1),
        Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))‖ ^ 2
      = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          Real.cos (2 * π * ((2 : ℝ) ^ n - 2 ^ m) * x) := by
  have h : ∀ n : ℕ, Complex.exp (2 * π * Complex.I * (((2 : ℝ) ^ n * x : ℝ) : ℂ))
      = Complex.exp (((2 * π * 2 ^ n * x : ℝ) : ℂ) * Complex.I) := by
    intro n; congr 1; push_cast; ring
  have hc : ∀ n m : ℕ, Real.cos (2 * π * ((2 : ℝ) ^ n - 2 ^ m) * x)
      = Real.cos (2 * π * 2 ^ n * x) * Real.cos (2 * π * 2 ^ m * x)
        + Real.sin (2 * π * 2 ^ n * x) * Real.sin (2 * π * 2 ^ m * x) := by
    intro n m; rw [← Real.cos_sub]; congr 1; ring
  simp only [h, hc]
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Finset.sum_add_distrib, ← Finset.sum_mul_sum]

end Mo480673

theorem OMA.solution : type_of% @OMA.S_mo_480673.main := by
  intro N
  simp only [Mo480673.pt]
  rw [intervalIntegral.integral_finsetSum]
  · have key : ∀ n ∈ Finset.range (N + 1),
        ∫ x in (0 : ℝ)..1, ∑ m ∈ Finset.range (N + 1),
          Real.cos (2 * Real.pi * ((2 : ℝ) ^ n - 2 ^ m) * x)
        = 1 := by
      intro n hn
      rw [intervalIntegral.integral_finsetSum]
      · simp only [Mo480673.cosint]
        rw [Finset.sum_ite_eq, if_pos hn]
      · intro m _
        exact (by fun_prop : Continuous fun x : ℝ =>
          Real.cos (2 * Real.pi * ((2 : ℝ) ^ n - 2 ^ m) * x)).intervalIntegrable _ _
    rw [Finset.sum_congr rfl key]
    simp
  · intro n _
    exact (by fun_prop : Continuous fun x : ℝ => ∑ m ∈ Finset.range (N + 1),
      Real.cos (2 * Real.pi * ((2 : ℝ) ^ n - 2 ^ m) * x)).intervalIntegrable _ _
