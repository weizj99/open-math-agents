import OMAStatements.S_mo_296708

-- Problem: Quick computation of a certain exponential sum
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_296708.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo296708

open OMA.S_mo_296708 ArithmeticFunction

lemma exp_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) *
        (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma cont (X : ℕ) : Continuous (fun t : ℝ => ‖expSum X t‖) := by
  unfold expSum
  fun_prop

lemma lip (X : ℕ) (s t : ℝ) :
    |‖expSum X t‖ - ‖expSum X s‖| ≤ slopeBound X * |t - s| := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  unfold expSum slopeBound
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro n _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc |vonMangoldt n|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (vonMangoldt n))
  refine (exp_sub_le _ _).trans ?_
  have h : 2 * Real.pi * n * t - 2 * Real.pi * n * s = 2 * Real.pi * n * (t - s) := by ring
  rw [h, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * Real.pi * n by positivity)]

theorem part1 (X N : ℕ) [NeZero N] (j : ℕ) :
    ZMod.dft (coefficients X N) (-(j : ZMod N)) = expSum X ((j : ℝ) / N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [ZMod.dft_apply]
  unfold coefficients expSum
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [mul_comm]
  congr 1
  have h : -((n : ZMod N) * -(j : ZMod N)) = (((n * j : ℕ) : ℤ) : ZMod N) := by
    push_cast
    ring
  rw [h, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  field_simp

theorem part2 (X N : ℕ) [NeZero N] :
    |(∫ t in (0 : ℝ)..1, ‖expSum X t‖) -
       (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / N)‖) / N| ≤ slopeBound X / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : Continuous (fun t : ℝ => ‖expSum X t‖) := cont X
  have hL : 0 ≤ slopeBound X := Finset.sum_nonneg fun n _ => by positivity
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
    (f := fun t : ℝ => ‖expSum X t‖) (a := fun k : ℕ => (k : ℝ) / N) (n := N)
    (fun k _ => hc.intervalIntegrable _ _)
  simp only [Nat.cast_zero, zero_div] at h1
  rw [div_self hN.ne'] at h1
  rw [← h1, Finset.sum_div, ← Finset.sum_sub_distrib]
  have key : ∀ j ∈ Finset.range N,
      |(∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), ‖expSum X t‖) -
        ‖expSum X ((j : ℝ) / N)‖ / N| ≤ slopeBound X / N / N := by
    intro j _
    have hba : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by
      push_cast
      ring
    have hle : (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := by
      have : (0 : ℝ) < 1 / N := by positivity
      linarith
    have e : (∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N), ‖expSum X t‖) -
        ‖expSum X ((j : ℝ) / N)‖ / N =
        ∫ t in ((j : ℝ) / N)..(((j + 1 : ℕ) : ℝ) / N),
          (‖expSum X t‖ - ‖expSum X ((j : ℝ) / N)‖) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, hba, smul_eq_mul]
      ring
    rw [e]
    have hb : ∀ x ∈ Set.uIoc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N),
        ‖‖expSum X x‖ - ‖expSum X ((j : ℝ) / N)‖‖ ≤ slopeBound X / N := by
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      rw [Real.norm_eq_abs]
      refine (lip X _ _).trans ?_
      rw [div_eq_mul_one_div (slopeBound X)]
      refine mul_le_mul_of_nonneg_left ?_ hL
      rw [abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [hba, abs_of_pos (by positivity), Real.norm_eq_abs] at h2
    refine h2.trans (le_of_eq ?_)
    ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end Mo296708

theorem OMA.solution : type_of% @OMA.S_mo_296708.main := by
  intro X N _
  exact ⟨fun j => Mo296708.part1 X N j, Mo296708.part2 X N⟩
