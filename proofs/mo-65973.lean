import OMAStatements.S_mo_65973

-- Problem: Confidence intervals for binomial proportion
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_65973.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo65973

open MeasureTheory Set

lemma sqrt10_lt : Real.sqrt 10 < 3.2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- For `n = 1`, `k = 1`, `z = 3` the lower endpoint is `(10 - 3 √10) / 20 > 1/50`. -/
lemma lower_one : (1 : ℝ) / 50 < OMA.S_mo_65973.wilsonCCLower 1 1 3 := by
  unfold OMA.S_mo_65973.wilsonCCLower
  rw [if_neg one_ne_zero]
  dsimp only
  apply lt_max_of_lt_right
  have e : (3 : ℝ) ^ 2 - 2 - 1 / ((1 : ℕ) : ℝ) +
      4 * (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) *
        (((1 : ℕ) : ℝ) * (1 - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) + 1) = 10 := by
    norm_num
  rw [e, lt_div_iff₀ (by norm_num)]
  have h := sqrt10_lt
  norm_num
  linarith

/-- The coverage at `n = 1`, `z = 3`, `p = 1/50` is at most `P(k = 0) = 49/50`. -/
lemma coverage_le : OMA.S_mo_65973.wilsonCCCoverage 1 3 (1 / 50) ≤ 49 / 50 := by
  unfold OMA.S_mo_65973.wilsonCCCoverage
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := {0}) ?_ ?_) ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hk2, hk1, -⟩ := hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simp
    · exact absurd hk1 (not_le.mpr lower_one)
  · intro i _ _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (pow_nonneg (by norm_num) _)
  · rw [Finset.sum_singleton]
    norm_num

lemma hasDeriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => -(1 / 3) * Real.exp (-(1 / 2) * x ^ 2))
      (1 / 3 * (x * Real.exp (-(1 / 2) * x ^ 2))) x := by
  have h1 := (hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))
  have h2 := (h1.exp).const_mul (-(1 / 3 : ℝ))
  have e : (1 / 3 * (x * Real.exp (-(1 / 2) * x ^ 2)) : ℝ) =
      -(1 / 3) * (Real.exp (-(1 / 2) * x ^ 2) * (-(1 / 2) * (((2 : ℕ) : ℝ) * x ^ (2 - 1)))) := by
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    rw [h21, pow_one]
    push_cast
    ring
  rw [e]
  exact h2

lemma tendsto_F :
    Filter.Tendsto (fun x : ℝ => -(1 / 3) * Real.exp (-(1 / 2) * x ^ 2))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => -(1 / 2) * x ^ 2) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by norm_num)
      (Filter.tendsto_pow_atTop two_ne_zero)
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / 3 : ℝ))
  simpa using h2

/-- Tail bound: `∫_3^∞ exp(-t²/2) dt ≤ exp(-9/2)/3`. -/
lemma tail_le :
    ∫ x in Ioi (3 : ℝ), Real.exp (-(1 / 2) * x ^ 2) ≤ Real.exp (-(9 / 2)) / 3 := by
  have hint1 : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) (Ioi 3) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ => 1 / 3 * (x * Real.exp (-(1 / 2) * x ^ 2))) (Ioi 3) :=
    ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 / 3)).integrableOn
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (3 : ℝ))
    (fun x _ => hasDeriv x) hint2 tendsto_F
  have hmono : ∫ x in Ioi (3 : ℝ), Real.exp (-(1 / 2) * x ^ 2) ≤
      ∫ x in Ioi (3 : ℝ), 1 / 3 * (x * Real.exp (-(1 / 2) * x ^ 2)) := by
    apply setIntegral_mono_on hint1 hint2 measurableSet_Ioi
    intro x hx
    have hx3 : (3 : ℝ) < x := hx
    have hpos := Real.exp_pos (-(1 / 2) * x ^ 2)
    nlinarith
  rw [hF] at hmono
  have e : (0 : ℝ) - -(1 / 3) * Real.exp (-(1 / 2) * 3 ^ 2) = Real.exp (-(9 / 2)) / 3 := by
    have : (-(1 / 2) * 3 ^ 2 : ℝ) = -(9 / 2) := by norm_num
    rw [this]; ring
  rw [e] at hmono
  exact hmono

/-- `∫_{-3}^{3} exp(-t²/2) dt = √(2π) - 2 ∫_3^∞ exp(-t²/2) dt`. -/
lemma central_eq :
    ∫ x in (-3 : ℝ)..3, Real.exp (-(1 / 2) * x ^ 2) =
      Real.sqrt (2 * Real.pi) - 2 * ∫ x in Ioi (3 : ℝ), Real.exp (-(1 / 2) * x ^ 2) := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) := by fun_prop
  have hint : Integrable (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hhalf := integral_gaussian_Ioi (1 / 2 : ℝ)
  have hpi : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  rw [hpi] at hhalf
  have hsplit := intervalIntegral.integral_interval_add_Ioi
    (f := fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) (a := 0) (b := 3)
    hint.integrableOn hint.integrableOn
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (f := fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) (μ := volume) (a := -3) (b := 0) (c := 3)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hsymm := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 3)
    (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2))
  simp only [neg_sq, neg_zero] at hsymm
  linarith

lemma exp_small : Real.exp (-(9 / 2)) < 3 / 50 := by
  have h1 : Real.exp (-(9 / 2)) ≤ Real.exp (((4 : ℕ) : ℝ) * (-1)) :=
    Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_nat_mul] at h1
  have h2 : Real.exp (-1) < 0.37 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have h3 : Real.exp (-1) ^ 4 ≤ (0.37 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_nonneg _) h2.le 4
  have h4 : (0.37 : ℝ) ^ 4 < 3 / 50 := by norm_num
  linarith

/-- The nominal level `2 Φ(3) - 1` exceeds `49/50`. -/
lemma nominal_gt : (49 : ℝ) / 50 < OMA.S_mo_65973.nominalConfidence 3 := by
  unfold OMA.S_mo_65973.nominalConfidence
  have hfun : (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)) =
      fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * t ^ 2) := by
    funext t
    congr 2
    ring
  rw [hfun, intervalIntegral.integral_const_mul, central_eq]
  have hs : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have hs0 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := by linarith
  rw [← div_eq_inv_mul, lt_div_iff₀ hs0]
  have ht := tail_le
  have he := exp_small
  linarith

end Mo65973

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65973.main) := by
  intro h
  have h1 := h 1 le_rfl 3 (by norm_num) (1 / 50) (by norm_num) (by norm_num)
  have h2 := Mo65973.coverage_le
  have h3 := Mo65973.nominal_gt
  linarith
