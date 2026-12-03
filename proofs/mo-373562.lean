import OMAStatements.S_mo_373562

-- Problem: Question regarding proof of Mertens' estimates in Montgomery-Vaughan's "Multiplicative number theory"
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_373562.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set

namespace Mo373562

/-- The general term of the Dirichlet series. -/
noncomputable def term (δ : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + δ) * Real.log n)

lemma term_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ term δ n := by
  unfold term
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.log_natCast_nonneg n))

lemma term_le (δ : ℝ) (n : ℕ) : term δ n ≤ 1 / (n : ℝ) ^ (1 + δ) := by
  unfold term
  rcases Nat.lt_or_ge n 2 with h | h
  · have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
      interval_cases n <;> simp
    rw [h0, zero_div]
    exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · have hn : (1 : ℝ) < n := by exact_mod_cast h
    have hL : 0 < Real.log n := Real.log_pos hn
    have ha : 0 < (n : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos (by linarith) _
    have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
      ArithmeticFunction.vonMangoldt_le_log
    rw [div_le_div_iff₀ (mul_pos ha hL) ha]
    nlinarith [mul_le_mul_of_nonneg_right hΛ ha.le]

lemma term_summable {δ : ℝ} (hδ : 0 < δ) : Summable (term δ) :=
  Summable.of_nonneg_of_le (term_nonneg δ) (term_le δ)
    (Real.summable_one_div_nat_rpow.mpr (by linarith))

/-- First identity: Abel summation by exchanging sum and integral. -/
lemma part1 (δ : ℝ) (hδ : 0 < δ) :
    δ * (∫ x in Set.Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, OMA.S_mo_373562.coefficient n) * x ^ (-(δ + 1))) =
      ∑' n : ℕ, term δ n := by
  set c := OMA.S_mo_373562.coefficient with hc
  set F : ℕ → ℝ → ℝ :=
    fun n x => c n * (Set.Ici (n : ℝ)).indicator (fun x => x ^ (-(δ + 1))) x with hF
  have hc0 : c 0 = 0 := by simp [hc, OMA.S_mo_373562.coefficient]
  have hcnn : ∀ n, 0 ≤ c n := by
    intro n
    simp only [hc, OMA.S_mo_373562.coefficient]
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  have hFnn : ∀ n x, 0 ≤ F n x := by
    intro n x
    refine mul_nonneg (hcnn n) (Set.indicator_nonneg (fun y hy => ?_) x)
    exact Real.rpow_nonneg ((Nat.cast_nonneg n).trans hy) _
  have hint : ∀ n, ∫ x in Ioi (1 : ℝ), F n x = term δ n / δ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, hc0, term]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      simp only [hF]
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ici]
      have hae : (Ioi (1 : ℝ) ∩ Ici (n : ℝ) : Set ℝ) =ᵐ[volume] Ioi (n : ℝ) := by
        have h1 : (Ioi (1 : ℝ) ∩ Ici (n : ℝ) : Set ℝ) =ᵐ[volume]
            (Ioi (1 : ℝ) ∩ Ioi (n : ℝ) : Set ℝ) :=
          ae_eq_set_inter (ae_eq_refl _) Ioi_ae_eq_Ici.symm
        rwa [Set.Ioi_inter_Ioi, max_eq_right hn1] at h1
      rw [setIntegral_congr_set hae, integral_Ioi_rpow_of_lt (by linarith) hn0]
      have e1 : -(δ + 1) + 1 = -δ := by ring
      have hpow : (n : ℝ) ^ (1 + δ) = n * (n : ℝ) ^ δ := by
        rw [Real.rpow_add hn0, Real.rpow_one]
      have hpos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn0 _
      simp only [hc, OMA.S_mo_373562.coefficient, term]
      rw [e1, Real.rpow_neg hn0.le, hpow, div_mul_eq_div_div_swap,
        div_mul_eq_div_div_swap _ ((n : ℝ) * (n : ℝ) ^ δ)]
      generalize ArithmeticFunction.vonMangoldt n / Real.log n = L
      field_simp
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioi (1 : ℝ))) := by
    intro n
    have h1 : IntegrableOn (fun x : ℝ => x ^ (-(δ + 1))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    exact (h1.indicator measurableSet_Ici).const_mul (c n)
  have hnorm : ∀ n, ∫ x in Ioi (1 : ℝ), ‖F n x‖ = term δ n / δ := by
    intro n
    rw [← hint n]
    exact setIntegral_congr_fun measurableSet_Ioi
      (fun x _ => Real.norm_of_nonneg (hFnn n x))
  have hsum : Summable fun n => ∫ x in Ioi (1 : ℝ), ‖F n x‖ := by
    simp only [hnorm]
    exact (term_summable hδ).div_const δ
  have hHS := hasSum_integral_of_summable_integral_norm hFint hsum
  have hpt : ∫ x in Set.Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n) * x ^ (-(δ + 1)) =
      ∫ x in Set.Ioi (1 : ℝ), ∑' n, F n x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) ≤ x := by
      have : (1 : ℝ) < x := hx
      linarith
    show (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n) * x ^ (-(δ + 1)) = ∑' n, F n x
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊), Finset.sum_mul]
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (Finset.mem_Icc.mp hn).2
      simp only [hF]
      rw [Set.indicator_of_mem (show x ∈ Ici (n : ℝ) from hnx)]
    · intro n hn
      simp only [hF]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [hc0, zero_mul]
      · have hlt : ⌊x⌋₊ < n := by
          by_contra hcon
          exact hn (Finset.mem_Icc.mpr ⟨hpos, not_lt.mp hcon⟩)
        have hxn : x < n := (Nat.floor_lt hx0).mp hlt
        rw [Set.indicator_of_notMem (show x ∉ Ici (n : ℝ) from not_le.mpr hxn), mul_zero]
  rw [hpt, ← hHS.tsum_eq]
  simp only [hint]
  rw [tsum_div_const, mul_div_cancel₀ _ hδ.ne']

/-- The term at a prime power. -/
lemma term_prime_pow (δ : ℝ) (p : Nat.Primes) (k : ℕ) :
    term δ ((p : ℕ) ^ (k + 1)) = (((p : ℕ) : ℝ) ^ (-(1 + δ))) ^ (k + 1) / ((k : ℝ) + 1) := by
  have hp : (p : ℕ).Prime := p.prop
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
  have hL : 0 < Real.log (p : ℕ) := Real.log_pos hp1
  have ha : 0 < ((p : ℕ) : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hp0 _
  unfold term
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow,
    ← Real.rpow_pow_comm hp0.le, Real.rpow_neg hp0.le, inv_pow]
  push_cast
  field_simp

lemma tsum_term_eq (δ : ℝ) (hδ : 0 < δ) :
    ∑' n : ℕ, term δ n =
      ∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-(1 + δ))) := by
  have hsupp : Function.support (term δ) ⊆ {n | IsPrimePow n} := by
    intro n hn
    have h1 : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0
      apply hn
      simp [term, h0]
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h1
  rw [tsum_eq_tsum_primes_of_support_subset_prime_powers (term_summable hδ) hsupp]
  refine tsum_congr (fun p => ?_)
  have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
  have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
  have hx0 : 0 < ((p : ℕ) : ℝ) ^ (-(1 + δ)) := Real.rpow_pos_of_pos hp0 _
  have hx1 : ((p : ℕ) : ℝ) ^ (-(1 + δ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have habs : |((p : ℕ) : ℝ) ^ (-(1 + δ))| < 1 := by
    rw [abs_of_pos hx0]
    exact hx1
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one habs).tsum_eq
  rw [← h]
  exact tsum_congr (fun k => term_prime_pow δ p k)

/-- Second identity: logarithm of the Euler product. -/
lemma part2 (δ : ℝ) (hδ : 0 < δ) :
    ∑' n : ℕ, term δ n = Real.log (riemannZeta ((1 + δ : ℝ) : ℂ)).re := by
  have hs : 1 < (((1 + δ : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    linarith
  have hE := riemannZeta_eulerProduct_exp_log hs
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(((1 + δ : ℝ)) : ℂ))) =
        ((-Real.log (1 - ((p : ℕ) : ℝ) ^ (-(1 + δ))) : ℝ) : ℂ) := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
    have hx1 : ((p : ℕ) : ℝ) ^ (-(1 + δ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg,
      Complex.ofReal_natCast]
  simp only [hterm] at hE
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_exp] at hE
  rw [tsum_term_eq δ hδ, ← hE, Complex.ofReal_re, Real.log_exp]

end Mo373562

theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  intro δ hδ
  exact ⟨Mo373562.part1 δ hδ, Mo373562.part2 δ hδ⟩
