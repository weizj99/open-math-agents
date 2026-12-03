import OMAStatements.S_arxiv_2008_13149

-- Problem: On cohomology in symmetric tensor categories in prime characteristic
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2008_13149.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS2008

open Finset

/-- `c j w = ∑_{i ≤ j} w^i w^{-(j-i)}`, the coefficient of `z^j` in `1/((1-wz)(1-w⁻¹z))`. -/
noncomputable def c (j : ℕ) (w : ℂ) : ℂ := ∑ i ∈ range (j + 1), w ^ i * w⁻¹ ^ (j - i)

/-- `F q M e = ∑_{k<M} (q^(2k+1))^e`. -/
noncomputable def F (q : ℂ) (M : ℕ) (e : ℤ) : ℂ := ∑ k ∈ range M, (q ^ (2 * k + 1)) ^ e

lemma c_mul (j : ℕ) (w : ℂ) : c j w * (w - w⁻¹) = w ^ (j + 1) - w⁻¹ ^ (j + 1) := by
  unfold c
  have h := geom_sum₂_mul w w⁻¹ (j + 1)
  simpa using h

lemma term_eq (N : ℕ) (w z : ℂ) (hwN : w ^ N = -1) (hww : w - w⁻¹ ≠ 0)
    (h1 : 1 - w * z ≠ 0) (h2 : 1 - w⁻¹ * z ≠ 0) :
    (1 + z ^ N) / ((1 - w * z) * (1 - w⁻¹ * z)) = ∑ j ∈ range N, c j w * z ^ j := by
  have hA : (1 - w * z) * ∑ j ∈ range N, (w * z) ^ j = 1 + z ^ N := by
    rw [mul_neg_geom_sum, mul_pow, hwN]; ring
  have hB : (1 - w⁻¹ * z) * ∑ j ∈ range N, (w⁻¹ * z) ^ j = 1 + z ^ N := by
    rw [mul_neg_geom_sum, mul_pow, inv_pow, hwN]; norm_num
  have key : (∑ j ∈ range N, c j w * z ^ j) * (w - w⁻¹)
      = w * ∑ j ∈ range N, (w * z) ^ j - w⁻¹ * ∑ j ∈ range N, (w⁻¹ * z) ^ j := by
    rw [sum_mul, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_right_comm, c_mul]; ring
  rw [div_eq_iff (mul_ne_zero h1 h2)]
  apply mul_right_cancel₀ hww
  linear_combination (-((1 - w * z) * (1 - w⁻¹ * z))) * key
    - (w * (1 - w⁻¹ * z)) * hA + (w⁻¹ * (1 - w * z)) * hB

lemma term_zpow (w : ℂ) (hw : w ≠ 0) (i j : ℕ) (hij : i ≤ j) :
    w ^ i * w⁻¹ ^ (j - i) = w ^ (2 * (i : ℤ) - j) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hw]
  congr 1
  push_cast [Nat.cast_sub hij]
  ring

lemma F_mul (q : ℂ) (M : ℕ) (hq0 : q ≠ 0) (hq : q ^ (2 * M) = -1) (e : ℤ) :
    F q M e * (1 - q ^ (2 * e)) = q ^ e * (1 - (-1) ^ e) := by
  have h : ∀ k : ℕ, (q ^ (2 * k + 1)) ^ e = q ^ e * (q ^ (2 * e)) ^ k := by
    intro k
    rw [← zpow_natCast q (2 * k + 1), ← zpow_mul, ← zpow_natCast (q ^ (2 * e)) k, ← zpow_mul,
      ← zpow_add₀ hq0]
    congr 1
    push_cast
    ring
  have hM : (q ^ (2 * e)) ^ M = (-1) ^ e := by
    rw [← zpow_natCast (q ^ (2 * e)) M, ← zpow_mul,
      show 2 * e * (M : ℤ) = ((2 * M : ℕ) : ℤ) * e by push_cast; ring, zpow_mul, zpow_natCast, hq]
  unfold F
  rw [sum_congr rfl (fun k _ => h k), ← mul_sum, mul_assoc, geom_sum_mul_neg, hM]

lemma D_eq (q : ℂ) (M : ℕ) (hq0 : q ≠ 0) (hq : q ^ (2 * M) = -1)
    (hprim : ∀ e : ℤ, q ^ (2 * e) = 1 → ((2 * M : ℕ) : ℤ) ∣ e) (j : ℕ) (hj : j < 2 * M) :
    ∑ k ∈ range M, c j (q ^ (2 * k + 1)) = if Even j then (M : ℂ) else 0 := by
  have hD : ∑ k ∈ range M, c j (q ^ (2 * k + 1))
      = ∑ i ∈ range (j + 1), F q M (2 * (i : ℤ) - j) := by
    unfold c F
    rw [sum_comm]
    refine sum_congr rfl fun i hi => sum_congr rfl fun k _ => ?_
    exact term_zpow _ (pow_ne_zero _ hq0) i j (Nat.lt_succ_iff.mp (mem_range.mp hi))
  have hne : ∀ e : ℤ, e ≠ 0 → |e| < ((2 * M : ℕ) : ℤ) → 1 - q ^ (2 * e) ≠ 0 := by
    intro e he habs h0
    exact he (Int.eq_zero_of_abs_lt_dvd (hprim e (sub_eq_zero.mp h0).symm) habs)
  have hzero : ∀ e : ℤ, e ≠ 0 → |e| < ((2 * M : ℕ) : ℤ) → Even e → F q M e = 0 := by
    intro e he habs hev
    have h := F_mul q M hq0 hq e
    rw [hev.neg_one_zpow, sub_self, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (hne e he habs)
  have hneg : ∀ e : ℤ, |e| < ((2 * M : ℕ) : ℤ) → Odd e → F q M (-e) = -F q M e := by
    intro e habs hodd
    have he : e ≠ 0 := by
      rintro rfl
      simp at hodd
    have h1 := F_mul q M hq0 hq e
    have h2 := F_mul q M hq0 hq (-e)
    rw [hodd.neg.neg_one_zpow] at h2
    rw [hodd.neg_one_zpow] at h1
    have hu : q ^ e ≠ 0 := zpow_ne_zero _ hq0
    have huu : q ^ e * (q ^ e)⁻¹ = 1 := mul_inv_cancel₀ hu
    have e1 : q ^ (2 * e) = (q ^ e) ^ 2 := by
      rw [← zpow_natCast (q ^ e) 2, ← zpow_mul]; congr 1; push_cast; ring
    have e2 : q ^ (2 * -e) = ((q ^ e)⁻¹) ^ 2 := by
      rw [← zpow_neg, ← zpow_natCast (q ^ (-e)) 2, ← zpow_mul]; congr 1; push_cast; ring
    have e3 : q ^ (-e) = (q ^ e)⁻¹ := zpow_neg q e
    have hn := hne e he habs
    rw [e1] at h1 hn
    rw [e2, e3] at h2
    have h3 : (F q M (-e) + F q M e) * (1 - (q ^ e) ^ 2) = 0 := by
      linear_combination h1 - (q ^ e) ^ 2 * h2
        - (F q M (-e) * (q ^ e * (q ^ e)⁻¹ + 1) + 2 * q ^ e) * huu
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_right hn)
  rw [hD]
  by_cases hev : Even j
  · rw [if_pos hev]
    obtain ⟨t, rfl⟩ := hev
    rw [sum_eq_single t]
    · have : (2 * (t : ℤ) - ((t + t : ℕ) : ℤ)) = 0 := by push_cast; ring
      rw [this]
      simp [F]
    · intro i hi hit
      have hi' : i ≤ t + t := Nat.lt_succ_iff.mp (mem_range.mp hi)
      apply hzero
      · push_cast; omega
      · rw [abs_lt]; push_cast; constructor <;> omega
      · exact ⟨(i : ℤ) - t, by push_cast; ring⟩
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  · rw [if_neg hev]
    have hodd : Odd j := Nat.not_even_iff_odd.mp hev
    have hr := sum_range_reflect (fun i : ℕ => F q M (2 * (i : ℤ) - j)) (j + 1)
    have hr2 : ∑ i ∈ range (j + 1), F q M (2 * ((j + 1 - 1 - i : ℕ) : ℤ) - j)
        = ∑ i ∈ range (j + 1), -F q M (2 * (i : ℤ) - j) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have : (2 * ((j + 1 - 1 - i : ℕ) : ℤ) - j) = -(2 * (i : ℤ) - j) := by
        rw [Nat.add_sub_cancel, Nat.cast_sub hi']; ring
      rw [this]
      apply hneg
      · rw [abs_lt]; push_cast; constructor <;> omega
      · obtain ⟨s, hs⟩ := hodd
        exact ⟨(i : ℤ) - s - 1, by rw [hs]; push_cast; ring⟩
    rw [hr2, sum_neg_distrib] at hr
    linear_combination (-(1 : ℂ) / 2) * hr

lemma even_sum (a z : ℂ) (M : ℕ) :
    ∑ j ∈ range (2 * M), (if Even j then a else 0) * z ^ j = a * ∑ j ∈ range M, z ^ (2 * j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, if_pos (even_two_mul M),
      if_neg (by rw [Nat.even_iff]; omega)]
    ring

/-- The abstract identity. -/
lemma core (q z : ℂ) (M : ℕ) (hq0 : q ≠ 0) (hq : q ^ (2 * M) = -1)
    (hprim : ∀ e : ℤ, q ^ (2 * e) = 1 → ((2 * M : ℕ) : ℤ) ∣ e) (hz : z ^ (2 * M) ≠ -1) :
    ∑ k ∈ range M, (1 + z ^ (2 * M)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z))
      = (M : ℂ) * ∑ j ∈ range M, z ^ (2 * j) := by
  have hterm : ∀ k : ℕ, (1 + z ^ (2 * M)) /
        ((1 - q ^ (2 * k + 1) * z) * (1 - (q ^ (2 * k + 1))⁻¹ * z))
      = ∑ j ∈ range (2 * M), c j (q ^ (2 * k + 1)) * z ^ j := by
    intro k
    have hw0 : q ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hq0
    have hwN : (q ^ (2 * k + 1)) ^ (2 * M) = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hq]
      exact Odd.neg_one_pow ⟨k, rfl⟩
    apply term_eq _ _ _ hwN
    · intro h
      have h2 : (q ^ (2 * k + 1)) ^ 2 = 1 := by
        have h' : q ^ (2 * k + 1) = (q ^ (2 * k + 1))⁻¹ := sub_eq_zero.mp h
        rw [pow_two]
        nth_rewrite 2 [h']
        exact mul_inv_cancel₀ hw0
      rw [pow_mul, h2, one_pow] at hwN
      norm_num at hwN
    · intro h
      apply hz
      have h' : q ^ (2 * k + 1) * z = 1 := (sub_eq_zero.mp h).symm
      have h3 := congrArg (fun x => x ^ (2 * M)) h'
      simp only [mul_pow, hwN, one_pow] at h3
      linear_combination -h3
    · intro h
      apply hz
      have h' : (q ^ (2 * k + 1))⁻¹ * z = 1 := (sub_eq_zero.mp h).symm
      have h4 : z = q ^ (2 * k + 1) := by
        have h5 := congrArg (fun x => q ^ (2 * k + 1) * x) h'
        simp only [← mul_assoc, mul_inv_cancel₀ hw0, one_mul, mul_one] at h5
        exact h5
      rw [h4, hwN]
  rw [sum_congr rfl (fun k _ => hterm k), sum_comm, ← even_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_mul, D_eq q M hq0 hq hprim j (mem_range.mp hj)]

lemma q_pow (m : ℕ) :
    Complex.exp (Real.pi * Complex.I / 2 ^ (m + 1)) ^ (2 * 2 ^ m) = -1 := by
  rw [← Complex.exp_nat_mul]
  have : ((2 * 2 ^ m : ℕ) : ℂ) * (Real.pi * Complex.I / 2 ^ (m + 1)) = Real.pi * Complex.I := by
    push_cast
    field_simp
    ring
  rw [this, Complex.exp_pi_mul_I]

lemma q_prim (m : ℕ) (e : ℤ)
    (h : Complex.exp (Real.pi * Complex.I / 2 ^ (m + 1)) ^ (2 * e) = 1) :
    ((2 * 2 ^ m : ℕ) : ℤ) ∣ e := by
  rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨r, hr⟩ := h
  push_cast at hr
  have ht : (2 : ℂ) ^ (m + 1) * ((2 : ℂ) ^ (m + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)
  have h2 : (2 * Real.pi * Complex.I) * ((e : ℂ) - r * 2 ^ (m + 1)) = 0 := by
    linear_combination (2 : ℂ) ^ (m + 1) * hr - 2 * Real.pi * Complex.I * e * ht
  have h3 : (e : ℂ) - r * 2 ^ (m + 1) = 0 :=
    (mul_eq_zero.mp h2).resolve_left Complex.two_pi_I_ne_zero
  have h4 : e = r * 2 ^ (m + 1) := by
    have h5 : (e : ℂ) = ((r * 2 ^ (m + 1) : ℤ) : ℂ) := by
      push_cast; linear_combination h3
    exact_mod_cast h5
  refine ⟨r, ?_⟩
  rw [h4]; push_cast; ring

end LTS2008

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13149.main := by
  intro n hn z hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hN : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [Nat.add_sub_cancel]
  rw [hN] at hz ⊢
  have hM0 : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  constructor
  · have hc := LTS2008.core (Complex.exp (Real.pi * Complex.I / 2 ^ (m + 1))) z (2 ^ m)
      (Complex.exp_ne_zero _) (LTS2008.q_pow m) (LTS2008.q_prim m) hz
    rw [hc]
    push_cast
    field_simp
  · intro hz2
    have h := mul_neg_geom_sum (z ^ 2) (2 ^ m)
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hz2))]
    simp only [pow_mul] at h ⊢
    rw [mul_comm, h]
