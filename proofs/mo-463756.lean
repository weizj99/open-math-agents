import OMAStatements.S_mo_463756

-- Problem: What does the computation of irrationality and transcendentality via a fancy implementation of analytic Markov's property look like?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_463756.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo463756

open OMA.S_mo_463756

theorem eps_bound (q : ℚ) :
    (1 : ℝ) / (2 : ℝ) ^ precision q * (5 * (q.den : ℝ) ^ 2) < 1 := by
  have h : 5 * q.den ^ 2 < 2 ^ precision q := by
    unfold precision
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h' : (5 * (q.den : ℝ) ^ 2) < (2 : ℝ) ^ precision q := by exact_mod_cast h
  have hp : (0 : ℝ) < (2 : ℝ) ^ precision q := by positivity
  rw [div_mul_eq_mul_div, div_lt_one hp]
  linarith

theorem sq_ne_two (q : ℚ) (hq : 0 ≤ q) : q ^ 2 ≠ 2 := by
  intro h
  have h1 : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast h
  have h2 : Real.sqrt 2 = (q : ℝ) := by
    rw [← h1]
    exact Real.sqrt_sq (by exact_mod_cast hq)
  exact irrational_sqrt_two.ne_rat q h2

/-- Lower case: `0 ≤ q`, `q ^ 2 < 2`. -/
theorem low_case (q : ℚ) (hq : 0 ≤ q) (h : q ^ 2 < 2) (e : ℝ) (he : 0 < e)
    (hb : e * (5 * (q.den : ℝ) ^ 2) < 1) : (q : ℝ) + e ≤ Real.sqrt 2 := by
  have hden : (q : ℚ) * q.den = q.num := Rat.mul_den_eq_num q
  have hdpos : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hz : (q.num : ℚ) ^ 2 < 2 * (q.den : ℚ) ^ 2 := by
    rw [← hden, mul_pow]
    nlinarith [pow_pos hdpos 2]
  have hz' : q.num ^ 2 < 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hz
  have hz2 : q.num ^ 2 + 1 ≤ 2 * (q.den : ℤ) ^ 2 := by omega
  have hr : ((q.num : ℝ)) ^ 2 + 1 ≤ 2 * (q.den : ℝ) ^ 2 := by exact_mod_cast hz2
  have hdenr : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast hden
  have hd1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hD : (1 : ℝ) ≤ (q.den : ℝ) ^ 2 := by nlinarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : ((q : ℝ)) ^ 2 < 2 := by exact_mod_cast h
  have hq32 : (q : ℝ) < 3 / 2 := by nlinarith
  have hqd : ((q : ℝ)) ^ 2 * (q.den : ℝ) ^ 2 + 1 ≤ 2 * (q.den : ℝ) ^ 2 := by
    rw [← mul_pow, hdenr]; exact hr
  have ht : 0 < e * (q.den : ℝ) ^ 2 := by positivity
  have het : e ≤ e * (q.den : ℝ) ^ 2 := by nlinarith
  have key : (q.den : ℝ) ^ 2 * ((q : ℝ) + e) ^ 2 ≤ (q.den : ℝ) ^ 2 * 2 := by
    nlinarith [mul_pos ht (show (0 : ℝ) < 5 - 2 * (q : ℝ) - e by linarith)]
  have key2 : ((q : ℝ) + e) ^ 2 ≤ 2 := le_of_mul_le_mul_left key (by positivity)
  exact Real.le_sqrt_of_sq_le key2

/-- Upper case: `0 ≤ q`, `2 < q ^ 2`. -/
theorem high_case (q : ℚ) (hq : 0 ≤ q) (h : 2 < q ^ 2) (e : ℝ) (he : 0 < e)
    (hb : e * (5 * (q.den : ℝ) ^ 2) < 1) : Real.sqrt 2 + e ≤ (q : ℝ) := by
  have hden : (q : ℚ) * q.den = q.num := Rat.mul_den_eq_num q
  have hdpos : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hz : 2 * (q.den : ℚ) ^ 2 < (q.num : ℚ) ^ 2 := by
    rw [← hden, mul_pow]
    nlinarith [pow_pos hdpos 2]
  have hz' : 2 * (q.den : ℤ) ^ 2 < q.num ^ 2 := by exact_mod_cast hz
  have hz2 : 2 * (q.den : ℤ) ^ 2 + 1 ≤ q.num ^ 2 := by omega
  have hr : 2 * (q.den : ℝ) ^ 2 + 1 ≤ ((q.num : ℝ)) ^ 2 := by exact_mod_cast hz2
  have hdenr : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast hden
  have hd1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hD : (1 : ℝ) ≤ (q.den : ℝ) ^ 2 := by nlinarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : 2 < ((q : ℝ)) ^ 2 := by exact_mod_cast h
  have hq75 : (7 : ℝ) / 5 < (q : ℝ) := by nlinarith
  have hqd : 2 * (q.den : ℝ) ^ 2 + 1 ≤ ((q : ℝ)) ^ 2 * (q.den : ℝ) ^ 2 := by
    rw [← mul_pow, hdenr]; exact hr
  have ht : 0 < e * (q.den : ℝ) ^ 2 := by positivity
  have het : e ≤ e * (q.den : ℝ) ^ 2 := by nlinarith
  have he5 : e < 1 / 5 := by linarith
  have hsub : 2 ≤ ((q : ℝ) - e) ^ 2 := by
    rcases le_or_gt (q : ℝ) 2 with h2 | h2
    · have key : (q.den : ℝ) ^ 2 * 2 ≤ (q.den : ℝ) ^ 2 * ((q : ℝ) - e) ^ 2 := by
        nlinarith [mul_nonneg ht.le (show (0 : ℝ) ≤ 2 - (q : ℝ) by linarith),
          mul_pos ht he]
      exact le_of_mul_le_mul_left key (by positivity)
    · nlinarith
  have hle : Real.sqrt 2 ≤ (q : ℝ) - e :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hsub⟩
  linarith

end Mo463756

theorem OMA.solution : type_of% @OMA.S_mo_463756.main := by
  intro q
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (q : ℝ) (Real.sqrt 2) with h | h | h
    · exact Or.inl h
    · exact absurd h.symm (irrational_sqrt_two.ne_rat q)
    · exact Or.inr h
  · have hb := Mo463756.eps_bound q
    have he : (0 : ℝ) < 1 / (2 : ℝ) ^ OMA.S_mo_463756.precision q := by positivity
    by_cases hc : q < 0 ∨ q ^ 2 < 2
    · have hbt : OMA.S_mo_463756.below q = true := decide_eq_true hc
      rw [if_pos hbt]
      rcases lt_or_ge q 0 with hneg | hnn
      · have hq : (q : ℝ) < 0 := by exact_mod_cast hneg
        have hd1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
        have hD : (1 : ℝ) ≤ (q.den : ℝ) ^ 2 := by nlinarith
        have h1 : (1 : ℝ) / (2 : ℝ) ^ OMA.S_mo_463756.precision q < 1 := by nlinarith
        have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt' (by norm_num)]; norm_num
        linarith
      · rcases hc with hc | hc
        · exact absurd hc (not_lt.mpr hnn)
        · exact Mo463756.low_case q hnn hc _ he hb
    · have hbf : ¬ (OMA.S_mo_463756.below q = true) := by
        intro hbt
        exact hc (of_decide_eq_true hbt)
      rw [if_neg hbf]
      have hnn : 0 ≤ q := by
        by_contra h0
        exact hc (Or.inl (not_le.mp h0))
      have hge : 2 ≤ q ^ 2 := by
        by_contra h0
        exact hc (Or.inr (not_le.mp h0))
      have hgt : 2 < q ^ 2 := lt_of_le_of_ne hge (Ne.symm (Mo463756.sq_ne_two q hnn))
      exact Mo463756.high_case q hnn hgt _ he hb
