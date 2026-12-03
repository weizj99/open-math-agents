import OMAStatements.S_mo_376078

-- Problem: An inequality about metric spaces
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_376078.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo376078

/-- Concavity bound: `c ^ ε ≤ 1 - ε * (1 - c)` for `0 ≤ c`, `0 ≤ ε ≤ 1`. -/
lemma rpow_le_affine (c ε : ℝ) (hc : 0 ≤ c) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    c ^ ε ≤ 1 - ε * (1 - c) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := ε) (w₂ := 1 - ε)
    (p₁ := c) (p₂ := 1) h0 (by linarith) hc zero_le_one (by ring)
  rw [Real.one_rpow, mul_one] at h
  linarith

lemma part1 (η ε : ℝ) (hη : 0 < η) (hη1 : η < 1) (_hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℝ) (α : ℕ) (f : ℕ → ℝ) (v : ℝ),
        0 < d ∧ η ^ (2 * α + 2) < d ∧ d ≤ η ^ (2 * α) ∧
        Filter.Tendsto f Filter.atTop (nhds v) ∧
        (∀ k : ℕ, |v - f k| ≤ η ^ (4 + 2 * (k : ℝ) * (1 - η))) ∧
        (∀ k : ℕ, η ^ (2 * k + 2) < d → d ≤ η ^ (2 * k) →
          (1 - η ^ 3) / (1 + η ^ 2) ^ k ≤ |f k| / d ∧
          |f k| / d ≤ (1 + η ^ 3) * (1 + η ^ 2) ^ k) ∧
        |v| / d < (1 - ε) * d ^ ε := by
  obtain ⟨α, hα⟩ := exists_nat_ge (2 / η)
  have hαη : 2 ≤ (α : ℝ) * η := by
    rw [div_le_iff₀ hη] at hα
    exact hα
  have hd : 0 < η ^ (2 * α) := pow_pos hη _
  refine ⟨η ^ (2 * α), α, fun k => if k = α then η ^ (2 * α) else 0, 0, hd, ?_, le_rfl,
    ?_, ?_, ?_, ?_⟩
  · exact pow_lt_pow_right_of_lt_one₀ hη hη1 (by omega)
  · apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_gt_atTop α] with k hk
    simp [Nat.ne_of_gt hk]
  · intro k
    by_cases hk : k = α
    · subst hk
      simp only [if_true, zero_sub, abs_neg, abs_of_pos hd]
      have e : η ^ (2 * k) = η ^ ((2 * k : ℕ) : ℝ) := (Real.rpow_natCast η (2 * k)).symm
      rw [e]
      apply Real.rpow_le_rpow_of_exponent_ge hη hη1.le
      push_cast
      nlinarith
    · simp only [if_neg hk, sub_zero, abs_zero]
      exact (Real.rpow_pos_of_pos hη _).le
  · intro k h1 h2
    have a1 : 2 * α < 2 * k + 2 := (pow_lt_pow_iff_right_of_lt_one₀ hη hη1).1 h1
    have a2 : 2 * k ≤ 2 * α := (pow_le_pow_iff_right_of_lt_one₀ hη hη1).1 h2
    have hk : k = α := by omega
    subst hk
    simp only [if_true, abs_of_pos hd, div_self hd.ne']
    have hη3 : 0 < η ^ 3 := pow_pos hη 3
    have hL : (1 : ℝ) ≤ (1 + η ^ 2) ^ k := one_le_pow₀ (by nlinarith [sq_nonneg η])
    constructor
    · rw [div_le_one (by linarith)]
      linarith
    · nlinarith
  · simp only [abs_zero, zero_div]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hd _)

/-- The purely real-number core of part 2. `L = (1+η²)^α`, `t = d^ε`. -/
lemma tL_bounds (η ε d : ℝ) (α : ℕ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hηε : η ≤ ε / 8)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hds : d ≤ η ^ (2 * α)) :
    d ^ ε * (1 + η ^ 2) ^ α * (1 + 4 * η ^ 2) ≤ 1 ∧
    (1 - ε) * (d ^ ε * (1 + η ^ 2) ^ α) ≤ 1 - 4 * η ^ 2 := by
  have ht : 0 < d ^ ε := Real.rpow_pos_of_pos hd _
  have hη2 : η ^ 2 ≤ ε ^ 2 / 64 := by nlinarith
  have hη2' : 0 < η ^ 2 := pow_pos hη 2
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  rcases Nat.eq_zero_or_pos α with h0 | hpos
  · subst h0
    have t1 : d ^ ε ≤ (1 / 2 : ℝ) ^ ε := Real.rpow_le_rpow hd.le hd2 hε.le
    have t2 := rpow_le_affine (1 / 2) ε (by norm_num) hε.le hε1
    have t3 : d ^ ε ≤ 1 - ε / 2 := by linarith
    simp only [pow_zero, mul_one]
    constructor
    · nlinarith
    · nlinarith
  · -- r = (η²)^ε
    have hr0 : 0 < (η ^ 2) ^ ε := Real.rpow_pos_of_pos hη2' _
    have r1 : (η ^ 2) ^ ε ≤ (1 / 16 : ℝ) ^ ε :=
      Real.rpow_le_rpow hη2'.le (by nlinarith) hε.le
    have r2 := rpow_le_affine (1 / 16) ε (by norm_num) hε.le hε1
    have r3 : (η ^ 2) ^ ε ≤ 1 - 15 * ε / 16 := by linarith
    have t1 : d ^ ε ≤ ((η ^ 2) ^ ε) ^ α := by
      calc d ^ ε ≤ (η ^ (2 * α)) ^ ε := Real.rpow_le_rpow hd.le hds hε.le
        _ = ((η ^ 2) ^ ε) ^ α := by
          rw [pow_mul, ← Real.rpow_natCast ((η ^ 2) ^ ε) α, ← Real.rpow_natCast (η ^ 2) α,
            ← Real.rpow_mul hη2'.le, ← Real.rpow_mul hη2'.le, mul_comm]
    set q := (η ^ 2) ^ ε * (1 + η ^ 2) with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 - ε / 16 := by
      have : q ≤ (1 - 15 * ε / 16) * (1 + ε / 64) := by
        apply mul_le_mul r3 (by nlinarith) (by positivity) (by linarith)
      nlinarith
    have hq1' : q ≤ 1 := by linarith
    have hL0 : 0 < (1 + η ^ 2) ^ α := by positivity
    have tL : d ^ ε * (1 + η ^ 2) ^ α ≤ q := by
      calc d ^ ε * (1 + η ^ 2) ^ α ≤ ((η ^ 2) ^ ε) ^ α * (1 + η ^ 2) ^ α :=
            mul_le_mul_of_nonneg_right t1 hL0.le
        _ = q ^ α := by rw [hq, mul_pow]
        _ ≤ q := pow_le_of_le_one hq0 hq1' (by omega)
    have tL0 : 0 < d ^ ε * (1 + η ^ 2) ^ α := mul_pos ht hL0
    constructor
    · nlinarith
    · nlinarith

lemma part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η ε d : ℝ) (α : ℕ) (T U : E →ₗ[ℝ] E) (x y x₀ y₀ : E)
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hηε : η ≤ ε / 8) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hsd : η ^ (2 * α + 2) < d) (hds : d ≤ η ^ (2 * α))
    (hT1 : ∀ w, ‖T w‖ ≤ (1 + η ^ 2) ^ α * ‖w‖)
    (hT2 : ∀ w, ‖w‖ ≤ (1 + η ^ 2) ^ α * ‖T w‖)
    (hTU : ∀ w, ‖T w‖ ≤ 2 * ‖U w‖)
    (h0 : |‖T (x₀ - y₀)‖ - d| ≤ η ^ 6 * η ^ (2 * α))
    (hx : ‖T (x - x₀)‖ ≤ η ^ 4 * η ^ (2 * α))
    (hy : ‖U (y - y₀)‖ ≤ η ^ 4 * η ^ (2 * α)) :
    (1 - ε) * d ^ ε ≤ ‖x - y‖ / d ∧ ‖x - y‖ / d ≤ d ^ (-ε) := by
  obtain ⟨B1, B2⟩ := tL_bounds η ε d α hη hη4 hηε hε hε1 hd hd2 hds
  have ht : 0 < d ^ ε := Real.rpow_pos_of_pos hd _
  have hL0 : 0 < (1 + η ^ 2) ^ α := by positivity
  set s := η ^ (2 * α) with hs
  have hs0 : 0 < s := pow_pos hη _
  have hsd' : η ^ 2 * s < d := by
    have : η ^ (2 * α + 2) = η ^ 2 * s := by rw [hs]; ring
    linarith
  have hη2 : 0 < η ^ 2 := pow_pos hη 2
  have hη21 : η ^ 2 ≤ 1 / 16 := by nlinarith
  have hy' : ‖T (y - y₀)‖ ≤ 2 * (η ^ 4 * s) := (hTU _).trans (by linarith)
  have e1 : T (x - y) = T (x - x₀) + T (x₀ - y₀) - T (y - y₀) := by
    rw [← map_add, ← map_sub]; congr 1; abel
  have e2 : T (x₀ - y₀) = T (x - y) - T (x - x₀) + T (y - y₀) := by
    rw [e1]; abel
  have u1 : ‖T (x - y)‖ ≤ ‖T (x - x₀)‖ + ‖T (x₀ - y₀)‖ + ‖T (y - y₀)‖ := by
    rw [e1]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have u2 : ‖T (x₀ - y₀)‖ ≤ ‖T (x - y)‖ + ‖T (x - x₀)‖ + ‖T (y - y₀)‖ := by
    rw [e2]; exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  obtain ⟨h0a, h0b⟩ := abs_le.1 h0
  -- error term: (3η⁴+η⁶)s = (3η²+η⁴)(η² s) ≤ 4η² d
  have herr : η ^ 6 * s + η ^ 4 * s + 2 * (η ^ 4 * s) ≤ 4 * η ^ 2 * d := by
    have a : η ^ 6 * s + η ^ 4 * s + 2 * (η ^ 4 * s) = (3 * η ^ 2 + η ^ 4) * (η ^ 2 * s) := by
      ring
    have b : 3 * η ^ 2 + η ^ 4 ≤ 4 * η ^ 2 := by nlinarith
    rw [a]
    calc (3 * η ^ 2 + η ^ 4) * (η ^ 2 * s) ≤ (3 * η ^ 2 + η ^ 4) * d :=
          mul_le_mul_of_nonneg_left hsd'.le (by positivity)
      _ ≤ 4 * η ^ 2 * d := mul_le_mul_of_nonneg_right b hd.le
  have up : ‖T (x - y)‖ ≤ d * (1 + 4 * η ^ 2) := by nlinarith
  have lo : d * (1 - 4 * η ^ 2) ≤ ‖T (x - y)‖ := by nlinarith
  have hxy1 := hT2 (x - y)
  constructor
  · rw [le_div_iff₀ hd]
    -- ‖x-y‖ * L ≥ ... ; use hT2: ‖x-y‖ ≤ L ‖T(x-y)‖ is the wrong way; use hT1
    have hxy2 := hT1 (x - y)
    -- d (1-4η²) ≤ ‖T(x-y)‖ ≤ L ‖x-y‖, and (1-ε) t L ≤ 1-4η²
    have c1 : d * ((1 - ε) * (d ^ ε * (1 + η ^ 2) ^ α)) ≤ (1 + η ^ 2) ^ α * ‖x - y‖ := by
      calc d * ((1 - ε) * (d ^ ε * (1 + η ^ 2) ^ α)) ≤ d * (1 - 4 * η ^ 2) :=
            mul_le_mul_of_nonneg_left B2 hd.le
        _ ≤ ‖T (x - y)‖ := lo
        _ ≤ _ := hxy2
    have c2 : (1 + η ^ 2) ^ α * ((1 - ε) * d ^ ε * d) ≤ (1 + η ^ 2) ^ α * ‖x - y‖ := by
      calc (1 + η ^ 2) ^ α * ((1 - ε) * d ^ ε * d)
          = d * ((1 - ε) * (d ^ ε * (1 + η ^ 2) ^ α)) := by ring
        _ ≤ _ := c1
    exact le_of_mul_le_mul_left c2 hL0
  · rw [div_le_iff₀ hd, Real.rpow_neg hd.le]
    have c1 : ‖x - y‖ ≤ (1 + η ^ 2) ^ α * (d * (1 + 4 * η ^ 2)) :=
      hxy1.trans (mul_le_mul_of_nonneg_left up hL0.le)
    have c2 : d ^ ε * ‖x - y‖ ≤ d := by
      calc d ^ ε * ‖x - y‖ ≤ d ^ ε * ((1 + η ^ 2) ^ α * (d * (1 + 4 * η ^ 2))) :=
            mul_le_mul_of_nonneg_left c1 ht.le
        _ = d * (d ^ ε * (1 + η ^ 2) ^ α * (1 + 4 * η ^ 2)) := by ring
        _ ≤ d * 1 := mul_le_mul_of_nonneg_left B1 hd.le
        _ = d := mul_one d
    rw [inv_mul_eq_div, le_div_iff₀ ht]
    linarith

end Mo376078

theorem OMA.solution : type_of% @OMA.S_mo_376078.main := by
  refine ⟨fun η ε h1 h2 h3 h4 => Mo376078.part1 η ε h1 h2 h3 h4, ?_⟩
  intro E _ _ η ε d α T U x y x₀ y₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  exact Mo376078.part2 E η ε d α T U x y x₀ y₀ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
