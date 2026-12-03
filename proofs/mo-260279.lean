import OMAStatements.S_mo_260279

-- Problem: Link of a power series by the Bernoullis for a Riccati equation to zonotopes?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_260279.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo260279

open PowerSeries OMA.S_mo_260279

lemma P_ne (i : ℕ) :
    (∏ k ∈ Finset.Icc 1 i, ((4 * (k : ℚ) - 1) * (4 * k))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  have h1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have h2 : (1 : ℚ) ≤ k := by exact_mod_cast h1
  apply mul_ne_zero <;> intro h <;> linarith

lemma coef_four_mul (i : ℕ) :
    coef (4 * i) = (-1) ^ i / ∏ k ∈ Finset.Icc 1 i, ((4 * (k : ℚ) - 1) * (4 * k)) := by
  unfold coef
  rw [if_pos (dvd_mul_right 4 i), Nat.mul_div_cancel_left i (by norm_num)]

lemma key (n : ℕ) :
    coef (n + 1 + 1) * ((n : ℚ) + 1 + 1) * ((n : ℚ) + 1)
      = -(if 2 ≤ n then coef (n - 2) else 0) := by
  by_cases h : 4 ∣ n + 1 + 1
  · obtain ⟨j, hj⟩ := h
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hn : n = 4 * i + 2 := by omega
    subst hn
    have e1 : 4 * i + 2 + 1 + 1 = 4 * (i + 1) := by ring
    have e2 : 4 * i + 2 - 2 = 4 * i := by omega
    rw [if_pos (by omega), e1, e2, coef_four_mul, coef_four_mul,
      Finset.prod_Icc_succ_top (by omega)]
    have hP := P_ne i
    have h3 : (4 * ((i : ℚ) + 1) - 1) ≠ 0 := by
      have : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      intro h; linarith
    have h4 : ((i : ℚ) + 1) ≠ 0 := by
      have : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      intro h; linarith
    push_cast
    field_simp
    ring
  · have h0 : coef (n + 1 + 1) = 0 := by unfold coef; rw [if_neg h]
    rw [h0]
    split_ifs with h2
    · have h5 : ¬ 4 ∣ n - 2 := by omega
      unfold coef; rw [if_neg h5]; simp
    · simp

lemma part1 : d⁄dX ℚ (d⁄dX ℚ z) = -(X ^ 2 * z) := by
  ext n
  rw [coeff_derivative, coeff_derivative, map_neg, coeff_X_pow_mul']
  have hk := key n
  simp only [z, coeff_mk]
  push_cast
  split_ifs at hk ⊢ <;> linarith

lemma part2 :
    d⁄dX ℚ (-(d⁄dX ℚ z) * z⁻¹) = (-(d⁄dX ℚ z) * z⁻¹) ^ 2 + X ^ 2 := by
  have hc : constantCoeff z ≠ 0 := by
    have : coef 0 = 1 := by simpa using coef_four_mul 0
    simp [z, this]
  have hz : z * z⁻¹ = 1 := PowerSeries.mul_inv_cancel z hc
  rw [Derivation.leibniz, map_neg, derivative_inv', part1]
  simp only [smul_eq_mul]
  linear_combination (X ^ 2 : PowerSeries ℚ) * hz

lemma c4 : coef 4 = -1 / 12 := by
  have h := coef_four_mul 1
  norm_num [Finset.prod_Icc_succ_top] at h
  first | exact h | (rw [h]; norm_num)

lemma c8 : coef 8 = 1 / 672 := by
  have h := coef_four_mul 2
  norm_num [Finset.prod_Icc_succ_top] at h
  first | exact h | (rw [h]; norm_num)

lemma c12 : coef 12 = -1 / 88704 := by
  have h := coef_four_mul 3
  norm_num [Finset.prod_Icc_succ_top] at h
  first | exact h | (rw [h]; norm_num)

end Mo260279

theorem OMA.solution : type_of% @OMA.S_mo_260279.main := by
  refine ⟨Mo260279.part1, Mo260279.part2, ?_, ?_, ?_⟩
  · simpa [OMA.S_mo_260279.z] using Mo260279.c4
  · simpa [OMA.S_mo_260279.z] using Mo260279.c8
  · simpa [OMA.S_mo_260279.z] using Mo260279.c12
