import OMAStatements.S_mo_121134

-- Problem: Integral solving request
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_121134.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_121134.main := by
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1)
  · apply Asymptotics.IsBigO.of_bound 3
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2)),
      self_mem_nhdsWithin] with k hk hne
    have hpos : (0:ℝ) < k + 1 := by linarith [hk.1]
    have h3 : (1:ℝ) ≤ 3 * |(k+1)⁻¹| := by
      rw [abs_of_pos (inv_pos.mpr hpos), ← div_eq_mul_inv, le_div_iff₀ hpos]
      linarith [hk.2]
    rw [show 1 - k^2 = -((k-1)*(k+1)) by ring, one_div, inv_neg, mul_inv, norm_neg,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg ((k-1)⁻¹)]
  · norm_num
  · rw [mem_uIcc]
    left
    constructor <;> norm_num
