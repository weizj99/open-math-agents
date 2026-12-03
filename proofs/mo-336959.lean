import OMAStatements.S_mo_336959

-- Problem: Limit of $\sum (-1)^ {\log \log n }$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_336959.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO336959

open Filter Topology
open OMA.S_mo_336959

lemma norm_phase (n : ℕ) : ‖phase n‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

lemma partialSum_succ (n : ℕ) (hn : 1 ≤ n) :
    partialSum (n + 1) = partialSum n + phase (n + 1) := by
  unfold partialSum
  exact Finset.sum_Icc_succ_top (by omega) _

lemma part1 : ¬ ∃ z : ℂ, Tendsto partialSum atTop (𝓝 z) := by
  rintro ⟨z, hz⟩
  have h1 : Tendsto (fun n => partialSum (n + 1)) atTop (𝓝 z) :=
    hz.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => partialSum (n + 1) - partialSum n) atTop (𝓝 0) := by
    simpa using h1.sub hz
  have h3 : Tendsto (fun n => ‖partialSum (n + 1) - partialSum n‖) atTop (𝓝 0) := by
    simpa using h2.norm
  have h4 : ∀ᶠ n : ℕ in atTop, ‖partialSum (n + 1) - partialSum n‖ = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [partialSum_succ n hn, add_sub_cancel_left, norm_phase]
  have h5 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h3.congr' h4
  have := tendsto_nhds_unique h5 tendsto_const_nhds
  norm_num at this

lemma phase_sub_le (k n : ℕ) :
    ‖phase k - phase n‖ ≤
      |Real.pi * Real.log (Real.log k) - Real.pi * Real.log (Real.log n)| := by
  have h : phase k - phase n = phase n * (Complex.exp (Complex.I *
      ((Real.pi * Real.log (Real.log k) - Real.pi * Real.log (Real.log n) : ℝ) : ℂ)) - 1) := by
    unfold phase
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_phase, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq (Real.norm_eq_abs _))

lemma key (M : ℝ) (hM : 1 < M) (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hnM : (n : ℝ) ≤ M * k) (hMn : M < n) :
    |Real.pi * Real.log (Real.log k) - Real.pi * Real.log (Real.log n)| ≤
      Real.pi * (Real.log M / (Real.log n - Real.log M)) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hlk : 0 < Real.log k := Real.log_pos hk1
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hlkn : Real.log k ≤ Real.log n := Real.log_le_log hk0 hkn'
  have hlM : 0 < Real.log M := Real.log_pos hM
  have hln : Real.log n ≤ Real.log M + Real.log k := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by linarith) hnM
  have hd : 0 < Real.log n - Real.log M :=
    sub_pos.2 (Real.log_lt_log (by linarith) hMn)
  have hln0 : 0 < Real.log n := by linarith
  have e : Real.log (Real.log n) - Real.log (Real.log k)
      = Real.log (Real.log n / Real.log k) := (Real.log_div hln0.ne' hlk.ne').symm
  have h1 : Real.log (Real.log n / Real.log k) ≤ Real.log n / Real.log k - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hln0 hlk)
  have h2 : Real.log n / Real.log k - 1 ≤ Real.log M / (Real.log n - Real.log M) := by
    rw [div_sub_one hlk.ne']
    exact div_le_div₀ hlM.le (by linarith) hd (by linarith)
  have h0 : Real.log (Real.log k) ≤ Real.log (Real.log n) := Real.log_le_log hlk hlkn
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 h0)]
  exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le

lemma bound (M : ℝ) (hM : 1 < M) (n : ℕ) (hMn : M < n) :
    ‖partialSum n / (n : ℂ) - phase n‖ ≤
      2 / M + (1 / (n : ℝ) + Real.pi * (Real.log M / (Real.log n - Real.log M))) := by
  set B : ℝ := Real.pi * (Real.log M / (Real.log n - Real.log M)) with hB
  have hn1 : (1 : ℝ) < n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : 2 ≤ n := by
    have : (1 : ℕ) < n := by exact_mod_cast hn1
    omega
  have hM0 : 0 < M := by linarith
  have hB0 : 0 ≤ B := by
    have hd : 0 < Real.log n - Real.log M :=
      sub_pos.2 (Real.log_lt_log hM0 hMn)
    have := Real.log_pos hM
    have := Real.pi_pos
    positivity
  set F : ℕ := ⌊(n : ℝ) / M⌋₊ with hF
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      ‖phase k - phase n‖ ≤ B + (if k ≤ F then (2 : ℝ) else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases hkF : k ≤ F
    · rw [if_pos hkF]
      have : ‖phase k - phase n‖ ≤ ‖phase k‖ + ‖phase n‖ := norm_sub_le _ _
      rw [norm_phase, norm_phase] at this
      linarith
    · rw [if_neg hkF, add_zero]
      have hlt : (n : ℝ) / M < k := Nat.lt_of_floor_lt (not_le.1 hkF)
      have hnM : (n : ℝ) ≤ M * k := by
        rw [div_lt_iff₀ hM0] at hlt
        linarith
      exact (phase_sub_le k n).trans (key M hM k n hk.1 hk.2 hnM hMn)
  have hcard : ((Finset.Icc 2 n).card : ℝ) = n - 1 := by
    rw [Nat.card_Icc]
    have : n + 1 - 2 = n - 1 := by omega
    rw [this, Nat.cast_sub (by omega)]
    simp
  have hfilt : (((Finset.Icc 2 n).filter (fun k => k ≤ F)).card : ℝ) ≤ n / M := by
    have hsub : (Finset.Icc 2 n).filter (fun k => k ≤ F) ⊆ Finset.Icc 1 F := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      omega
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : (F : ℝ) ≤ n / M := Nat.floor_le (by positivity)
    have h3 : (((Finset.Icc 2 n).filter (fun k => k ≤ F)).card : ℝ) ≤ F := by
      exact_mod_cast h1
    linarith
  have hsum : ∑ k ∈ Finset.Icc 2 n, ‖phase k - phase n‖ ≤ (n - 1) * B + 2 * (n / M) := by
    calc ∑ k ∈ Finset.Icc 2 n, ‖phase k - phase n‖
        ≤ ∑ k ∈ Finset.Icc 2 n, (B + (if k ≤ F then (2 : ℝ) else 0)) :=
          Finset.sum_le_sum hterm
      _ = (n - 1) * B + ((Finset.Icc 2 n).filter (fun k => k ≤ F)).card * 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n - 1) * B + 2 * (n / M) := by linarith
  have hdecomp : partialSum n / (n : ℂ) - phase n
      = (∑ k ∈ Finset.Icc 2 n, (phase k - phase n) - phase n) / (n : ℂ) := by
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hcardc : ((Finset.Icc 2 n).card : ℂ) = n - 1 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hcard
      simpa using this
    unfold partialSum
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardc]
    field_simp
    ring
  rw [hdecomp, norm_div, Complex.norm_natCast, div_le_iff₀ hn0]
  have hns : ‖∑ k ∈ Finset.Icc 2 n, (phase k - phase n) - phase n‖
      ≤ ∑ k ∈ Finset.Icc 2 n, ‖phase k - phase n‖ + 1 := by
    have h1 := norm_sub_le (∑ k ∈ Finset.Icc 2 n, (phase k - phase n)) (phase n)
    have h2 := norm_sum_le (Finset.Icc 2 n) (fun k => phase k - phase n)
    rw [norm_phase] at h1
    linarith
  have hexp : (2 / M + (1 / (n : ℝ) + B)) * n = 2 * (n / M) + 1 + n * B := by
    field_simp
    ring
  rw [hexp]
  nlinarith

lemma part2 :
    Tendsto (fun n : ℕ => partialSum n / (n : ℂ) - phase n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set M : ℝ := 4 / ε + 2 with hMdef
  have h4 : 0 < 4 / ε := by positivity
  have hM : 1 < M := by linarith
  have hM2 : 2 / M < ε / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    have : ε / 2 * (4 / ε) = 2 := by field_simp; norm_num
    nlinarith
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log n - Real.log M) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp hcast)
  have hG : Tendsto (fun n : ℕ => 1 / (n : ℝ)
      + Real.pi * (Real.log M / (Real.log n - Real.log M))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.log M / (Real.log n - Real.log M)) atTop (𝓝 0) :=
      hlog.const_div_atTop _
    simpa using h1.add (h2.const_mul Real.pi)
  filter_upwards [hG.eventually (gt_mem_nhds (half_pos hε)), hcast.eventually_gt_atTop M]
    with n hn1 hn2
  rw [dist_zero_right]
  have := bound M hM n hn2
  linarith

end MO336959

theorem OMA.solution : type_of% @OMA.S_mo_336959.main :=
  ⟨MO336959.part1, MO336959.part2⟩
