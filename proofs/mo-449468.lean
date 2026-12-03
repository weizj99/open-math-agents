import OMAStatements.S_mo_449468

-- Problem: Mathematical justification for the use of an energy shell in the microcanonical ensemble
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_449468.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO449468
open MeasureTheory Filter Set Topology Metric

abbrev P := EuclideanSpace ℝ (Fin (2*1*1))

noncomputable def v : ℝ := (volume (ball (0:P) 1)).toReal

lemma finrank_P : Module.finrank ℝ P = 2 := by
  simp [P]

lemma shell_eq (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    (fun x : P => c * ‖x‖^2) ⁻¹' Icc c (c+δ)
      = closedBall (0:P) (Real.sqrt (1+δ/c)) \ ball (0:P) 1 := by
  have hpos : 0 < δ / c := div_pos hδ hc
  have hcd : c * (1 + δ/c) = c + δ := by field_simp
  ext x
  simp only [mem_preimage, mem_Icc, Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 1 ≤ ‖x‖^2 := by
      by_contra h
      push Not at h
      nlinarith
    have h4 : ‖x‖^2 ≤ 1 + δ/c := by
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h hc
      linarith
    refine ⟨?_, ?_⟩
    · calc ‖x‖ = Real.sqrt (‖x‖^2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ ≤ Real.sqrt (1 + δ/c) := Real.sqrt_le_sqrt h4
    · nlinarith [norm_nonneg x]
  · rintro ⟨h1, h2⟩
    have h4 : ‖x‖^2 ≤ 1 + δ/c := by
      have h5 : ‖x‖^2 ≤ (Real.sqrt (1 + δ/c))^2 :=
        pow_le_pow_left₀ (norm_nonneg x) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h5
    have h3 : 1 ≤ ‖x‖^2 := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    have := mul_le_mul_of_nonneg_left h4 hc.le
    linarith

lemma shell_vol (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    (volume ((fun x : P => c * ‖x‖^2) ⁻¹' Icc c (c+δ))).toReal = v * (δ / c) := by
  have hpos : 0 < δ / c := div_pos hδ hc
  rw [shell_eq c δ hc hδ]
  have hr : (1:ℝ) ≤ Real.sqrt (1+δ/c) := by
    rw [Real.one_le_sqrt]
    linarith
  have hsub : ball (0:P) 1 ⊆ closedBall (0:P) (Real.sqrt (1+δ/c)) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hr)
  have hle : volume (ball (0:P) 1) ≤ volume (closedBall (0:P) (Real.sqrt (1+δ/c))) :=
    measure_mono hsub
  have hfin : volume (closedBall (0:P) (Real.sqrt (1+δ/c))) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  have hfin1 : volume (ball (0:P) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin1,
    ENNReal.toReal_sub_of_le hle hfin,
    Measure.addHaar_closedBall volume (0:P) (Real.sqrt_nonneg _), finrank_P,
    Real.sq_sqrt (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  unfold v
  ring

lemma key (hmain : type_of% @OMA.S_mo_449468.main) (c : ℝ) (hc : 0 < c) : v / c = 1 := by
  have hA : ContDiff ℝ ⊤ (fun x : P => c * ‖x‖^2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hB : ((fun x : P => c * ‖x‖^2) ⁻¹' {c}).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, by norm_num⟩ 1, by simp⟩
  have hC : ∀ x : P, (fun x : P => c * ‖x‖^2) x = c →
      fderiv ℝ (fun x : P => c * ‖x‖^2) x ≠ 0 := by
    intro x hx h0
    have hx' : c * ‖x‖^2 = c := hx
    have hd := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul c).fderiv
    rw [hd] at h0
    have h3 := congrArg (fun L : P →L[ℝ] ℝ => L x) h0
    have h4 : c * (2 * ‖x‖^2) = 0 := by
      simpa [real_inner_self_eq_norm_sq] using h3
    nlinarith
  have hD : ∃ a > (0:ℝ), IsCompact ((fun x : P => c * ‖x‖^2) ⁻¹' Icc (c-a) (c+a)) := by
    refine ⟨c, hc, ?_⟩
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_Icc.preimage (by fun_prop)) ?_
    refine (isBounded_closedBall (x := (0:P)) (r := 2)).subset ?_
    intro x hx
    have h2 : c * ‖x‖^2 ≤ c + c := hx.2
    have h3 : ‖x‖^2 ≤ 2 := by
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h hc
      linarith
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    nlinarith [norm_nonneg x]
  obtain ⟨μ, hμ, -, hlim⟩ :=
    hmain 1 1 one_pos one_pos (fun x : P => c * ‖x‖^2) c hA hB hC hD
  have h := hlim (fun _ => 1) continuous_const ⟨1, fun _ => by simp⟩
  beta_reduce at h
  have h1 : ∫ _x : P, (1:ℝ) ∂μ = 1 := by simp
  rw [h1] at h
  have h2 : Tendsto (fun δ : ℝ =>
      (∫ _x in (fun x : P => c * ‖x‖^2) ⁻¹' Icc c (c+δ), (1:ℝ) ∂volume) / δ)
      (𝓝[>] 0) (𝓝 (v / c)) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0:ℝ) < δ := hδ
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, shell_vol c δ hc hδ']
    field_simp
  exact tendsto_nhds_unique h2 h

end MO449468

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449468.main) := by
  intro h
  have h1 := MO449468.key h 1 one_pos
  have h2 := MO449468.key h 2 two_pos
  rw [div_one] at h1
  rw [h1] at h2
  norm_num at h2
