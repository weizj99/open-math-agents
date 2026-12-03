import OMAStatements.S_mo_426454

-- Problem: Show those PSH functions belongs to Sobolev space
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_426454.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LogNormSobolev

open MeasureTheory

lemma u_eq (z : ℂ) : OMA.S_mo_426454.u z = Real.log (z.re ^ 2 + z.im ^ 2) := by
  unfold OMA.S_mo_426454.u
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring_nf

lemma wirtinger (z : ℂ) (hz : z ≠ 0) : ∃ a b : ℝ,
    HasDerivAt (fun t : ℝ => OMA.S_mo_426454.u (z + t)) a 0 ∧
    HasDerivAt (fun t : ℝ => OMA.S_mo_426454.u (z + t * Complex.I)) b 0 ∧
    ((a : ℂ) - b * Complex.I) / 2 = z⁻¹ := by
  have hpos : 0 < z.re ^ 2 + z.im ^ 2 := by
    have := Complex.normSq_pos.mpr hz
    rw [Complex.normSq_apply] at this
    nlinarith
  refine ⟨2 * z.re / (z.re ^ 2 + z.im ^ 2), 2 * z.im / (z.re ^ 2 + z.im ^ 2), ?_, ?_, ?_⟩
  · have h1 : (fun t : ℝ => OMA.S_mo_426454.u (z + t)) =
        fun t : ℝ => Real.log ((z.re + t) ^ 2 + z.im ^ 2) := by
      funext t
      rw [u_eq]
      simp
    rw [h1]
    have h2 : HasDerivAt (fun t : ℝ => (z.re + t) ^ 2 + z.im ^ 2) (2 * z.re) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_add z.re).pow 2).add_const (z.im ^ 2)
      simpa using h3
    have h4 := h2.log (by simpa using hpos.ne')
    simpa using h4
  · have h1 : (fun t : ℝ => OMA.S_mo_426454.u (z + t * Complex.I)) =
        fun t : ℝ => Real.log (z.re ^ 2 + (z.im + t) ^ 2) := by
      funext t
      rw [u_eq]
      simp
    rw [h1]
    have h2 : HasDerivAt (fun t : ℝ => z.re ^ 2 + (z.im + t) ^ 2) (2 * z.im) 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).const_add z.im).pow 2).const_add (z.re ^ 2)
      simpa using h3
    have h4 := h2.log (by simpa using hpos.ne')
    simpa using h4
  · have hne : ((z.re : ℂ) ^ 2 + (z.im : ℂ) ^ 2) ≠ 0 := by
      have : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      simpa using this
    rw [eq_comm]
    apply inv_eq_of_mul_eq_one_right
    have hzz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp
    generalize (z.re : ℂ) = x at *
    generalize (z.im : ℂ) = y at *
    rw [hzz]
    linear_combination (-y ^ 2) * hI

lemma not_memLp (r : ℝ) (hr : 0 < r) :
    ¬ MemLp (fun z : ℂ => z⁻¹) 2 (volume.restrict (Metric.ball (0 : ℂ) r)) := by
  intro h
  have hint : Integrable (fun z : ℂ => ‖z⁻¹‖ ^ 2) (volume.restrict (Metric.ball (0 : ℂ) r)) :=
    (memLp_two_iff_integrable_sq_norm h.1).mp h
  set f : ℂ → ℝ := fun z => ‖z⁻¹‖ ^ 2 with hf
  set g : ℂ → ℝ := (Metric.ball (0 : ℂ) r).indicator f with hg
  set k : ℂ → ℝ := (Metric.ball (0 : ℂ) (r / 2)).indicator f with hk
  have hgi : Integrable g volume := (integrable_indicator_iff measurableSet_ball).mpr hint
  have hki : Integrable k volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (IntegrableOn.mono_set hint (Metric.ball_subset_ball (by linarith)))
  have hscale : ∫ z, g ((2 : ℝ) • z) = |((2 : ℝ) ^ (Module.finrank ℝ ℂ))⁻¹| • ∫ z, g z :=
    Measure.integral_comp_smul volume g 2
  have hg2 : ∀ z : ℂ, g ((2 : ℝ) • z) = (1 / 4) * k z := by
    intro z
    have hn : ‖(2 : ℝ) • z‖ = 2 * ‖z‖ := by
      rw [norm_smul]; simp
    by_cases hz : ‖z‖ < r / 2
    · have h1 : (2 : ℝ) • z ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hn]; linarith
      have h2 : z ∈ Metric.ball (0 : ℂ) (r / 2) := by
        rw [mem_ball_zero_iff]; exact hz
      rw [hg, hk, Set.indicator_of_mem h1, Set.indicator_of_mem h2, hf]
      simp only [norm_inv, hn]
      rw [mul_inv]; ring
    · have h1 : (2 : ℝ) • z ∉ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hn]; linarith
      have h2 : z ∉ Metric.ball (0 : ℂ) (r / 2) := by
        rw [mem_ball_zero_iff]; exact hz
      rw [hg, hk, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      simp
  have heq : ∫ z, k z = ∫ z, g z := by
    have h1 : ∫ z, g ((2 : ℝ) • z) = (1 / 4) * ∫ z, k z := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall hg2)
    rw [h1, Complex.finrank_real_complex] at hscale
    have h3 : |((2 : ℝ) ^ 2)⁻¹| = 1 / 4 := by
      rw [abs_of_pos (by positivity)]; norm_num
    rw [h3, smul_eq_mul] at hscale
    linarith
  have hnn : 0 ≤ g - k := by
    intro z
    simp only [Pi.zero_apply, Pi.sub_apply, hg, hk, sub_nonneg]
    apply Set.indicator_le_indicator_of_subset (Metric.ball_subset_ball (by linarith))
    intro w
    positivity
  have hzero : ∫ z, (g - k) z = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hgi hki, heq, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg hnn (hgi.sub hki)).mp hzero
  have hsub : Metric.ball (((3 * r / 4 : ℝ) : ℂ)) (r / 4) ⊆ {z : ℂ | ¬ ((g - k) z = (0 : ℂ → ℝ) z)} := by
    intro z hzb
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    have hc : ‖((3 * r / 4 : ℝ) : ℂ)‖ = 3 * r / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hlt : ‖z‖ < r := by
      have := norm_add_le (z - ((3 * r / 4 : ℝ) : ℂ)) ((3 * r / 4 : ℝ) : ℂ)
      rw [sub_add_cancel] at this
      linarith
    have hgt : r / 2 < ‖z‖ := by
      have := norm_sub_norm_le ((3 * r / 4 : ℝ) : ℂ) z
      rw [norm_sub_rev] at this
      linarith
    have h1 : z ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]; exact hlt
    have h2 : z ∉ Metric.ball (0 : ℂ) (r / 2) := by
      rw [mem_ball_zero_iff]; linarith
    have hzpos : 0 < ‖z‖ := by linarith
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, hg, hk,
      Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero, hf]
    rw [norm_inv]
    positivity
  have hmeas : volume {z : ℂ | ¬ ((g - k) z = (0 : ℂ → ℝ) z)} = 0 := hae
  have hball : 0 < volume (Metric.ball (((3 * r / 4 : ℝ) : ℂ)) (r / 4)) :=
    Metric.measure_ball_pos volume _ (by linarith)
  have := measure_mono_null hsub hmeas
  rw [this] at hball
  exact lt_irrefl _ hball

end LogNormSobolev

theorem OMA.solution : type_of% @OMA.S_mo_426454.main := by
  exact ⟨LogNormSobolev.wirtinger, LogNormSobolev.not_memLp⟩
