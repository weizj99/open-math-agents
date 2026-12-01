import OMAStatements.S_mo_37363

-- Problem: mo-37363
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_37363.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory
open OMA.S_mo_37363

namespace MO37363

noncomputable def weight (x : ℝ) : ℝ := 1 / (1 + |x|)

theorem weight_pos (x : ℝ) : 0 < weight x := by
  unfold weight
  positivity

theorem weight_le_one (x : ℝ) : weight x ≤ 1 := by
  unfold weight
  exact (div_le_one (by positivity)).2 (by linarith [abs_nonneg x])

theorem weight_continuous : Continuous weight := by
  unfold weight
  exact continuous_const.div (continuous_const.add continuous_abs) (fun x => by positivity)

noncomputable def pair (a b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then a else if n = 1 then b else 0

theorem sum_pair (a b : ℝ) : (∑' n, pair a b n) = a + b := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [pair]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [pair, hn.1, hn.2]

noncomputable def target := pair 1 0

noncomputable def kernel (x : ℝ) := pair (1 - weight x) (weight x)

theorem target_prob : IsProbSeq target := by
  constructor
  · intro n
    simp only [target, pair]
    split_ifs <;> norm_num
  · simpa [target] using sum_pair 1 0

theorem kernel_prob (x : ℝ) : IsProbSeq (kernel x) := by
  constructor
  · intro n
    simp only [kernel, pair]
    split_ifs
    · exact sub_nonneg.mpr (weight_le_one x)
    · exact (weight_pos x).le
    · exact le_rfl
  · simpa [kernel] using sum_pair (1 - weight x) (weight x)

theorem kernel_continuous (n : ℕ) : Continuous (fun x => kernel x n) := by
  by_cases h₀ : n = 0
  · simp only [kernel, pair, if_pos h₀]
    change Continuous ((fun _ : ℝ => (1 : ℝ)) - weight)
    exact continuous_const.sub weight_continuous
  by_cases h₁ : n = 1
  · simpa [kernel, pair, h₀, h₁] using weight_continuous
  · simp [kernel, pair, h₀, h₁, continuous_const]

theorem weight_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable weight μ := by
  refine (integrable_const (1 : ℝ)).mono' weight_continuous.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_pos (weight_pos x)] using weight_le_one x

noncomputable def mass (μ : Measure ℝ) : ℝ := ∫ x, weight x ∂μ

theorem mass_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] : 0 < mass μ := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (weight_pos x).le)
    (weight_integrable μ)).2
  have hs : Function.support weight = Set.univ :=
    Set.eq_univ_of_forall (fun x => (weight_pos x).ne')
  simp [hs]

theorem mixed_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    mixed kernel μ 0 = 1 - mass μ := by
  simp [mixed, kernel, pair, integral_sub (integrable_const _) (weight_integrable μ), mass]

theorem mixed_one (μ : Measure ℝ) : mixed kernel μ 1 = mass μ := by
  simp [mixed, kernel, pair, mass]

theorem mixed_rest (μ : Measure ℝ) {n : ℕ} (h₀ : n ≠ 0) (h₁ : n ≠ 1) :
    mixed kernel μ n = 0 := by
  simp [mixed, kernel, pair, h₀, h₁]

theorem cost_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cost target kernel μ = 2 * mass μ := by
  unfold cost
  calc
    _ = ∑' n, pair (mass μ) (mass μ) n := by
      apply tsum_congr
      intro n
      by_cases h₀ : n = 0
      · subst n
        simp [target, pair, mixed_zero, abs_of_pos (mass_pos μ)]
      by_cases h₁ : n = 1
      · subst n
        simp [target, pair, mixed_one, abs_of_pos (mass_pos μ)]
      · simp [target, pair, h₀, h₁, mixed_rest μ h₀ h₁]
    _ = _ := by rw [sum_pair, two_mul]

noncomputable def intervalLaw (L : ℝ) : Measure ℝ := volume.restrict (Set.Icc L (L + 1))

theorem interval_prob (L : ℝ) : IsProbabilityMeasure (intervalLaw L) := by
  constructor
  simp [intervalLaw, Real.volume_Icc]

theorem interval_ac (L : ℝ) : intervalLaw L ≪ volume :=
  Measure.restrict_le_self.absolutelyContinuous

theorem interval_bound (L : ℝ) (hL : 0 ≤ L) : mass (intervalLaw L) ≤ 1 / (1 + L) := by
  let := interval_prob L
  have hs : ∀ᵐ x ∂(intervalLaw L), x ∈ Set.Icc L (L + 1) :=
    ae_restrict_mem measurableSet_Icc
  have hw : ∀ᵐ x ∂(intervalLaw L), weight x ≤ 1 / (1 + L) := by
    filter_upwards [hs] with x hx
    unfold weight
    rw [abs_of_nonneg (hL.trans hx.1)]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [hx.1])
  simpa [mass] using integral_mono_ae (weight_integrable (intervalLaw L))
    (integrable_const (1 / (1 + L))) hw

theorem better (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ≪ volume ∧
      cost target kernel ν < cost target kernel μ := by
  have hm := mass_pos μ
  let L := 1 / mass μ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let := interval_prob L
  refine ⟨intervalLaw L, inferInstance, interval_ac L, ?_⟩
  have hstrict : 1 / (1 + L) < mass μ := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 + L)).2
    have hprod : mass μ * (1 / mass μ) = 1 := by field_simp [ne_of_gt hm]
    dsimp [L]
    nlinarith [hprod]
  rw [cost_eq, cost_eq]
  linarith [interval_bound L hL.le]

end MO37363

open MO37363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37363.main) := by
  intro h
  obtain ⟨μ, hμ, _, hmin⟩ := h target kernel target_prob kernel_prob kernel_continuous
  let := hμ
  obtain ⟨ν, hν, hac, hlt⟩ := MO37363.better μ
  exact hlt.not_ge (hmin ν hν hac)
