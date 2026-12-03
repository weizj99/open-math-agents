import OMAStatements.S_mo_122273

-- Problem: Moment of Inertia of a Polygon
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_122273.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS122273

open MeasureTheory Set

/-- The standard simplex in the parameter plane. -/
def S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma measurableSet_S : MeasurableSet S := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1} := measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  exact h1.inter (h2.inter h3)

lemma hasDerivAt_poly (k1 k2 k3 k4 x : ℝ) :
    HasDerivAt (fun x : ℝ => k1 * x + k2 * x ^ 2 + k3 * x ^ 3 + k4 * x ^ 4)
      (k1 + 2 * k2 * x + 3 * k3 * x ^ 2 + 4 * k4 * x ^ 3) x := by
  have h1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id' x
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * x ^ 3) x := by simpa using hasDerivAt_pow 4 x
  have h := (((h1.const_mul k1).add (h2.const_mul k2)).add (h3.const_mul k3)).add (h4.const_mul k4)
  exact h.congr_deriv (by ring)

lemma integral_poly (k1 k2 k3 k4 u v : ℝ) :
    ∫ t in u..v, (k1 + 2 * k2 * t + 3 * k3 * t ^ 2 + 4 * k4 * t ^ 3) =
      (k1 * v + k2 * v ^ 2 + k3 * v ^ 3 + k4 * v ^ 4) -
        (k1 * u + k2 * u ^ 2 + k3 * u ^ 3 + k4 * u ^ 4) := by
  have hc : Continuous (fun t : ℝ => k1 + 2 * k2 * t + 3 * k3 * t ^ 2 + 4 * k4 * t ^ 3) := by
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => k1 * x + k2 * x ^ 2 + k3 * x ^ 3 + k4 * x ^ 4)
    (fun t _ => hasDerivAt_poly k1 k2 k3 k4 t) (hc.intervalIntegrable _ _)

lemma simplex_integral (a b c : ℝ) :
    ∫ p in S, (a * p.1 ^ 2 + b * (p.1 * p.2) + c * p.2 ^ 2) = a / 12 + b / 24 + c / 12 := by
  set f : ℝ × ℝ → ℝ := fun p => a * p.1 ^ 2 + b * (p.1 * p.2) + c * p.2 ^ 2 with hf
  have hfc : Continuous f := by fun_prop
  have hint : Integrable (S.indicator f) (volume : Measure (ℝ × ℝ)) := by
    rw [integrable_indicator_iff measurableSet_S]
    have h : IntegrableOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) volume :=
      hfc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine h.mono_set ?_
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
    simp only [mem_prod, mem_Icc] at *
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  have hin : ∀ s : ℝ, ∫ t, S.indicator f (s, t) =
      (Icc (0:ℝ) 1).indicator
        (fun s => a * s ^ 2 * (1 - s) + b * s * (1 - s) ^ 2 / 2 + c * (1 - s) ^ 3 / 3) s := by
    intro s
    by_cases hs : s ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hs]
      have h : ∀ t, S.indicator f (s, t) = (Icc (0:ℝ) (1 - s)).indicator (fun t => f (s, t)) t := by
        intro t
        by_cases ht : t ∈ Icc (0:ℝ) (1 - s)
        · rw [indicator_of_mem ht, indicator_of_mem]
          exact ⟨hs.1, ht.1, by linarith [ht.2]⟩
        · rw [indicator_of_notMem ht, indicator_of_notMem]
          rintro ⟨_, h2, h3⟩
          exact ht ⟨h2, by linarith⟩
      simp_rw [h]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hs.2])]
      have e : ∀ t ∈ uIcc (0:ℝ) (1 - s), f (s, t) =
          a * s ^ 2 + 2 * (b * s / 2) * t + 3 * (c / 3) * t ^ 2 + 4 * 0 * t ^ 3 := by
        intro t _
        simp only [hf]
        ring
      rw [intervalIntegral.integral_congr e, integral_poly]
      ring
    · rw [indicator_of_notMem hs]
      have h : ∀ t, S.indicator f (s, t) = 0 := by
        intro t
        apply indicator_of_notMem
        rintro ⟨h1, h2, h3⟩
        exact hs ⟨h1, by linarith⟩
      simp [h]
  rw [← integral_indicator measurableSet_S]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  simp_rw [hin]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ s ∈ uIcc (0:ℝ) 1,
      a * s ^ 2 * (1 - s) + b * s * (1 - s) ^ 2 / 2 + c * (1 - s) ^ 3 / 3 =
        c / 3 + 2 * ((b / 2 - c) / 2) * s + 3 * ((a - b + c) / 3) * s ^ 2 +
          4 * ((-a + b / 2 - c / 3) / 4) * s ^ 3 := by
    intro s _
    ring
  rw [intervalIntegral.integral_congr e, integral_poly]
  ring

end LTS122273

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro P₁ P₂
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![P₁.1, P₂.1; P₁.2, P₂.2] with hLdef
  have hL : ∀ p : ℝ × ℝ, L p = (P₁.1 * p.1 + P₂.1 * p.2, P₁.2 * p.1 + P₂.2 * p.2) :=
    fun p => Matrix.toLin_finTwoProd_apply _ _ _ _ p
  have hdet : LinearMap.det L = P₁.1 * P₂.2 - P₁.2 * P₂.1 := by
    rw [hLdef, LinearMap.det_toLin, Matrix.det_fin_two_of]
    ring
  have htri : OMA.S_mo_122273.triangle P₁ P₂ = L '' LTS122273.S := by
    ext x
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      refine ⟨(s, t), ⟨hs, ht, hst⟩, ?_⟩
      rw [hL]
      ext <;> simp <;> ring
    · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
      refine ⟨s, t, hs, ht, hst, ?_⟩
      rw [hL]
      ext <;> simp <;> ring
  by_cases hd : P₁.1 * P₂.2 - P₁.2 * P₂.1 = 0
  · have hvol : (volume : Measure (ℝ × ℝ)) (L '' LTS122273.S) = 0 := by
      rw [Measure.addHaar_image_linearMap, hdet, hd]
      simp
    rw [htri, setIntegral_measure_zero _ hvol, hd]
    simp
  · have hinj : Set.InjOn L LTS122273.S := by
      intro x _ y _ hxy
      rw [hL, hL] at hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      simp only at h1 h2
      have e1 : (P₁.1 * P₂.2 - P₁.2 * P₂.1) * (x.1 - y.1) = 0 := by
        linear_combination P₂.2 * h1 - P₂.1 * h2
      have e2 : (P₁.1 * P₂.2 - P₁.2 * P₂.1) * (x.2 - y.2) = 0 := by
        linear_combination P₁.1 * h2 - P₁.2 * h1
      have f1 := (mul_eq_zero.mp e1).resolve_left hd
      have f2 := (mul_eq_zero.mp e2).resolve_left hd
      exact Prod.ext (by linarith) (by linarith)
    have key := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ))
      LTS122273.measurableSet_S
      (fun x _ => (LinearMap.toContinuousLinearMap L).hasFDerivWithinAt)
      (by simpa using hinj) (fun x : ℝ × ℝ => x.1 ^ 2 + x.2 ^ 2)
    simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.det,
      LinearMap.coe_toContinuousLinearMap, hdet, smul_eq_mul] at key
    rw [htri, key]
    have e : ∀ p ∈ LTS122273.S,
        |P₁.1 * P₂.2 - P₁.2 * P₂.1| * ((L p).1 ^ 2 + (L p).2 ^ 2) =
          (|P₁.1 * P₂.2 - P₁.2 * P₂.1| * (P₁.1 ^ 2 + P₁.2 ^ 2)) * p.1 ^ 2 +
            (|P₁.1 * P₂.2 - P₁.2 * P₂.1| * (2 * (P₁.1 * P₂.1 + P₁.2 * P₂.2))) * (p.1 * p.2) +
            (|P₁.1 * P₂.2 - P₁.2 * P₂.1| * (P₂.1 ^ 2 + P₂.2 ^ 2)) * p.2 ^ 2 := by
      intro p _
      rw [hL]
      ring
    rw [setIntegral_congr_fun LTS122273.measurableSet_S e, LTS122273.simplex_integral]
    ring
