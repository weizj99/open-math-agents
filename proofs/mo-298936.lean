import OMAStatements.S_mo_298936

-- Problem: mo-298936
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_298936.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set
open OMA.S_mo_298936

namespace MO298936

theorem kernel_initial (ε : ℝ) : kernel ε 0 = (0, 1) := by
  simp [kernel]

theorem kernel_derivative (ε t : ℝ) :
    HasDerivAt (kernel ε)
      (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (-ε * x))
      (Real.exp (-ε * t) * (-ε)) t := by
    simpa using (((hasDerivAt_id t).const_mul (-ε)).exp)
  change HasDerivAt (fun x : ℝ => (x * Real.exp (-ε * x), Real.exp (-ε * x)))
    (-ε * (t * Real.exp (-ε * t)) + Real.exp (-ε * t), -ε * Real.exp (-ε * t)) t
  convert (((hasDerivAt_id t).mul he).prodMk he) using 1
  · rfl
  · apply Prod.ext <;> dsimp <;> ring

theorem local_response_bound {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : Integrable f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖response ε f t‖ ≤ ∫ s in 0..t, |f s| := by
  have component (g : ℝ → ℝ) (hg : ∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ 1) :
      ‖∫ s in 0..t, f s * g (t - s)‖ ≤ ∫ s in 0..t, |f s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ hf.abs.intervalIntegrable
    apply Filter.Eventually.of_forall
    intro s hs
    have hu : t - s ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hg _ hu) (abs_nonneg (f s))
  have he (u : ℝ) (hu : 0 ≤ u) : Real.exp (-ε * u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hu)
  change max ‖∫ s in 0..t, f s * ((t-s) * Real.exp (-ε * (t-s)))‖
      ‖∫ s in 0..t, f s * Real.exp (-ε * (t-s))‖ ≤ _
  apply max_le
  · apply component (fun u => u * Real.exp (-ε * u))
    intro u hu
    rw [abs_of_nonneg (mul_nonneg hu.1 (Real.exp_pos _).le)]
    simpa using mul_le_mul hu.2 (he u hu.1) (Real.exp_pos _).le zero_le_one
  · apply component (fun u => Real.exp (-ε * u))
    intro u hu
    simpa [abs_of_pos (Real.exp_pos _)] using he u hu.1

theorem input_integrable : Integrable input := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
    intervalIntegrable_const

theorem input_mass : (∫ s in Ioi (0 : ℝ), |input s|) = 1 := by
  have hnonneg (s : ℝ) : 0 ≤ input s := by
    by_cases h : s ∈ Ioc (0 : ℝ) 1 <;> simp [input, h]
  simp only [abs_of_nonneg (hnonneg _)]
  rw [input, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (fun x hx => hx.1),
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  simp

theorem first_component_lower {t : ℝ} (ht : 1 < t) :
    (t - 1) * Real.exp (-1) ≤ (response (1/t) input t).1 := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  let g (s : ℝ) := (t - s) * Real.exp (-(1/t) * (t - s))
  have hcut : (fun s => input s * (kernel (1/t) (t-s)).1) =
      (Ioc (0 : ℝ) 1).indicator g := by
    funext s
    by_cases h : s ∈ Ioc (0 : ℝ) 1 <;> simp [input, kernel, g, h]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioc 0 t := fun _ h => ⟨h.1, h.2.trans ht.le⟩
  change _ ≤ ∫ s in 0..t, input s * (kernel (1/t) (t-s)).1
  rw [intervalIntegral.integral_of_le ht0.le, hcut, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr hsub, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  calc
    _ = ∫ s in (0 : ℝ)..1, (t - 1) * Real.exp (-1) := by simp
    _ ≤ _ := by
      have hg : Continuous g := by dsimp [g]; fun_prop
      apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hg.intervalIntegrable 0 1)
      intro s hs
      have hratio : (t - s) / t ≤ 1 := (div_le_one ht0).mpr (sub_le_self t hs.1)
      have hexp : (-1 : ℝ) ≤ -(1/t) * (t - s) := calc
        -1 ≤ -((t-s)/t) := neg_le_neg hratio
        _ = _ := by ring
      exact mul_le_mul (sub_le_sub_left hs.2 t) (Real.exp_le_exp.mpr hexp)
        (Real.exp_pos _).le (sub_nonneg.mpr (hs.2.trans ht.le))

theorem unbounded_response (K : ℝ) :
    ∃ ε t : ℝ, 0 < ε ∧ 1 < t ∧ K < ‖response ε input t‖ := by
  let t := 2 + |K| * Real.exp 1
  have ht : 1 < t := by
    dsimp [t]
    linarith [mul_nonneg (abs_nonneg K) (Real.exp_pos 1).le]
  refine ⟨1/t, t, one_div_pos.mpr (lt_trans zero_lt_one ht), ht, ?_⟩
  have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have hb : (t-1) * Real.exp (-1) = |K| + Real.exp (-1) := by
    dsimp [t]
    linear_combination |K| * he
  calc
    K ≤ |K| := le_abs_self K
    _ < (t-1) * Real.exp (-1) := by rw [hb]; linarith [Real.exp_pos (-1)]
    _ ≤ (response (1/t) input t).1 := first_component_lower ht
    _ ≤ ‖(response (1/t) input t).1‖ := le_abs_self _
    _ ≤ ‖response (1/t) input t‖ := le_max_left _ _

end MO298936

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  refine ⟨?_, MO298936.input_integrable, MO298936.input_mass, MO298936.unbounded_response⟩
  intro ε hε
  refine ⟨MO298936.kernel_initial ε, MO298936.kernel_derivative ε, ?_⟩
  intro f hf t ht
  exact MO298936.local_response_bound hε f hf ht
