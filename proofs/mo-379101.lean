import OMAStatements.S_mo_379101

-- Problem: mo-379101
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_379101.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open Set MeasureTheory

namespace MO379101

theorem inverseSquare_continuous (s : ℝ) :
    ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Icc 1 s) := by
  apply continuousOn_const.div (continuousOn_id.pow 2)
  intro t ht
  exact pow_ne_zero 2 (by linarith [ht.1] : t ≠ 0)

theorem inverseSquare_mass {s : ℝ} (hs : 1 ≤ s) :
    (∫ t in (1 : ℝ)..s, 1 / t ^ 2) ≤ 1 := by
  have hd (t : ℝ) (ht : t ∈ uIcc 1 s) :
      HasDerivAt (fun x : ℝ => -(x⁻¹)) (1 / t ^ 2) t := by
    rw [uIcc_of_le hs] at ht
    have hne : t ≠ 0 := by linarith [ht.1]
    simpa only [one_div, neg_neg] using! (hasDerivAt_inv hne).fun_neg
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((inverseSquare_continuous s).intervalIntegrable_of_Icc hs)
  rw [hi]
  simp only [inv_one, sub_neg_eq_add]
  linarith [inv_nonneg.mpr (show 0 ≤ s by linarith)]

theorem kernel_product {α s t : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (ht : 1 ≤ t) (hts : t ≤ s) :
    (α ^ 2 + Real.exp (-(s - t))) * (α ^ 2 + Real.exp (-t)) ≤
      3 * (α ^ 2 + Real.exp (-s)) := by
  have hb : α ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have h₁ : Real.exp (-(s - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₂ : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he : Real.exp (-(s - t)) * Real.exp (-t) = Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith only [he, Real.exp_pos (-s), mul_le_mul_of_nonneg_left hb (sq_nonneg α),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg α), mul_le_mul_of_nonneg_left h₂ (sq_nonneg α)]

theorem kernel_integral {α s m : ℝ} {Y : ℝ → ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hs : 1 ≤ s) (hm : 0 ≤ m) (hY : ContinuousOn Y (Ici 1))
    (hbound : ∀ t ∈ Icc 1 s, Y t ≤ m * ((α ^ 2 + Real.exp (-t)) / t ^ 2)) :
    (∫ t in (1 : ℝ)..s, (α ^ 2 + Real.exp (-(s - t))) * Y t) ≤
      3 * m * (α ^ 2 + Real.exp (-s)) := by
  let k := 3 * m * (α ^ 2 + Real.exp (-s))
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hc : ContinuousOn (fun t : ℝ => α ^ 2 + Real.exp (-(s - t))) (Icc 1 s) := by
    fun_prop
  have hL : IntervalIntegrable (fun t => (α ^ 2 + Real.exp (-(s - t))) * Y t) volume 1 s := (hc.mul (hY.mono (fun _ hx => hx.1))).intervalIntegrable_of_Icc hs
  have hR : ContinuousOn (fun t : ℝ => k * (1 / t ^ 2)) (Icc 1 s) :=
    continuousOn_const.mul (inverseSquare_continuous s)
  calc
    _ ≤ ∫ t in (1 : ℝ)..s, k * (1 / t ^ 2) := by
      apply intervalIntegral.integral_mono_on hs hL (hR.intervalIntegrable_of_Icc hs)
      intro t ht
      calc
        _ ≤ (α ^ 2 + Real.exp (-(s - t))) * (m * ((α ^ 2 + Real.exp (-t)) / t ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)
        _ = (m * (1 / t ^ 2)) * ((α ^ 2 + Real.exp (-(s - t))) * (α ^ 2 + Real.exp (-t))) := by ring
        _ ≤ (m * (1 / t ^ 2)) * (3 * (α ^ 2 + Real.exp (-s))) :=
          mul_le_mul_of_nonneg_left (kernel_product ha ha' ht.1 ht.2) (by positivity)
        _ = _ := by dsimp [k]; ring
    _ = k * (∫ t in (1 : ℝ)..s, 1 / t ^ 2) := intervalIntegral.integral_const_mul _ _
    _ ≤ k * 1 := mul_le_mul_of_nonneg_left (inverseSquare_mass hs) hk
    _ = _ := mul_one k

end MO379101

theorem OMA.solution : type_of% @OMA.S_mo_379101.main := by
  intro C hC
  refine ⟨2 * C, by positivity, ?_⟩
  intro α ha ha' Y hY hYnon hineq T hT
  let W : ℝ → ℝ := fun t => (α ^ 2 + Real.exp (-t)) / t ^ 2
  have hW (t : ℝ) (ht : 1 ≤ t) : 0 < W t := by
    have htpos : 0 < t := by linarith
    dsimp [W]
    positivity
  have hcW : ContinuousOn W (Icc 1 T) := by
    unfold W
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro t ht
    exact pow_ne_zero 2 (by linarith [ht.1] : t ≠ 0)
  have hcQ : ContinuousOn (fun t => Y t / W t) (Icc 1 T) :=
    (hY.mono (fun _ hx => hx.1)).div hcW (fun t ht => (hW t ht.1).ne')
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hcQ
  let m := Y s / W s
  have hm : 0 ≤ m := div_nonneg (hYnon s hs.1) (hW s hs.1).le
  have hbound (t : ℝ) (ht : t ∈ Icc 1 T) : Y t ≤ m * W t :=
    (div_le_iff₀ (hW t ht.1)).mp (isMaxOn_iff.mp hmax t ht)
  have hi := MO379101.kernel_integral ha ha' hs.1 hm hY
    (fun t ht => hbound t ⟨ht.1, ht.2.trans hs.2⟩)
  have hS : 0 < s := by linarith [hs.1]
  have hscaled := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 / (100 * s ^ 2) by positivity)
  have hcoef : 1 / (100 * s ^ 2) * (3 * m * (α ^ 2 + Real.exp (-s))) =
      (3 / 100 * m) * W s := by
    dsimp [W]
    field_simp [hS.ne']
  rw [hcoef] at hscaled
  have hgiven := hineq s hs.1
  change Y s - _ ≤ C * W s * Y 1 at hgiven
  have hself : Y s ≤ (C * Y 1 + 3 / 100 * m) * W s := by
    linarith only [hgiven, hscaled]
  have habs : m ≤ C * Y 1 + 3 / 100 * m := (div_le_iff₀ (hW s hs.1)).mpr hself
  have hCY := mul_nonneg hC.le (hYnon 1 le_rfl)
  have hm' : m ≤ 2 * (C * Y 1) := by linarith only [habs, hCY]
  calc
    Y T ≤ m * W T := hbound T ⟨hT, le_rfl⟩
    _ ≤ (2 * (C * Y 1)) * W T := mul_le_mul_of_nonneg_right hm' (hW T hT).le
    _ = _ := by change _ = 2 * C * W T * Y 1; ring

