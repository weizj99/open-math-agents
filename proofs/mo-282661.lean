import OMAStatements.S_mo_282661

-- Problem: Uniqueness of a stationary measure for a simple ODE
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_282661.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo282661

open MeasureTheory

/-- The explicit flow of `y' = y - y^3`. -/
noncomputable def Y (x t : ℝ) : ℝ :=
  x * Real.exp t / Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1))

lemma D_pos (x t : ℝ) (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * (Real.exp (2 * t) - 1) := by
  have h1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have h2 : 0 ≤ x ^ 2 * (Real.exp (2 * t) - 1) := mul_nonneg (sq_nonneg x) (by linarith)
  linarith

lemma hasDeriv (x t : ℝ) (ht : 0 ≤ t) : HasDerivAt (Y x) (Y x t - (Y x t) ^ 3) t := by
  have hD := D_pos x t ht
  have h1 : HasDerivAt (fun s => x * Real.exp s) (x * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul x
  have h0 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun s => 1 + x ^ 2 * (Real.exp (2 * s) - 1))
      (x ^ 2 * (Real.exp (2 * t) * 2)) t :=
    ((h0.exp.sub_const 1).const_mul (x ^ 2)).const_add 1
  have h3 := h2.sqrt hD.ne'
  have hne : Real.sqrt (1 + x ^ 2 * (Real.exp (2 * t) - 1)) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have h4 := h1.div h3 hne
  have hexp : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [show (2 : ℝ) * t = t + t by ring, Real.exp_add]; ring
  have h5 : HasDerivAt (Y x) _ t := h4
  convert h5 using 1
  simp only [Y]
  rw [hexp] at hne ⊢
  generalize Real.sqrt (1 + x ^ 2 * (Real.exp t ^ 2 - 1)) = s at hne ⊢
  field_simp

lemma cont : Continuous (fun x : ℝ => Y x 1) := by
  unfold Y
  refine Continuous.div (by fun_prop) (by fun_prop) (fun x => ?_)
  exact (Real.sqrt_pos.2 (D_pos x 1 zero_le_one)).ne'

lemma hE : (2 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith

lemma hE2 : Real.exp (2 * 1) = Real.exp 1 * Real.exp 1 := by
  rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, Real.exp_add]

lemma Y_one : Y 1 1 = 1 := by
  have h := hE
  unfold Y
  rw [hE2, show (1 : ℝ) + 1 ^ 2 * (Real.exp 1 * Real.exp 1 - 1) = Real.exp 1 * Real.exp 1 by ring,
    Real.sqrt_mul_self (by linarith)]
  field_simp

lemma Y_three : Y 3 1 < 2 := by
  have h := hE
  have hD := D_pos 3 1 zero_le_one
  unfold Y
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hD), hE2]
  set s := Real.sqrt (1 + 3 ^ 2 * (Real.exp 1 * Real.exp 1 - 1)) with hs
  have : 3 * Real.exp 1 / 2 < s := by
    rw [hs, Real.lt_sqrt (by linarith)]
    nlinarith
  linarith

lemma Y_neg : Y (-1 / 2) 1 < -6 / 10 := by
  have h := hE
  have hD := D_pos (-1 / 2) 1 zero_le_one
  unfold Y
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hD), hE2]
  have : Real.sqrt (1 + (-1 / 2) ^ 2 * (Real.exp 1 * Real.exp 1 - 1)) < 5 * Real.exp 1 / 6 := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

lemma Y_zero : Y 0 1 = 0 := by
  simp [Y]

lemma dirac_ne {p q : ℝ} (h : p ≠ q) : Measure.dirac p ≠ Measure.dirac q := by
  intro heq
  have := congrArg (fun m : Measure ℝ => m {q}) heq
  simp [Set.indicator, h] at this

end Mo282661

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_282661.main := by
  refine ⟨Mo282661.Y, fun x => by simp [Mo282661.Y], Mo282661.hasDeriv, fun ε hε => ?_⟩
  refine ⟨min (ε / 2) (1 / 10), by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  set c : ℝ := min (ε / 2) (1 / 10) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 10 := min_le_right _ _
  have hT : Continuous (fun x : ℝ => Mo282661.Y x 1 + c) := Mo282661.cont.add continuous_const
  have hg : Continuous (fun x : ℝ => Mo282661.Y x 1 + c - x) := hT.sub continuous_id
  have h1 := Mo282661.Y_one
  have h3 := Mo282661.Y_three
  have hn := Mo282661.Y_neg
  have hz := Mo282661.Y_zero
  obtain ⟨q, hq, hqe⟩ := intermediate_value_Icc (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
    hg.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨p, hp, hpe⟩ := intermediate_value_Icc' (show (1 : ℝ) ≤ 3 by norm_num)
    hg.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  have hqf : Mo282661.Y q 1 + c = q := by
    have : Mo282661.Y q 1 + c - q = 0 := hqe
    linarith
  have hpf : Mo282661.Y p 1 + c = p := by
    have : Mo282661.Y p 1 + c - p = 0 := hpe
    linarith
  have hpq : p ≠ q := by
    have := hq.2
    have := hp.1
    linarith
  refine ⟨Measure.dirac p, Measure.dirac q, inferInstance, inferInstance,
    Mo282661.dirac_ne hpq, ?_, ?_⟩
  · rw [Measure.map_dirac' hT.measurable, hpf]
  · rw [Measure.map_dirac' hT.measurable, hqf]
