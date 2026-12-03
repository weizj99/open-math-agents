import OMAStatements.S_mo_478650

-- Problem: Looking for the eigenfunctions of the operator $T$ on $L_2(\mathbb R^+)$ defined by $Tf(x)=\int_0^\infty e^{-(x+y)^2/2}f(y)\,dy$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_478650.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace GaussianKernelEigen

open MeasureTheory Set

/-- The integrand `e^{-(x+y)²/2} e^{-y²/2}`. -/
noncomputable def F (x y : ℝ) : ℝ := Real.exp (-(x + y) ^ 2 / 2) * Real.exp (-y ^ 2 / 2)

lemma F_cont (x : ℝ) : Continuous (F x) := by
  unfold F; fun_prop

lemma F_pos (x y : ℝ) : 0 < F x y := by
  unfold F; positivity

lemma F_int (x : ℝ) (hx : 0 ≤ x) : IntegrableOn (F x) (Ioi 0) := by
  have h0 : Integrable (fun y : ℝ => Real.exp (-1 * y ^ 2)) :=
    integrable_exp_neg_mul_sq one_pos
  refine Integrable.mono' h0.integrableOn (F_cont x).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
  have hy' : (0 : ℝ) < y := hy
  rw [Real.norm_eq_abs, abs_of_pos (F_pos x y)]
  unfold F
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  nlinarith [mul_nonneg hx hy'.le, sq_nonneg x]

/-- For `y > 0`, `e^{-1/2} F(0,y) > F(1,y)`. -/
lemma gap_pos (y : ℝ) (hy : 0 < y) : 0 < Real.exp (-1 / 2) * F 0 y - F 1 y := by
  unfold F
  rw [← mul_assoc, ← sub_mul, ← Real.exp_add]
  apply mul_pos _ (Real.exp_pos _)
  rw [sub_pos]
  apply Real.exp_lt_exp.2
  nlinarith

lemma gap_integral_pos :
    0 < ∫ y in Ioi (0 : ℝ), (Real.exp (-1 / 2) * F 0 y - F 1 y) := by
  have hint : IntegrableOn (fun y => Real.exp (-1 / 2) * F 0 y - F 1 y) (Ioi 0) :=
    ((F_int 0 le_rfl).const_mul _).sub (F_int 1 zero_le_one)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun y => Real.exp (-1 / 2) * F 0 y - F 1 y) :=
    (ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun y hy => (gap_pos y hy).le)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun y => Real.exp (-1 / 2) * F 0 y - F 1 y) :=
    fun y hy => (gap_pos y hy).ne'
  rw [Measure.restrict_apply' measurableSet_Ioi, inter_eq_self_of_subset_right hsub]
  simp

end GaussianKernelEigen

open MeasureTheory Set GaussianKernelEigen in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478650.main) := by
  rintro ⟨μ, h⟩
  have h0 : ∫ y in Ioi (0 : ℝ), F 0 y = μ * Real.exp (-(0 : ℝ) ^ 2 / 2) := h 0 le_rfl
  have h1 : ∫ y in Ioi (0 : ℝ), F 1 y = μ * Real.exp (-(1 : ℝ) ^ 2 / 2) := h 1 zero_le_one
  have key := gap_integral_pos
  rw [integral_sub ((F_int 0 le_rfl).const_mul _) (F_int 1 zero_le_one),
    integral_const_mul, h0, h1] at key
  have e0 : Real.exp (-(0 : ℝ) ^ 2 / 2) = 1 := by norm_num
  have e1 : (-(1 : ℝ) ^ 2 / 2) = -1 / 2 := by norm_num
  rw [e0, e1] at key
  have : Real.exp (-1 / 2) * (μ * 1) - μ * Real.exp (-1 / 2) = 0 := by ring
  linarith
