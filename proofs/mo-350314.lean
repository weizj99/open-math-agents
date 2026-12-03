import OMAStatements.S_mo_350314

-- Problem: Approximate Multivariate Gaussian Integration by Parts
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_350314.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof of mo-350314. Write `L = f'(0)`, `c = E[Z_i Z]`, `R(z) = f(z) - f(0) - L z`.
Mean value inequality twice: `‖f'(z) - L‖ ≤ M ‖z‖` and `|R(z)| ≤ M ‖z‖ ^ 2`.
With `E Z = 0`: `E[Z_i f(Z)] = L c + E[Z_i R(Z)]`, `E[f'(Z) c] = L c + E[(f'(Z) - L) c]`.
The two errors are at most `M E‖Z‖^3` and `M ‖c‖ E‖Z‖ ≤ M E‖Z‖^2 E‖Z‖ ≤ M E‖Z‖^3`.
-/

namespace Mo350314

open MeasureTheory

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma coord_le {n : ℕ} (z : V n) (i : Fin n) : |z i| ≤ ‖z‖ := by
  have h := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using h

lemma fderiv_sub_le {n : ℕ} (f : V n → ℝ) (M : ℝ) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (z : V n) :
    ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ M * ‖z‖ := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun x _ => hd.differentiableAt) (fun x _ => hM x) convex_univ
    (Set.mem_univ (0 : V n)) (Set.mem_univ z)
  simpa using h

lemma taylor_le {n : ℕ} (f : V n → ℝ) (M : ℝ) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (z : V n) :
    |f z - f 0 - fderiv ℝ f 0 z| ≤ M * ‖z‖ * ‖z‖ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (hM 0)
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  let h : V n → ℝ := fun x => f x - fderiv ℝ f 0 x
  have hh : ∀ x, HasFDerivAt h (fderiv ℝ f x - fderiv ℝ f 0) x := fun x =>
    (hdf x).hasFDerivAt.sub (fderiv ℝ f 0).hasFDerivAt
  have hb : ∀ x ∈ Metric.closedBall (0 : V n) ‖z‖,
      ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ M * ‖z‖ := by
    intro x hx
    refine (fderiv_sub_le f M hf hM x).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa using hx) hM0
  have key := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hh x).hasFDerivWithinAt) hb (convex_closedBall _ _)
    (x := 0) (y := z) (by simp) (by simp)
  have e : h z - h 0 = f z - f 0 - fderiv ℝ f 0 z := by
    simp only [h, map_zero]; ring
  rw [e, Real.norm_eq_abs, sub_zero] at key
  exact key

theorem main' (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → V n) (f : V n → ℝ) (M : ℝ)
    (hZ : MemLp Z 3 μ) (hmean : (∫ ω, Z ω ∂μ) = 0) (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M) (i : Fin n) :
    |(∫ ω, Z ω i * f (Z ω) ∂μ) -
        (∫ ω, fderiv ℝ f (Z ω) (∫ s, (Z s i) • Z s ∂μ) ∂μ)| ≤
      2 * M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (hM 0)
  have hZm : AEStronglyMeasurable Z μ := hZ.1
  have hX3 : Integrable (fun ω => ‖Z ω‖ ^ 3) μ := by
    have h := MemLp.integrable_norm_pow (p := 3) (by exact_mod_cast hZ) (by norm_num)
    exact h
  have hZ2 : MemLp Z 2 μ := hZ.mono_exponent (by norm_num)
  have hX2 : Integrable (fun ω => ‖Z ω‖ ^ 2) μ := by
    have h := MemLp.integrable_norm_pow (p := 2) (by exact_mod_cast hZ2) (by norm_num)
    exact h
  have hZ1 : Integrable Z μ :=
    memLp_one_iff_integrable.1 (hZ.mono_exponent (by norm_num))
  have hX1 : Integrable (fun ω => ‖Z ω‖) μ := hZ1.norm
  set c : V n := ∫ s, (Z s i) • Z s ∂μ with hc
  set L : V n →L[ℝ] ℝ := fderiv ℝ f 0 with hL
  have hcoordm : AEStronglyMeasurable (fun ω => Z ω i) μ :=
    (EuclideanSpace.proj i : V n →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hZm
  have hZi : Integrable (fun ω => Z ω i) μ :=
    hX1.mono' hcoordm (ae_of_all _ fun ω => by simpa using coord_le (Z ω) i)
  have hZiZb : ∀ ω, ‖Z ω i • Z ω‖ ≤ ‖Z ω‖ ^ 2 := fun ω => by
    rw [norm_smul, sq, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (coord_le _ _) (norm_nonneg _)
  have hZiZ : Integrable (fun ω => Z ω i • Z ω) μ :=
    hX2.mono' (hcoordm.smul hZm) (ae_of_all _ hZiZb)
  have hZi0 : ∫ ω, Z ω i ∂μ = 0 := by
    have h := (EuclideanSpace.proj i : V n →L[ℝ] ℝ).integral_comp_comm hZ1
    rw [hmean] at h
    simpa using h
  have hLc : ∫ ω, L (Z ω i • Z ω) ∂μ = L c := L.integral_comp_comm hZiZ
  -- remainder term
  let R : V n → ℝ := fun z => f z - f 0 - L z
  have hfc : Continuous f := hf.continuous
  have hRc : Continuous R := (hfc.sub continuous_const).sub L.continuous
  have hRm : AEStronglyMeasurable (fun ω => Z ω i * R (Z ω)) μ :=
    hcoordm.mul (hRc.comp_aestronglyMeasurable hZm)
  have hRb : ∀ ω, ‖Z ω i * R (Z ω)‖ ≤ M * ‖Z ω‖ ^ 3 := by
    intro ω
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := coord_le (Z ω) i
    have h2 : |R (Z ω)| ≤ M * ‖Z ω‖ * ‖Z ω‖ := taylor_le f M hf hM (Z ω)
    calc |Z ω i| * |R (Z ω)| ≤ ‖Z ω‖ * (M * ‖Z ω‖ * ‖Z ω‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ = M * ‖Z ω‖ ^ 3 := by ring
  have hRi : Integrable (fun ω => Z ω i * R (Z ω)) μ :=
    (hX3.const_mul M).mono' hRm (ae_of_all _ hRb)
  have hI1 : ‖∫ ω, Z ω i * R (Z ω) ∂μ‖ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hX3.const_mul M) (ae_of_all _ hRb)
  have hLi : Integrable (fun ω => L (Z ω i • Z ω)) μ := L.integrable_comp hZiZ
  have hA : ∫ ω, Z ω i * f (Z ω) ∂μ = L c + ∫ ω, Z ω i * R (Z ω) ∂μ := by
    have e : (fun ω => Z ω i * f (Z ω)) =
        fun ω => (f 0 * Z ω i + L (Z ω i • Z ω)) + Z ω i * R (Z ω) := by
      funext ω
      simp only [R, map_smul, smul_eq_mul]
      ring
    have hc1 : Integrable (fun ω => f 0 * Z ω i) μ := hZi.const_mul _
    have hc2 : Integrable (fun ω => f 0 * Z ω i + L (Z ω i • Z ω)) μ := hc1.add hLi
    rw [e, integral_add hc2 hRi, integral_add hc1 hLi, integral_const_mul, hZi0, hLc]
    ring
  -- derivative term
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  let D : Ω → ℝ := fun ω => (fderiv ℝ f (Z ω) - L) c
  have hDc : Continuous (fun z : V n => (fderiv ℝ f z - L) c) :=
    (hfd.sub continuous_const).clm_apply continuous_const
  have hDm : AEStronglyMeasurable D μ := hDc.comp_aestronglyMeasurable hZm
  have hDb : ∀ ω, ‖D ω‖ ≤ M * ‖c‖ * ‖Z ω‖ := fun ω => by
    calc ‖D ω‖ ≤ ‖fderiv ℝ f (Z ω) - L‖ * ‖c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖Z ω‖) * ‖c‖ :=
          mul_le_mul_of_nonneg_right (fderiv_sub_le f M hf hM _) (norm_nonneg _)
      _ = M * ‖c‖ * ‖Z ω‖ := by ring
  have hDi : Integrable D μ := (hX1.const_mul (M * ‖c‖)).mono' hDm (ae_of_all _ hDb)
  have hI2 : ‖∫ ω, D ω ∂μ‖ ≤ M * ‖c‖ * ∫ ω, ‖Z ω‖ ∂μ := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hX1.const_mul _) (ae_of_all _ hDb)
  have hB : ∫ ω, fderiv ℝ f (Z ω) c ∂μ = L c + ∫ ω, D ω ∂μ := by
    have e : (fun ω => fderiv ℝ f (Z ω) c) = fun ω => L c + D ω := by
      funext ω
      simp [D]
    rw [e, integral_add (integrable_const _) hDi]
    simp
  have hcn : ‖c‖ ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂μ :=
    norm_integral_le_of_norm_le hX2 (ae_of_all _ hZiZb)
  -- moment inequality E X * E X^2 ≤ E X^3
  have ha : 0 ≤ ∫ ω, ‖Z ω‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  have hmom : (∫ ω, ‖Z ω‖ ∂μ) * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤ ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    generalize hadef : (∫ ω, ‖Z ω‖ ∂μ) = a at ha
    have h0 : 0 ≤ ∫ ω, (‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2 - a ^ 2 * ‖Z ω‖ + a ^ 3) ∂μ :=
      integral_nonneg fun ω => by
        have e : ‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2 - a ^ 2 * ‖Z ω‖ + a ^ 3 =
            (‖Z ω‖ - a) ^ 2 * (‖Z ω‖ + a) := by ring
        rw [e]
        have := norm_nonneg (Z ω)
        positivity
    have k2 : Integrable (fun ω => a * ‖Z ω‖ ^ 2) μ := hX2.const_mul a
    have k1 : Integrable (fun ω => a ^ 2 * ‖Z ω‖) μ := hX1.const_mul (a ^ 2)
    have k3 : Integrable (fun ω => ‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2) μ := hX3.sub k2
    have k4 : Integrable (fun ω => ‖Z ω‖ ^ 3 - a * ‖Z ω‖ ^ 2 - a ^ 2 * ‖Z ω‖) μ := k3.sub k1
    rw [integral_add k4 (integrable_const _), integral_sub k3 k1,
      integral_sub hX3 k2, integral_const_mul, integral_const_mul,
      integral_const, hadef] at h0
    simp at h0
    nlinarith
  have hS : 0 ≤ ∫ ω, ‖Z ω‖ ^ 3 ∂μ := integral_nonneg (fun _ => by positivity)
  have h3 : M * ‖c‖ * ∫ ω, ‖Z ω‖ ∂μ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := by
    calc M * ‖c‖ * ∫ ω, ‖Z ω‖ ∂μ
        ≤ M * (∫ ω, ‖Z ω‖ ^ 2 ∂μ) * ∫ ω, ‖Z ω‖ ∂μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcn hM0) ha
      _ = M * ((∫ ω, ‖Z ω‖ ∂μ) * (∫ ω, ‖Z ω‖ ^ 2 ∂μ)) := by ring
      _ ≤ M * ∫ ω, ‖Z ω‖ ^ 3 ∂μ := mul_le_mul_of_nonneg_left hmom hM0
  rw [hA, hB]
  have e : L c + ∫ ω, Z ω i * R (Z ω) ∂μ - (L c + ∫ ω, D ω ∂μ) =
      (∫ ω, Z ω i * R (Z ω) ∂μ) - ∫ ω, D ω ∂μ := by ring
  rw [e]
  rw [Real.norm_eq_abs] at hI1 hI2
  have h4 := abs_sub (∫ ω, Z ω i * R (Z ω) ∂μ) (∫ ω, D ω ∂μ)
  linarith

end Mo350314

theorem OMA.solution : type_of% @OMA.S_mo_350314.main := by
  intro n Ω _ μ _ Z f M hZ hmean hf hM i
  exact Mo350314.main' n Ω μ Z f M hZ hmean hf hM i
