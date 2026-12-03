import OMAStatements.S_mo_98788

-- Problem: The spectrum of a Markov Operator and Invariant Measures
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_98788.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo98788
open MeasureTheory Filter Topology
open OMA.S_mo_98788

variable {S : Type*} [MeasurableSpace S]

/-- the expectation functional -/
noncomputable def I (ν : ProbabilityMeasure S) (f : Observables S) : ℝ :=
  ∫ x, value f x ∂(ν : Measure S)

lemma value_bound (f : Observables S) (x : S) : ‖value f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f.1 x

lemma value_meas (f : Observables S) : Measurable (fun x => value f x) := f.2

lemma value_int (ν : ProbabilityMeasure S) (f : Observables S) :
    Integrable (fun x => value f x) (ν : Measure S) :=
  Integrable.of_bound (value_meas f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall (value_bound f))

lemma I_bound (ν : ProbabilityMeasure S) (f : Observables S) : |I ν f| ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := (ν : Measure S))
    (Eventually.of_forall (value_bound f))
  simpa [I] using h

lemma I_add (ν : ProbabilityMeasure S) (f g : Observables S) :
    I ν (f + g) = I ν f + I ν g := by
  unfold I
  rw [← integral_add (value_int ν f) (value_int ν g)]
  rfl

lemma I_sub (ν : ProbabilityMeasure S) (f g : Observables S) :
    I ν (f - g) = I ν f - I ν g := by
  unfold I
  rw [← integral_sub (value_int ν f) (value_int ν g)]
  rfl

lemma I_smul (ν : ProbabilityMeasure S) (c : ℝ) (f : Observables S) :
    I ν (c • f) = c * I ν f := by
  unfold I
  rw [← integral_const_mul]
  rfl

section gen
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pow_apply_bound (D : E →L[ℝ] E) (g : E) (n : ℕ) :
    ‖(D ^ n) g‖ ≤ ‖D‖ ^ n * ‖g‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (D ^ (n + 1)) g = D ((D ^ n) g) := by rw [pow_succ']; rfl
    rw [e, pow_succ', mul_assoc]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem gcore (P Q R : E →L[ℝ] E) (J : ℝ → E → ℝ)
    (I_add : ∀ z f g, J z (f + g) = J z f + J z g)
    (I_sub : ∀ z f g, J z (f - g) = J z f - J z g)
    (I_smul : ∀ z (c : ℝ) f, J z (c • f) = c * J z f)
    (I_bound : ∀ z f, |J z f| ≤ ‖f‖)
    (hIR : ∀ z h, J z (R h) = J 0 h)
    (hgap : (1:ℝ) ∉ spectrum ℝ (P-R))
    (hstat : ∀ᶠ z in 𝓝 (0:ℝ), ∀ g : E, J z ((P+z • Q) g) = J z g)
    (g : E) :
    AnalyticAt ℝ (fun z => J z g) 0 ∧
      ∀ᶠ z in 𝓝 (0:ℝ),
        HasSum (fun n : ℕ => z^n * J 0 (((Q * Ring.inverse (1-P+R))^n) g)) (J z g) := by
  set N := Ring.inverse (1-P+R) with hN
  set D := Q * N with hD
  have hunit : IsUnit (1 - P + R) := by
    have h := spectrum.notMem_iff.mp hgap
    have e : (algebraMap ℝ (E →L[ℝ] E)) 1 - (P - R) = 1 - P + R := by
      rw [map_one]; abel
    rwa [e] at h
  have hAN : ∀ h : E, (1 - P + R) (N h) = h := by
    intro h
    have := Ring.mul_inverse_cancel _ hunit
    have h2 := congrArg (fun T : E →L[ℝ] E => T h) this
    simpa [hN] using h2
  -- one-step identity
  have step0 : ∀ z, (∀ g : E, J z ((P + z • Q) g) = J z g) →
      ∀ g : E, J z g = J 0 (N g) + z * J z (D g) := by
    intro z hz g
    have h1 := hz (N g)
    have e1 : (P + z • Q) (N g) = P (N g) + z • Q (N g) := rfl
    rw [e1, I_add, I_smul] at h1
    have h2 : J z ((1 - P + R) (N g)) = J z g := by rw [hAN]
    have e2 : (1 - P + R) (N g) = N g - P (N g) + R (N g) := rfl
    rw [e2, I_add, I_sub, hIR] at h2
    have e3 : D g = Q (N g) := rfl
    rw [e3]
    linarith
  have h00 : ∀ g : E, J 0 (N g) = J 0 g := by
    intro g
    have := step0 0 hstat.self_of_nhds g
    simp at this
    exact this.symm
  have step : ∀ z, (∀ g : E, J z ((P + z • Q) g) = J z g) →
      ∀ g : E, J z g = J 0 g + z * J z (D g) := by
    intro z hz g
    rw [step0 z hz g, h00]
  have iter : ∀ z, (∀ g : E, J z ((P + z • Q) g) = J z g) →
      ∀ m : ℕ, J z g = (∑ n ∈ Finset.range m, z ^ n * J 0 ((D ^ n) g))
        + z ^ m * J z ((D ^ m) g) := by
    intro z hz m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, step z hz ((D ^ m) g)]
      have : D ((D ^ m) g) = (D ^ (m + 1)) g := by rw [pow_succ']; rfl
      rw [this]
      ring
  have abound : ∀ n : ℕ, |J 0 ((D ^ n) g)| ≤ ‖D‖ ^ n * ‖g‖ :=
    fun n => (I_bound _ _).trans (pow_apply_bound D g n)
  -- the good neighbourhood
  have hρ : (0:ℝ) < 1 / (‖D‖ + 1) := by positivity
  have hball : ∀ᶠ z in 𝓝 (0:ℝ), |z| < 1 / (‖D‖ + 1) := by
    have := Metric.ball_mem_nhds (0:ℝ) hρ
    filter_upwards [this] with z hz
    simpa [Real.dist_eq] using hz
  have hsum : ∀ᶠ z in 𝓝 (0:ℝ),
      HasSum (fun n : ℕ => z ^ n * J 0 ((D ^ n) g)) (J z g) := by
    filter_upwards [hstat, hball] with z hz hzb
    have hq0 : 0 ≤ |z| * ‖D‖ := by positivity
    have hq1 : |z| * ‖D‖ < 1 := by
      have h1 : |z| * ‖D‖ ≤ |z| * (‖D‖ + 1) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg z); linarith
      have h2 : |z| * (‖D‖ + 1) < 1 := by
        rwa [lt_div_iff₀ (by positivity)] at hzb
      linarith
    have hgeo : Summable (fun n : ℕ => (|z| * ‖D‖) ^ n * ‖g‖) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_right _
    have hb : ∀ n : ℕ, ‖z ^ n * J 0 ((D ^ n) g)‖ ≤ (|z| * ‖D‖) ^ n * ‖g‖ := by
      intro n
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abound n) (by positivity)
    have hs : Summable (fun n : ℕ => z ^ n * J 0 ((D ^ n) g)) :=
      Summable.of_norm_bounded hgeo hb
    rw [hs.hasSum_iff_tendsto_nat]
    have hrem : Tendsto (fun m : ℕ => z ^ m * J z ((D ^ m) g)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun m : ℕ => (|z| * ‖D‖) ^ m * ‖g‖)
      · intro m
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((I_bound _ _).trans (pow_apply_bound D g m)) (by positivity)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖g‖
    have : (fun m : ℕ => ∑ n ∈ Finset.range m, z ^ n * J 0 ((D ^ n) g))
        = fun m : ℕ => J z g - z ^ m * J z ((D ^ m) g) := by
      funext m
      have := iter z hz m
      linarith
    rw [this]
    simpa using (tendsto_const_nhds (x := J z g)).sub hrem
  refine ⟨?_, hsum⟩
  -- analyticity
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ => J 0 ((D ^ n) g))
  have hrad : (0 : ENNReal) < p.radius := by
    have hle : ENNReal.ofNNReal (Real.toNNReal (1 / (‖D‖ + 1))) ≤ p.radius := by
      apply p.le_radius_of_bound ‖g‖
      intro n
      have hn : ‖p n‖ = ‖J 0 ((D ^ n) g)‖ :=
        FormalMultilinearSeries.ofScalars_norm (E := ℝ) _ n
      rw [hn, Real.norm_eq_abs, Real.coe_toNNReal _ hρ.le]
      have h1 := abound n
      have h2 : (‖D‖ * (1 / (‖D‖ + 1))) ^ n ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc |J 0 ((D ^ n) g)| * (1 / (‖D‖ + 1)) ^ n
          ≤ ‖D‖ ^ n * ‖g‖ * (1 / (‖D‖ + 1)) ^ n :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ‖g‖ * (‖D‖ * (1 / (‖D‖ + 1))) ^ n := by rw [mul_pow]; ring
        _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖g‖ := mul_one _
    refine lt_of_lt_of_le ?_ hle
    exact ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hρ)
  have han : AnalyticAt ℝ p.sum 0 := (p.hasFPowerSeriesOnBall hrad).analyticAt
  refine han.congr ?_
  filter_upwards [hsum] with z hz
  have : p.sum z = ∑' n : ℕ, z ^ n * J 0 ((D ^ n) g) := by
    unfold FormalMultilinearSeries.sum
    congr 1
    funext n
    simp [p]
  rw [this, hz.tsum_eq]

end gen

end Mo98788

theorem OMA.solution : type_of% @OMA.S_mo_98788.main := by
  intro S _ P Q R μ hR hgap hstat D g
  have hIR : ∀ (z : ℝ) (h : OMA.S_mo_98788.Observables S),
      Mo98788.I (μ z) (R h) = Mo98788.I (μ 0) h := by
    intro z h
    unfold Mo98788.I
    simp_rw [hR h]
    simp
  exact Mo98788.gcore P Q R (fun z f => Mo98788.I (μ z) f)
    (fun z f g => Mo98788.I_add (μ z) f g) (fun z f g => Mo98788.I_sub (μ z) f g)
    (fun z c f => Mo98788.I_smul (μ z) c f) (fun z f => Mo98788.I_bound (μ z) f)
    hIR hgap hstat g
