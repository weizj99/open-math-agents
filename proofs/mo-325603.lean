import OMAStatements.S_mo_325603

-- Problem: Functional characterization of local correlation matrices?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_325603.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory

namespace LocalCorrelation

open OMA.S_mo_325603

/-- The cube `[-1,1]^ι` is contained in the convex hull of the sign vectors. -/
theorem cube_subset (ι : Type) [Finite ι] (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    x ∈ convexHull ℝ (Set.range fun a : ι → Bool => fun i => signValue (a i)) := by
  have h1 : (Set.range fun a : ι → Bool => fun i => signValue (a i))
      = Set.univ.pi (fun _ : ι => ({-1, 1} : Set ℝ)) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩ i _
      cases h : a i <;> simp [signValue, h]
    · intro hz
      refine ⟨fun i => decide (z i = 1), ?_⟩
      funext i
      have := hz i (Set.mem_univ i)
      rcases this with h | h
      · have h' : z i = -1 := h
        simp [signValue, h']
        norm_num
      · have h' : z i = 1 := h
        simp [signValue, h']
  rw [h1, convexHull_pi]
  intro i _
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  exact abs_le.mp (hx i)

/-- Outer products of two cube points lie in the hull of the sign products. -/
theorem outer_mem (ι κ : Type) [Finite ι] [Finite κ] (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    (fun ij : ι × κ => x ij.1 * y ij.2) ∈ convexHull ℝ (signProducts ι κ) := by
  have step1 : ∀ b : κ → Bool, (fun ij : ι × κ => x ij.1 * signValue (b ij.2))
      ∈ convexHull ℝ (signProducts ι κ) := by
    intro b
    let L : (ι → ℝ) →ₗ[ℝ] (ι × κ → ℝ) :=
      { toFun := fun x ij => x ij.1 * signValue (b ij.2)
        map_add' := by intros; funext ij; simp [add_mul]
        map_smul' := by intros; funext ij; simp [mul_assoc] }
    have h : L x ∈ L '' convexHull ℝ (Set.range fun a : ι → Bool => fun i => signValue (a i)) :=
      ⟨x, cube_subset ι x hx, rfl⟩
    rw [L.image_convexHull] at h
    refine convexHull_mono ?_ h
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨(a, b), rfl⟩
  let L : (κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ) :=
    { toFun := fun y ij => x ij.1 * y ij.2
      map_add' := by intros; funext ij; simp [mul_add]
      map_smul' := by intros; funext ij; simp [mul_left_comm] }
  have h : L y ∈ L '' convexHull ℝ (Set.range fun b : κ → Bool => fun j => signValue (b j)) :=
    ⟨y, cube_subset κ y hy, rfl⟩
  rw [L.image_convexHull] at h
  refine convexHull_min ?_ (convex_convexHull ℝ _) h
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact step1 b

theorem forward (ι κ : Type) [Fintype ι] [Fintype κ] (C : ι × κ → ℝ)
    (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (hμ : IsProbabilityMeasure μ)
    (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hX1 : ∀ i ω, |X i ω| ≤ 1) (hY1 : ∀ j ω, |Y j ω| ≤ 1)
    (hC : ∀ i j, C (i, j) = ∫ ω, X i ω * Y j ω ∂μ) :
    C ∈ convexHull ℝ (signProducts ι κ) := by
  let f : Ω → (ι × κ → ℝ) := fun ω ij => X ij.1 ω * Y ij.2 ω
  have hfm : Measurable f := measurable_pi_iff.mpr fun ij => (hX ij.1).mul (hY ij.2)
  have hfi : Integrable f μ := by
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro ij
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hX1 _ _) (abs_nonneg _) (hY1 _ _)
  have hK : IsClosed (convexHull ℝ (signProducts ι κ)) :=
    Set.Finite.isClosed_convexHull (𝕜 := ℝ) (Set.finite_range _)
  have key := (convex_convexHull ℝ (signProducts ι κ)).integral_mem hK
    (Filter.Eventually.of_forall fun ω =>
      outer_mem ι κ (fun i => X i ω) (fun j => Y j ω) (fun i => hX1 i ω) (fun j => hY1 j ω)) hfi
  have hCf : C = ∫ ω, f ω ∂μ := by
    funext ij
    have hint : ∀ ij : ι × κ, Integrable (fun ω => f ω ij) μ := fun ij =>
      Integrable.of_bound ((hX ij.1).mul (hY ij.2)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_one₀ (hX1 _ _) (abs_nonneg _) (hY1 _ _))
    exact (hC ij.1 ij.2).trans (eval_integral (f := f) hint ij).symm
  rw [hCf]
  exact key

theorem backward (ι κ : Type) [Fintype ι] [Fintype κ] (C : ι × κ → ℝ)
    (hC : C ∈ convexHull ℝ (signProducts ι κ)) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      (∀ i ω, |X i ω| ≤ 1) ∧ (∀ j ω, |Y j ω| ≤ 1) ∧
      ∀ i j, C (i, j) = ∫ ω, X i ω * Y j ω ∂μ := by
  rw [convexHull_eq] at hC
  obtain ⟨T, t, w, z, hw0, hw1, hz, rfl⟩ := hC
  choose! ab hab using hz
  let _ : MeasurableSpace T := ⊤
  have hsig : ∀ b : Bool, |signValue b| ≤ 1 := by
    intro b; cases b <;> simp [signValue]
  have hprob : IsProbabilityMeasure (∑ s ∈ t, ENNReal.ofReal (w s) • Measure.dirac s) := by
    constructor
    simp only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]
  refine ⟨T, ⊤, ∑ s ∈ t, ENNReal.ofReal (w s) • Measure.dirac s, hprob,
    fun i s => signValue ((ab s).1 i), fun j s => signValue ((ab s).2 j),
    fun _ => measurable_from_top, fun _ => measurable_from_top,
    fun _ _ => hsig _, fun _ _ => hsig _, ?_⟩
  intro i j
  have hint : ∀ s ∈ t, Integrable (fun ω => signValue ((ab ω).1 i) * signValue ((ab ω).2 j))
      (ENNReal.ofReal (w s) • Measure.dirac s) := by
    intro s _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine Integrable.of_bound measurable_from_top.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hsig _) (abs_nonneg _) (hsig _)
  rw [integral_finsetSum_measure hint, Finset.centerMass_eq_of_sum_1 _ _ hw1, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [integral_smul_measure, integral_dirac' _ _ measurable_from_top.stronglyMeasurable,
    ENNReal.toReal_ofReal (hw0 s hs), ← hab s hs]
  rfl

end LocalCorrelation

theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  intro ι κ _ _ C
  constructor
  · rintro ⟨Ω, m, μ, hμ, X, Y, hX, hY, hX1, hY1, hC⟩
    exact LocalCorrelation.forward ι κ C Ω m μ hμ X Y hX hY hX1 hY1 hC
  · exact LocalCorrelation.backward ι κ C
