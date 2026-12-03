import OMAStatements.S_mo_56853

-- Problem: Deterministic coupling of probability measures with a constrained support condition given a random coupling.
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_56853.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
mo-56853.  An atomless Borel probability measure on a standard Borel space can be pushed
forward to any Borel probability measure, by the quantile transform after a Borel embedding
into the real line.
-/

namespace Mo56853

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- The cdf of an atomless probability measure on `ℝ` is continuous. -/
lemma cdf_cont (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ x, μ {x} = 0) :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, ((cdf μ).right_continuous x).mono Ioi_subset_Ici_self⟩
  rw [(monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq]
  have h1 := (cdf μ).measure_singleton x
  rw [measure_cdf, h x] at h1
  have h2 : (cdf μ) x - Function.leftLim (cdf μ) x ≤ 0 := ENNReal.ofReal_eq_zero.mp h1.symm
  have h3 := (monotone_cdf μ).leftLim_le (le_refl x)
  linarith

/-- Probability integral transform: `μ {F ≤ u} = u` for `0 ≤ u < 1`. -/
lemma meas_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ x, μ {x} = 0) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u < 1) : μ {x | cdf μ x ≤ u} = ENNReal.ofReal u := by
  have hc := cdf_cont μ h
  have hclosed : IsClosed {x | cdf μ x ≤ u} := isClosed_le hc continuous_const
  have hbdd : BddAbove {x | cdf μ x ≤ u} := by
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu1)).exists
    refine ⟨b, fun x hx => ?_⟩
    by_contra hlt
    push_neg at hlt
    exact absurd (le_trans (monotone_cdf μ hlt.le) hx) (not_le.mpr hb)
  by_cases hne : {x | cdf μ x ≤ u}.Nonempty
  · have hcmem : cdf μ (sSup {x | cdf μ x ≤ u}) ≤ u := hclosed.csSup_mem hne hbdd
    have hSeq : {x | cdf μ x ≤ u} = Iic (sSup {x | cdf μ x ≤ u}) := by
      ext x
      constructor
      · intro hx
        exact le_csSup hbdd hx
      · intro hx
        exact le_trans (monotone_cdf μ hx) hcmem
    have hFc : cdf μ (sSup {x | cdf μ x ≤ u}) = u := by
      refine le_antisymm hcmem ?_
      by_contra hlt
      push_neg at hlt
      have hev : ∀ᶠ x in 𝓝 (sSup {x | cdf μ x ≤ u}), cdf μ x < u :=
        hc.continuousAt.eventually (gt_mem_nhds hlt)
      obtain ⟨x, hx1, hx2⟩ :=
        ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (sSup {x | cdf μ x ≤ u})))).and self_mem_nhdsWithin).exists
      exact absurd (le_csSup hbdd (show x ∈ {x | cdf μ x ≤ u} from hx1.le)) (not_le.mpr hx2)
    rw [hSeq, ← ofReal_cdf, hFc]
  · have hu : u ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      obtain ⟨b, hb⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hpos)).exists
      exact hne ⟨b, hb.le⟩
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, measure_empty, ENNReal.ofReal_eq_zero.mpr hu]

/-- Almost surely the cdf value lies strictly between `0` and `1`. -/
lemma ae_good (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ x, μ {x} = 0) :
    ∀ᵐ x ∂μ, 0 < cdf μ x ∧ cdf μ x < 1 := by
  have hF : Measurable (cdf μ) := (cdf_cont μ h).measurable
  have h0 : μ {x | cdf μ x ≤ 0} = 0 := by
    rw [meas_le μ h 0 le_rfl zero_lt_one, ENNReal.ofReal_zero]
  have hT : MeasurableSet {x | 1 ≤ cdf μ x} := measurableSet_le measurable_const hF
  have h1 : μ {x | 1 ≤ cdf μ x} = 0 := by
    by_contra hne
    have hfin : μ {x | 1 ≤ cdf μ x} ≠ ⊤ := measure_ne_top _ _
    have hp : 0 < (μ {x | 1 ≤ cdf μ x}).toReal := ENNReal.toReal_pos hne hfin
    have hp1 : (μ {x | 1 ≤ cdf μ x}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := μ) (s := {x | 1 ≤ cdf μ x}))
      simpa using this
    set p := (μ {x | 1 ≤ cdf μ x}).toReal with hpdef
    have hu0 : (0 : ℝ) ≤ 1 - p / 2 := by linarith
    have hu1 : 1 - p / 2 < 1 := by linarith
    have hdisj : Disjoint {x | cdf μ x ≤ 1 - p / 2} {x | 1 ≤ cdf μ x} := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hx1' : cdf μ x ≤ 1 - p / 2 := hx1
      have hx2' : 1 ≤ cdf μ x := hx2
      linarith
    have hsum : μ {x | cdf μ x ≤ 1 - p / 2} + μ {x | 1 ≤ cdf μ x} ≤ 1 := by
      rw [← measure_union hdisj hT]
      exact prob_le_one
    rw [meas_le μ h _ hu0 hu1, ← ENNReal.ofReal_toReal hfin, ← hpdef,
      ← ENNReal.ofReal_add hu0 hp.le, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hsum
    linarith
  have hA : ∀ᵐ x ∂μ, x ∉ {x | cdf μ x ≤ 0} := measure_eq_zero_iff_ae_notMem.mp h0
  have hB : ∀ᵐ x ∂μ, x ∉ {x | 1 ≤ cdf μ x} := measure_eq_zero_iff_ae_notMem.mp h1
  filter_upwards [hA, hB] with x hxA hxB
  exact ⟨not_le.mp hxA, not_le.mp hxB⟩

/-- Galois connection between the cdf and the quantile function. -/
lemma galois (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (y : ℝ) : sInf {z | u ≤ cdf ν z} ≤ y ↔ u ≤ cdf ν y := by
  have hbdd : BddBelow {z | u ≤ cdf ν z} := by
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hu0)).exists
    refine ⟨b, fun x hx => ?_⟩
    by_contra hlt
    push_neg at hlt
    exact absurd (le_trans hx (monotone_cdf ν hlt.le)) (not_le.mpr hb)
  have hne : {z | u ≤ cdf ν z}.Nonempty := by
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hu1)).exists
    exact ⟨b, hb.le⟩
  constructor
  · intro hy
    have key : u ≤ cdf ν (sInf {z | u ≤ cdf ν z}) := by
      by_contra hlt
      push_neg at hlt
      have hr := (cdf ν).right_continuous (sInf {z | u ≤ cdf ν z})
      have hev : ∀ᶠ x in 𝓝[≥] (sInf {z | u ≤ cdf ν z}), cdf ν x < u :=
        hr.eventually (gt_mem_nhds hlt)
      obtain ⟨x, hx1, hx2⟩ :=
        ((hev.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).and
          self_mem_nhdsWithin).exists
      obtain ⟨z, hz, hzx⟩ := exists_lt_of_csInf_lt hne hx2
      exact absurd (le_trans hz (monotone_cdf ν hzx.le)) (not_le.mpr hx1)
    exact le_trans key (monotone_cdf ν hy)
  · intro hy
    exact csInf_le hbdd hy

/-- The quantile transform on the real line. -/
theorem real_case (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, μ {x} = 0) : ∃ t : ℝ → ℝ, Measurable t ∧ μ.map t = ν := by
  classical
  have hF : Measurable (cdf μ) := (cdf_cont μ h).measurable
  let t : ℝ → ℝ := fun x =>
    if 0 < cdf μ x ∧ cdf μ x < 1 then sInf {z | cdf μ x ≤ cdf ν z} else 0
  have hpre : ∀ y, t ⁻¹' Iic y =
      ({x | 0 < cdf μ x ∧ cdf μ x < 1} ∩ {x | cdf μ x ≤ cdf ν y}) ∪
        ({x | 0 < cdf μ x ∧ cdf μ x < 1}ᶜ ∩ {_x | (0 : ℝ) ≤ y}) := by
    intro y
    ext x
    by_cases hx : 0 < cdf μ x ∧ cdf μ x < 1
    · have hg := galois ν _ hx.1 hx.2 y
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff, t,
        ↓reduceIte, hx, and_self, true_and, not_true_eq_false, false_and, or_false]
      exact hg
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff, t,
        ↓reduceIte, hx, false_and, not_false_eq_true, true_and, false_or]
  have hgood : MeasurableSet {x | 0 < cdf μ x ∧ cdf μ x < 1} :=
    (measurableSet_lt measurable_const hF).inter (measurableSet_lt hF measurable_const)
  have ht : Measurable t := by
    refine measurable_of_Iic (fun y => ?_)
    rw [hpre]
    exact (hgood.inter (measurableSet_le hF measurable_const)).union
      (hgood.compl.inter (MeasurableSet.const _))
  refine ⟨t, ht, ?_⟩
  haveI : IsProbabilityMeasure (μ.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply ht measurableSet_Iic, ← ofReal_cdf ν y]
  have hae : ∀ᵐ x ∂μ, 0 < cdf μ x ∧ cdf μ x < 1 := ae_good μ h
  have hcongr : μ (t ⁻¹' Iic y) = μ {x | cdf μ x ≤ cdf ν y} := by
    apply measure_congr
    filter_upwards [hae] with x hx
    show (t x ≤ y) = (cdf μ x ≤ cdf ν y)
    simp only [t, if_pos hx]
    exact propext (galois ν _ hx.1 hx.2 y)
  rw [hcongr]
  by_cases h1 : cdf ν y < 1
  · exact meas_le μ h _ (cdf_nonneg ν y) h1
  · have h1' : cdf ν y = 1 := le_antisymm (cdf_le_one ν y) (not_lt.mp h1)
    rw [h1']
    have huniv : {x | cdf μ x ≤ 1} = univ := by
      ext x
      simp [cdf_le_one μ x]
    rw [huniv, measure_univ, ENNReal.ofReal_one]

/-- Transfer to a standard Borel space through a Borel embedding into `ℝ`. -/
theorem general {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, μ {x} = 0) : ∃ s : X → X, Measurable s ∧ μ.map s = ν := by
  have he := measurableEmbedding_embeddingReal X
  haveI : IsProbabilityMeasure (μ.map (embeddingReal X)) :=
    Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  haveI : IsProbabilityMeasure (ν.map (embeddingReal X)) :=
    Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  have hatom : ∀ r, μ.map (embeddingReal X) {r} = 0 := by
    intro r
    rw [he.map_apply]
    rcases (subsingleton_singleton.preimage he.injective).eq_empty_or_singleton with h0 | ⟨x, hx⟩
    · rw [h0, measure_empty]
    · rw [hx]
      exact h x
  obtain ⟨t, ht, htm⟩ := real_case (μ.map (embeddingReal X)) (ν.map (embeddingReal X)) hatom
  refine ⟨he.invFun ∘ t ∘ embeddingReal X,
    he.measurable_invFun.comp (ht.comp he.measurable), ?_⟩
  rw [← Measure.map_map he.measurable_invFun (ht.comp he.measurable),
    ← Measure.map_map ht he.measurable, htm,
    Measure.map_map he.measurable_invFun he.measurable]
  have hid : he.invFun ∘ embeddingReal X = id := funext he.leftInverse_invFun
  rw [hid, Measure.map_id]

end Mo56853

theorem OMA.solution : type_of% @OMA.S_mo_56853.main := by
  intro n μ ν hμ hν _ _ γ _ _ _ _ hac
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨id, measurable_id, ?_⟩
    rw [MeasureTheory.Measure.map_id]
    ext s _
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, MeasureTheory.measure_empty, MeasureTheory.measure_empty]
    · rw [Subsingleton.eq_univ_of_nonempty h, MeasureTheory.measure_univ,
        MeasureTheory.measure_univ]
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    apply Mo56853.general μ ν
    intro x
    exact hac (MeasureTheory.measure_singleton x)
