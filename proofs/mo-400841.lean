import OMAStatements.S_mo_400841

-- Problem: Is every analytic set the projection of a set with sections large in some sense?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_400841.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory Set Filter Topology

namespace Mo400841

/-- Sequential compactness in Baire space: if `f (zs m) = xs m → x` and every coordinate of
`zs m` is eventually bounded by the same coordinate of `y`, then `x = f z` for some `z ≤ y`. -/
theorem key {X : Type*} [TopologicalSpace X] [T2Space X] {f : (ℕ → ℕ) → X} (hf : Continuous f)
    {x : X} {y : ℕ → ℕ} (xs : ℕ → X) (zs : ℕ → ℕ → ℕ) (hx : Tendsto xs atTop (𝓝 x))
    (hfz : ∀ m, f (zs m) = xs m) (hz : ∀ i, ∀ᶠ m in atTop, zs m i ≤ y i) :
    x ∈ f '' Iic y := by
  have hb : ∀ i, ∃ w, ∀ m, zs m i ≤ w := by
    intro i
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz i)
    refine ⟨y i + ∑ m ∈ Finset.range N, zs m i, fun m => ?_⟩
    by_cases hm : N ≤ m
    · exact (hN m hm).trans (Nat.le_add_right _ _)
    · have h1 : zs m i ≤ ∑ m ∈ Finset.range N, zs m i :=
        Finset.single_le_sum (f := fun m => zs m i) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (not_le.1 hm))
      omega
  choose w hw using hb
  have hc : IsCompact (Iic w) := by
    rw [← Set.pi_univ_Iic]
    exact isCompact_univ_pi fun i => (Set.finite_Iic (w i)).isCompact
  obtain ⟨z, -, φ, hφ, hzφ⟩ := hc.tendsto_subseq (x := zs) (fun m i => hw i m)
  refine ⟨z, fun i => ?_, ?_⟩
  · have h1 : Tendsto (fun m => zs (φ m) i) atTop (𝓝 (z i)) := (tendsto_pi_nhds.1 hzφ) i
    exact le_of_tendsto h1 (hφ.tendsto_atTop.eventually (hz i))
  · have h1 : Tendsto (fun m => f (zs (φ m))) atTop (𝓝 (f z)) := (hf.tendsto z).comp hzφ
    have h2 : Tendsto (fun m => f (zs (φ m))) atTop (𝓝 x) := by
      simp only [hfz]
      exact hx.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2

/-- The set of pairs `(x, y)` with `x ∈ f '' {z | z ≤ y}`. -/
def D {X : Type*} (f : (ℕ → ℕ) → X) : Set (X × (ℕ → ℕ)) := {p | p.1 ∈ f '' Iic p.2}

theorem isClosed_D {X : Type*} [MetricSpace X] {f : (ℕ → ℕ) → X} (hf : Continuous f) :
    IsClosed (D f) := by
  apply IsSeqClosed.isClosed
  intro ps p hps hp
  choose zs hzs hfz using hps
  have h1 : Tendsto (fun m => (ps m).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have h2 : Tendsto (fun m => (ps m).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  refine key hf (fun m => (ps m).1) zs h1 hfz fun i => ?_
  have h3 : Tendsto (fun m => (ps m).2 i) atTop (𝓝 (p.2 i)) := (tendsto_pi_nhds.1 h2) i
  rw [nhds_discrete, tendsto_pure] at h3
  filter_upwards [h3] with m hm
  exact hm ▸ hzs m i

/-- Sequences whose first `k` coordinates are bounded by those of `y`. -/
def Q (k : ℕ) (y : ℕ → ℕ) : Set (ℕ → ℕ) := {z | ∀ i < k, z i ≤ y i}

theorem Q_succ (k : ℕ) (y : ℕ → ℕ) (n : ℕ) :
    Q (k + 1) (Function.update y k n) = Q k y ∩ {z | z k ≤ n} := by
  ext z
  simp only [Q, mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have h1 := h i (by omega)
      rwa [Function.update_of_ne (by omega)] at h1
    · simpa using h k (by omega)
  · rintro ⟨h1, h2⟩ i hi
    rcases eq_or_ne i k with rfl | hik
    · simpa using h2
    · rw [Function.update_of_ne hik]
      exact h1 i (by omega)

theorem step {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : (ℕ → ℕ) → X) (k : ℕ)
    (y : ℕ → ℕ) (h : 1 / 2 < μ (f '' Q k y)) :
    ∃ n, 1 / 2 < μ (f '' Q (k + 1) (Function.update y k n)) := by
  have hmono : Monotone (fun n => f '' Q (k + 1) (Function.update y k n)) := by
    intro a b hab
    simp only [Q_succ]
    exact image_mono (inter_subset_inter_right _ fun z (hz : z k ≤ a) => hz.trans hab)
  have hU : (⋃ n, f '' Q (k + 1) (Function.update y k n)) = f '' Q k y := by
    ext x
    simp only [Q_succ, mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨n, z, ⟨hz, -⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z k, z, ⟨hz, le_rfl⟩, rfl⟩
  rw [← hU, hmono.measure_iUnion] at h
  exact lt_iSup_iff.1 h

theorem exists_y {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : (ℕ → ℕ) → X)
    (h0 : 1 / 2 < μ (range f)) : ∃ y : ℕ → ℕ, ∀ k, 1 / 2 < μ (f '' Q k y) := by
  have hs : ∀ (k : ℕ) (y : ℕ → ℕ), ∃ n : ℕ,
      1 / 2 < μ (f '' Q k y) → 1 / 2 < μ (f '' Q (k + 1) (Function.update y k n)) := by
    intro k y
    by_cases h : 1 / 2 < μ (f '' Q k y)
    · obtain ⟨n, hn⟩ := step μ f k y h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose s hs using hs
  let Y : ℕ → ℕ → ℕ := fun k =>
    Nat.rec (fun _ => 0) (fun k Yk => Function.update Yk k (s k Yk)) k
  have Ys : ∀ k, Y (k + 1) = Function.update (Y k) k (s k (Y k)) := fun k => rfl
  have ha : ∀ k, 1 / 2 < μ (f '' Q k (Y k)) := by
    intro k
    induction k with
    | zero =>
      have h1 : Q 0 (Y 0) = univ := by
        ext z
        simp [Q]
      rw [h1, image_univ]
      exact h0
    | succ k ih =>
      rw [Ys]
      exact hs k _ ih
  have hb : ∀ k i, i < k → Y k i = Y (i + 1) i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Ys, Function.update_of_ne (by omega), ih i h]
      · rfl
  refine ⟨fun i => Y (i + 1) i, fun k => ?_⟩
  have h1 : Q k (fun i => Y (i + 1) i) = Q k (Y k) := by
    ext z
    simp only [Q, mem_ofPred_eq]
    exact forall₂_congr fun i hi => by rw [hb k i hi]
  rw [h1]
  exact ha k

theorem pos_slice {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : (ℕ → ℕ) → X} (hf : Continuous f)
    (h1 : μ (range f) = 1) : ∃ y : ℕ → ℕ, 1 / 2 ≤ μ (f '' Iic y) := by
  obtain ⟨y, hy⟩ := exists_y μ f (by rw [h1, one_div]; exact ENNReal.one_half_lt_one)
  refine ⟨y, ?_⟩
  have hanti : Antitone (fun k => closure (f '' Q k y)) := fun a b hab =>
    closure_mono (image_mono fun z hz i hi => hz i (by omega))
  have hsub : (⋂ k, closure (f '' Q k y)) ⊆ f '' Iic y := by
    intro x hx
    rw [mem_iInter] at hx
    have h2 : ∀ k : ℕ, ∃ z ∈ Q k y, dist x (f z) < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ :=
        Metric.mem_closure_iff.1 (hx k) (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨z, hz, hd⟩
    choose zs hzs hd using h2
    refine key hf (fun m => f (zs m)) zs ?_ (fun _ => rfl) (fun i => ?_)
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [dist_comm]
      exact (hd m).le
    · filter_upwards [eventually_gt_atTop i] with m hm using hzs m i hm
  calc (1 / 2 : ENNReal) ≤ ⨅ k, μ (closure (f '' Q k y)) :=
        le_iInf fun k => (hy k).le.trans (measure_mono subset_closure)
    _ = μ (⋂ k, closure (f '' Q k y)) :=
        (hanti.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet)
          ⟨0, measure_ne_top _ _⟩).symm
    _ ≤ μ (f '' Iic y) := measure_mono hsub

theorem isCompact_image_Iic {X : Type*} [TopologicalSpace X] {f : (ℕ → ℕ) → X}
    (hf : Continuous f) (y : ℕ → ℕ) : IsCompact (f '' Iic y) := by
  have hc : IsCompact (Iic y) := by
    rw [← Set.pi_univ_Iic]
    exact isCompact_univ_pi fun i => (Set.finite_Iic (y i)).isCompact
  exact hc.image hf

theorem exists_emb : ∃ g : (ℕ → ℕ) → OMA.S_mo_400841.I, MeasurableEmbedding g := by
  have h1 : ¬ Countable (ℕ → ℕ) := by
    intro h
    classical
    have hinj : Function.Injective
        (fun (S : Set ℕ) (n : ℕ) => if n ∈ S then (1 : ℕ) else 0) := by
      intro S T hST
      ext n
      have h4 := congrFun hST n
      by_cases h5 : n ∈ S <;> by_cases h6 : n ∈ T <;> simp_all
    have h7 : Countable (Set ℕ) := hinj.countable
    obtain ⟨F, hF⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective F hF
  have h2 : ¬ Countable OMA.S_mo_400841.I := by
    intro h
    have h3 := Cardinal.mk_le_aleph0_iff.2 h
    rw [Cardinal.mk_Icc_real zero_lt_one] at h3
    exact absurd h3 (not_le.2 Cardinal.aleph0_lt_continuum)
  exact ⟨_, (PolishSpace.measurableEquivOfNotCountable h1 h2).measurableEmbedding⟩

end Mo400841

theorem OMA.solution : type_of% @OMA.S_mo_400841.main := by
  intro A hA
  rw [MeasureTheory.AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    intro μ _ _ h
    simp at h
  · obtain ⟨g, hg⟩ := Mo400841.exists_emb
    refine ⟨Prod.map id g '' Mo400841.D f, ?_, ?_, ?_⟩
    · exact (MeasurableEmbedding.id.prodMap hg).measurableSet_image.2
        (Mo400841.isClosed_D hf).measurableSet
    · ext x
      constructor
      · rintro ⟨_, ⟨⟨x', y⟩, ⟨z, -, hz⟩, rfl⟩, rfl⟩
        exact ⟨z, hz⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(f z, g z), ⟨(f z, z), ⟨z, Set.mem_Iic.2 le_rfl, rfl⟩, rfl⟩, rfl⟩
    · intro μ _ _ hμ
      obtain ⟨y, hy⟩ := Mo400841.pos_slice μ hf hμ
      refine ⟨g y, ?_⟩
      have hmem : ∀ x, (x, g y) ∈ Prod.map id g '' Mo400841.D f ↔ x ∈ f '' Iic y := by
        intro x
        constructor
        · rintro ⟨⟨x', y'⟩, h, he⟩
          simp only [Prod.map_apply, id, Prod.mk.injEq] at he
          obtain ⟨rfl, he2⟩ := he
          have h3 : y' = y := hg.injective he2
          rw [← h3]
          exact h
        · intro h
          exact ⟨(x, y), h, rfl⟩
      have hs : (fun x => (Prod.map id g '' Mo400841.D f).indicator (fun _ => (1 : ℝ)) (x, g y))
          = (f '' Iic y).indicator (fun _ => (1 : ℝ)) := by
        funext x
        by_cases hx : x ∈ f '' Iic y
        · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).2 hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx ((hmem x).1 h))]
      rw [hs, integral_indicator_const _ (Mo400841.isCompact_image_Iic hf y).measurableSet]
      have hpos : 0 < μ.real (f '' Iic y) := by
        refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
        intro h0
        rw [h0] at hy
        simp at hy
      simpa using hpos
