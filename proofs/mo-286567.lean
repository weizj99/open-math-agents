import OMAStatements.S_mo_286567

-- Problem: Minimization of the volume of the image of space-filling convex polytopes under similarities
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_286567.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo286567

open MeasureTheory OMA.S_mo_286567
open scoped ENNReal Pointwise

/-- Affine isometries preserve volume. -/
lemma vol_image {n : ℕ} (e : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (s : Set (Eucl n)) :
    volume (e '' s) = volume s := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
  exact e.isometry.euclideanHausdorffMeasure_image s

lemma sim_image {n : ℕ} (c : ℝ) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (s : Set (Eucl n)) :
    sim c O '' s = c • (O '' s) := by
  ext x
  simp [sim, Set.mem_smul_set]

lemma vol_sim {n : ℕ} (c : ℝ) (hc : 0 ≤ c) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (s : Set (Eucl n)) :
    volume (sim c O '' s) = ENNReal.ofReal (c ^ n) * volume s := by
  rw [sim_image, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg hc n)]
  congr 1
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
  exact O.isometry.euclideanHausdorffMeasure_image s

lemma sim_open {n : ℕ} (c : ℝ) (hc : c ≠ 0) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (s : Set (Eucl n))
    (hs : IsOpen s) : IsOpen (sim c O '' s) := by
  rw [sim_image]
  exact (O.toHomeomorph.isOpenMap s hs).smul₀ hc

lemma aff_open {n : ℕ} (e : Eucl n ≃ᵃⁱ[ℝ] Eucl n) (s : Set (Eucl n))
    (hs : IsOpen s) : IsOpen (e '' s) :=
  e.toHomeomorph.isOpenMap s hs

/-- Packing lemma. -/
lemma key {n : ℕ} {ι : Type*} [Countable ι] (e : ι → (Eucl n ≃ᵃⁱ[ℝ] Eucl n))
    (W F : Set (Eucl n)) (hW : MeasurableSet W) (hF : MeasurableSet F)
    (hcov : ∀ x ∈ W, ∃ i, e i x ∈ F)
    (hdis : ∀ i j, i ≠ j → Disjoint (e i '' W) (e j '' W)) : volume W ≤ volume F := by
  have hm : ∀ i, MeasurableSet (e i '' (W ∩ e i ⁻¹' F)) := fun i =>
    (e i).toHomeomorph.measurableEmbedding.measurableSet_image.2
      (hW.inter ((e i).continuous.measurable hF))
  calc volume W ≤ volume (⋃ i, (W ∩ e i ⁻¹' F)) := measure_mono (fun x hx => by
        obtain ⟨i, hi⟩ := hcov x hx
        exact Set.mem_iUnion.2 ⟨i, hx, hi⟩)
    _ ≤ ∑' i, volume (W ∩ e i ⁻¹' F) := measure_iUnion_le _
    _ = ∑' i, volume (e i '' (W ∩ e i ⁻¹' F)) := by simp only [vol_image]
    _ = volume (⋃ i, e i '' (W ∩ e i ⁻¹' F)) := by
        refine (measure_iUnion ?_ hm).symm
        intro i j hij
        exact (hdis i j hij).mono (Set.image_mono Set.inter_subset_left)
          (Set.image_mono Set.inter_subset_left)
    _ ≤ volume F := measure_mono (Set.iUnion_subset fun i => by
        rintro _ ⟨x, hx, rfl⟩
        exact hx.2)

lemma lower {n : ℕ} (hn : n ≠ 0) (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) (U : Set (Eucl n))
    (c : ℝ) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (hD : IsDiscrete G) (hU : IsFundamentalPolytope G U)
    (hc : 1 < c) (hA : ConjInto G c O) :
    volume U ≠ 0 ∧ volume U ≠ ⊤ ∧ 2 * volume U ≤ volume (sim c O '' U) := by
  obtain ⟨⟨S, hS⟩, hne, hcov, hdis⟩ := hU
  have hcomp : IsCompact U := by
    rw [hS]
    exact Set.Finite.isCompact_convexHull ℝ S.finite_toSet
  have hconv : Convex ℝ U := by
    rw [hS]
    exact convex_convexHull ℝ _
  have hint : volume (interior U) = volume U := by
    refine le_antisymm (measure_mono interior_subset) ?_
    calc volume U ≤ volume (interior U ∪ frontier U) :=
          measure_mono (by rw [← closure_eq_interior_union_frontier]; exact subset_closure)
      _ ≤ volume (interior U) + volume (frontier U) := measure_union_le _ _
      _ = volume (interior U) := by rw [hconv.addHaar_frontier (μ := volume), add_zero]
  have hpos : 0 < volume U := hint ▸ isOpen_interior.measure_pos volume hne
  have hfin : volume U < ⊤ := hcomp.measure_lt_top
  refine ⟨hpos.ne', hfin.ne, ?_⟩
  have hGc : (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)).Countable := by
    refine (Set.countable_iUnion fun N : ℕ => (hD 0 N).countable).mono ?_
    intro g hg
    obtain ⟨N, hN⟩ := exists_nat_ge (dist (g 0) 0)
    exact Set.mem_iUnion.2 ⟨N, hg, hN⟩
  have hdis' : ∀ a ∈ G, ∀ b ∈ G, a ≠ b → Disjoint (a '' interior U) (b '' interior U) := by
    intro a ha b hb hab
    have h1 := hdis (b⁻¹ * a) (G.mul_mem (G.inv_mem hb) ha)
      (fun h => hab (inv_mul_eq_one.1 h).symm)
    rw [Set.disjoint_left] at h1 ⊢
    rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', hx⟩
    refine h1 ⟨u, hu, ?_⟩ hu'
    show b.symm (a u) = u'
    rw [← hx, b.symm_apply_apply]
  have c0 : 0 < c := by linarith
  have hAinj : Function.Injective (sim c O) := by
    intro x y hxy
    exact O.injective (smul_right_injective _ c0.ne' hxy)
  have hAsurj : Function.Surjective (sim c O) := by
    intro x
    refine ⟨O.symm (c⁻¹ • x), ?_⟩
    simp [sim, c0.ne']
  have hAcont : Continuous (sim c O) := by
    unfold sim
    fun_prop
  have hPim : ∀ h h' : Eucl n ≃ᵃⁱ[ℝ] Eucl n,
      (∃ g ∈ G, ∀ x, sim c O (g x) = h (sim c O x)) →
      (∃ g ∈ G, ∀ x, sim c O (g x) = h' (sim c O x)) →
      (∃ g ∈ G, ∀ x, sim c O (g x) = (h'⁻¹ * h) (sim c O x)) := by
    rintro h h' ⟨g, hg, hgx⟩ ⟨g', hg', hgx'⟩
    refine ⟨g'⁻¹ * g, G.mul_mem (G.inv_mem hg') hg, fun x => ?_⟩
    show sim c O (g'.symm (g x)) = h'.symm (h (sim c O x))
    apply h'.injective
    rw [h'.apply_symm_apply, ← hgx', g'.apply_symm_apply, hgx]
  by_cases hall : ∀ g ∈ G, ∃ a ∈ G, ∀ x, sim c O (a x) = g (sim c O x)
  · exfalso
    have : Countable (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) := hGc.to_subtype
    have hk := key (fun i : (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) => (i : Eucl n ≃ᵃⁱ[ℝ] Eucl n))
      (sim c O '' interior U) U (sim_open c c0.ne' O _ isOpen_interior).measurableSet
      hcomp.measurableSet
      (fun x _ => by
        have hx : x ∈ ⋃ g ∈ G, g '' U := hcov ▸ Set.mem_univ x
        obtain ⟨g, hg, u, hu, rfl⟩ := Set.mem_iUnion₂.1 hx
        refine ⟨⟨g⁻¹, G.inv_mem hg⟩, ?_⟩
        show g.symm (g u) ∈ U
        rwa [g.symm_apply_apply])
      (by
        rintro ⟨g, hg⟩ ⟨g', hg'⟩ hne'
        obtain ⟨a, ha, hax⟩ := hall g hg
        obtain ⟨a', ha', hax'⟩ := hall g' hg'
        have haa : a ≠ a' := by
          rintro rfl
          apply hne'
          apply Subtype.ext
          refine AffineIsometryEquiv.ext fun y => ?_
          obtain ⟨z, rfl⟩ := hAsurj y
          show g (sim c O z) = g' (sim c O z)
          rw [← hax, ← hax']
        have e1 : g '' (sim c O '' interior U) = sim c O '' (a '' interior U) := by
          rw [Set.image_image, Set.image_image]
          exact Set.image_congr fun x _ => (hax x).symm
        have e2 : g' '' (sim c O '' interior U) = sim c O '' (a' '' interior U) := by
          rw [Set.image_image, Set.image_image]
          exact Set.image_congr fun x _ => (hax' x).symm
        show Disjoint (g '' (sim c O '' interior U)) (g' '' (sim c O '' interior U))
        rw [e1, e2, Set.disjoint_image_iff hAinj]
        exact hdis' a ha a' ha' haa)
    rw [vol_sim c c0.le, hint] at hk
    have h1 := ENNReal.toReal_mono hfin.ne hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg c0.le n)] at h1
    have hv : 0 < (volume U).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hcn : 1 < c ^ n := one_lt_pow₀ hc hn
    nlinarith
  · push Not at hall
    obtain ⟨g0, hg0, hP0⟩ := hall
    have hg01 : g0 ≠ 1 := by
      rintro rfl
      obtain ⟨x, hx⟩ := hP0 1 G.one_mem
      exact hx rfl
    let H : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n) :=
      {h | h ∈ G ∧ ∃ g ∈ G, ∀ x, sim c O (g x) = h (sim c O x)}
    have : Countable H := (hGc.mono (fun h hh => hh.1)).to_subtype
    have hnot : ∀ h h' : H, (h : Eucl n ≃ᵃⁱ[ℝ] Eucl n) ≠ (h' : Eucl n ≃ᵃⁱ[ℝ] Eucl n) * g0 := by
      intro h h' heq
      obtain ⟨a, ha, hax⟩ := hPim h h' h.2.2 h'.2.2
      have : (h' : Eucl n ≃ᵃⁱ[ℝ] Eucl n)⁻¹ * h = g0 := by rw [heq, inv_mul_cancel_left]
      rw [this] at hax
      obtain ⟨x, hx⟩ := hP0 a ha
      exact hx (hax x)
    have hk := key (fun i : H => (i : Eucl n ≃ᵃⁱ[ℝ] Eucl n))
      (interior U ∪ g0 '' interior U) (sim c O '' U)
      (isOpen_interior.union (aff_open g0 _ isOpen_interior)).measurableSet
      (hcomp.image hAcont).measurableSet
      (fun x _ => by
        obtain ⟨y, rfl⟩ := hAsurj x
        have hy : y ∈ ⋃ g ∈ G, g '' U := hcov ▸ Set.mem_univ y
        obtain ⟨g, hg, u, hu, rfl⟩ := Set.mem_iUnion₂.1 hy
        obtain ⟨h, hh, hhx⟩ := hA g⁻¹ (G.inv_mem hg)
        refine ⟨⟨h, hh, g⁻¹, G.inv_mem hg, hhx⟩, u, hu, ?_⟩
        show sim c O u = h (sim c O (g u))
        rw [← hhx]
        show sim c O u = sim c O (g.symm (g u))
        rw [g.symm_apply_apply])
      (by
        intro h h' hne'
        have hne2 : (h : Eucl n ≃ᵃⁱ[ℝ] Eucl n) ≠ h' := fun e => hne' (Subtype.ext e)
        have e1 : ∀ k : Eucl n ≃ᵃⁱ[ℝ] Eucl n, k '' (interior U ∪ g0 '' interior U)
            = k '' interior U ∪ (k * g0) '' interior U := by
          intro k
          rw [Set.image_union, Set.image_image]
          rfl
        show Disjoint ((h : Eucl n ≃ᵃⁱ[ℝ] Eucl n) '' _) ((h' : Eucl n ≃ᵃⁱ[ℝ] Eucl n) '' _)
        rw [e1, e1, Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
        have m1 := G.mul_mem h.2.1 hg0
        have m2 := G.mul_mem h'.2.1 hg0
        exact ⟨⟨hdis' _ h.2.1 _ h'.2.1 hne2, hdis' _ h.2.1 _ m2 (hnot h h')⟩,
          hdis' _ m1 _ h'.2.1 (fun e => hnot h' h e.symm),
          hdis' _ m1 _ m2 (fun e => hne2 (mul_right_cancel e))⟩)
    have hW : volume (interior U ∪ g0 '' interior U) = 2 * volume U := by
      rw [measure_union ((hdis g0 hg0 hg01).symm) (aff_open g0 _ isOpen_interior).measurableSet,
        vol_image, hint, two_mul]
    rwa [hW] at hk

/-! ### The example -/

/-- The lattice with basis `c ^ i • e_i`. -/
def lat (n : ℕ) (c : ℝ) : Set (Eucl n) := {v | ∀ i, ∃ k : ℤ, v i = k * c ^ (i : ℕ)}

/-- Translations by the lattice. -/
def Gr (n : ℕ) (c : ℝ) : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n) where
  carrier := {g | ∃ v ∈ lat n c, ∀ x, g x = x + v}
  mul_mem' := by
    rintro a b ⟨v, hv, ha⟩ ⟨w, hw, hb⟩
    refine ⟨w + v, ?_, fun x => ?_⟩
    · intro i
      obtain ⟨k, hk⟩ := hv i
      obtain ⟨l, hl⟩ := hw i
      exact ⟨l + k, by simp [hk, hl, add_mul]⟩
    · show a (b x) = _
      rw [hb, ha, add_assoc]
  one_mem' := ⟨0, fun i => ⟨0, by simp⟩, fun x => by simp⟩
  inv_mem' := by
    rintro a ⟨v, hv, ha⟩
    refine ⟨-v, ?_, fun x => ?_⟩
    · intro i
      obtain ⟨k, hk⟩ := hv i
      exact ⟨-k, by simp [hk]⟩
    · apply a.injective
      show a (a.symm x) = _
      rw [a.apply_symm_apply, ha]
      simp

lemma mem_Gr {n : ℕ} {c : ℝ} (v : Eucl n) (hv : v ∈ lat n c) :
    AffineIsometryEquiv.constVAdd ℝ (Eucl n) v ∈ Gr n c :=
  ⟨v, hv, fun y => by simp [add_comm]⟩

/-- The box. -/
def box (n : ℕ) (c : ℝ) : Set (Eucl n) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ c ^ (i : ℕ)}

lemma box_polytope (n : ℕ) (c : ℝ) (hc : 0 ≤ c) : IsConvexPolytope (box n c) := by
  classical
  let f : (Fin n → ℝ) →ₗ[ℝ] Eucl n := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  refine ⟨(Fintype.piFinset fun i : Fin n => ({0, c ^ (i : ℕ)} : Finset ℝ)).image f, ?_⟩
  rw [Finset.coe_image, ← LinearMap.image_convexHull, Fintype.coe_piFinset, convexHull_pi]
  have hseg : ∀ i : Fin n, convexHull ℝ ((({0, c ^ (i : ℕ)} : Finset ℝ)) : Set ℝ)
      = Set.Icc 0 (c ^ (i : ℕ)) := by
    intro i
    rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      segment_eq_Icc (pow_nonneg hc _)]
  simp only [hseg]
  ext x
  constructor
  · intro h
    exact ⟨x.ofLp, fun i _ => h i, rfl⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact hy i (Set.mem_univ i)

lemma box_interior (n : ℕ) (c : ℝ) (hc : 1 ≤ c) : (interior (box n c)).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun i : Fin n => c ^ (i : ℕ) / 2), ?_⟩
  rw [mem_interior]
  refine ⟨Metric.ball _ (1 / 2), ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  intro x hx i
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 := PiLp.norm_apply_le (x - WithLp.toLp 2 (fun i : Fin n => c ^ (i : ℕ) / 2)) i
  have e : (x - WithLp.toLp 2 (fun i : Fin n => c ^ (i : ℕ) / 2)) i = x i - c ^ (i : ℕ) / 2 := rfl
  rw [e, Real.norm_eq_abs] at h1
  have h2 : (1 : ℝ) ≤ c ^ (i : ℕ) := one_le_pow₀ hc
  have h3 := abs_le.1 (h1.trans hx.le)
  constructor <;> linarith [h3.1, h3.2]

lemma box_int_sub (n : ℕ) (c : ℝ) (x : Eucl n) (hx : x ∈ interior (box n c)) (i : Fin n) :
    0 < x i ∧ x i < c ^ (i : ℕ) := by
  have h1 : box n c ⊆ (fun f : Eucl n => f i) ⁻¹' Set.Icc 0 (c ^ (i : ℕ)) := fun y hy => hy i
  have ho : IsOpenMap (fun f : Eucl n => f i) := PiLp.isOpenMap_apply 2 _ i
  have h2 := ho.interior_preimage_subset_preimage_interior (interior_mono h1 hx)
  rwa [Set.mem_preimage, interior_Icc] at h2

lemma box_cover (n : ℕ) (c : ℝ) (hc : 0 < c) : (⋃ g ∈ Gr n c, g '' box n c) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro x
  let v : Eucl n := WithLp.toLp 2 (fun i : Fin n => (⌊x i / c ^ (i : ℕ)⌋ : ℝ) * c ^ (i : ℕ))
  have hv : v ∈ lat n c := fun i => ⟨_, rfl⟩
  refine Set.mem_iUnion₂.2 ⟨_, mem_Gr v hv, x - v, ?_, by simp⟩
  intro i
  have hp : 0 < c ^ (i : ℕ) := pow_pos hc _
  have h1 := Int.floor_le (x i / c ^ (i : ℕ))
  have h2 := Int.lt_floor_add_one (x i / c ^ (i : ℕ))
  have e : (x - v) i = x i - (⌊x i / c ^ (i : ℕ)⌋ : ℝ) * c ^ (i : ℕ) := rfl
  rw [e]
  rw [le_div_iff₀ hp] at h1
  rw [div_lt_iff₀ hp] at h2
  constructor <;> nlinarith

lemma box_disj (n : ℕ) (c : ℝ) (hc : 0 < c) :
    ∀ g ∈ Gr n c, g ≠ 1 → Disjoint (g '' interior (box n c)) (interior (box n c)) := by
  rintro g ⟨v, hv, hg⟩ hne
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hy
  apply hne
  have hv0 : v = 0 := by
    ext i
    obtain ⟨k, hk⟩ := hv i
    have hp := pow_pos hc (i : ℕ)
    have a := box_int_sub n c x hx i
    have b := box_int_sub n c _ hy i
    rw [hg] at b
    have e : (x + v) i = x i + k * c ^ (i : ℕ) := by rw [← hk]; rfl
    rw [e] at b
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by
        by_contra h
        push Not at h
        have h' : (k : ℝ) ≤ -1 := by exact_mod_cast h
        nlinarith [mul_le_mul_of_nonneg_right h' hp.le]
      have h2 : k < 1 := by
        by_contra h
        push Not at h
        have h' : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith [mul_le_mul_of_nonneg_right h' hp.le]
      omega
    rw [hk, hk0]
    simp
  refine AffineIsometryEquiv.ext fun x => ?_
  rw [hg, hv0]
  simp

lemma Gr_discrete (n : ℕ) (c : ℝ) (hc : 1 ≤ c) : IsDiscrete (Gr n c) := by
  intro x R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  let F : (Fin n → ℤ) → (Eucl n ≃ᵃⁱ[ℝ] Eucl n) := fun k =>
    AffineIsometryEquiv.constVAdd ℝ (Eucl n) (WithLp.toLp 2 fun i : Fin n => (k i : ℝ) * c ^ (i : ℕ))
  refine ((Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) (fun _ : Fin n => (N : ℤ))).image F).subset ?_
  rintro g ⟨⟨v, hv, hg⟩, hd⟩
  choose k hk using hv
  refine ⟨k, ?_, ?_⟩
  · have hb : ∀ i, |(k i : ℝ)| ≤ N := by
      intro i
      have h1 : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
      have h2 : ‖v‖ ≤ R := by
        rw [hg, dist_eq_norm] at hd
        simpa using hd
      have hp : (1 : ℝ) ≤ c ^ (i : ℕ) := one_le_pow₀ hc
      rw [hk i, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < c ^ (i : ℕ))] at h1
      nlinarith [abs_nonneg (k i : ℝ)]
    exact ⟨fun i => by have := (abs_le.1 (hb i)).1; exact_mod_cast this,
      fun i => by have := (abs_le.1 (hb i)).2; exact_mod_cast this⟩
  · have hv' : (WithLp.toLp 2 fun i : Fin n => (k i : ℝ) * c ^ (i : ℕ)) = v := by
      ext i
      exact (hk i).symm
    refine AffineIsometryEquiv.ext fun y => ?_
    show AffineIsometryEquiv.constVAdd ℝ (Eucl n) _ y = g y
    rw [hv', hg]
    simp [add_comm]

lemma cocompact_of {n : ℕ} (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) (U : Set (Eucl n))
    (hU : IsFundamentalPolytope G U) : IsCocompact G := by
  obtain ⟨⟨S, rfl⟩, -, hcov, -⟩ := hU
  refine ⟨_, Set.Finite.isCompact_convexHull ℝ S.finite_toSet, fun x => ?_⟩
  have hx : x ∈ ⋃ g ∈ G, g '' convexHull ℝ (S : Set (Eucl n)) := hcov ▸ Set.mem_univ x
  obtain ⟨g, hg, u, hu, rfl⟩ := Set.mem_iUnion₂.1 hx
  refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
  show g.symm (g u) ∈ _
  rwa [g.symm_apply_apply]

lemma Gr_orient (n : ℕ) (c : ℝ) : IsOrientationPreserving (Gr n c) := by
  rintro g ⟨v, hv, hg⟩
  have h : (g.linear : Eucl n →ₗ[ℝ] Eucl n) = LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    have h1 := g.toAffineEquiv.map_vadd (0 : Eucl n) w
    have h2 : g (w +ᵥ (0 : Eucl n)) = g.linear w +ᵥ g 0 := h1
    rw [hg, hg] at h2
    simp only [vadd_eq_add, add_zero, zero_add] at h2
    exact (add_right_cancel h2).symm
  rw [h]
  simp

lemma Gr_conj (m : ℕ) (c : ℝ) (hc : c ^ (m + 1) = 2) :
    ConjInto (Gr (m + 1) c) c (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (m + 1))) := by
  rintro g ⟨v, hv, hg⟩
  have hw : c • (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (m + 1)) v :
      Eucl (m + 1)) ∈ lat (m + 1) c := by
    intro i
    obtain ⟨j, rfl⟩ := (finRotate (m + 1)).surjective i
    obtain ⟨k, hk⟩ := hv j
    have e : (c • (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate (m + 1)) v :
        Eucl (m + 1))) (finRotate (m + 1) j) = c * v j := by
      simp
    rw [e, hk]
    by_cases hj : j = Fin.last m
    · subst hj
      refine ⟨2 * k, ?_⟩
      rw [finRotate_last]
      have h2 : c * c ^ m = 2 := by rw [← pow_succ']; exact hc
      simp only [Fin.val_last, Fin.val_zero, pow_zero, mul_one]
      push_cast
      linear_combination (k : ℝ) * h2
    · refine ⟨k, ?_⟩
      rw [coe_finRotate_of_ne_last hj]
      ring
  refine ⟨_, mem_Gr _ hw, fun x => ?_⟩
  simp only [sim, hg, map_add, smul_add, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
  exact add_comm _ _

lemma exists_c (m : ℕ) : ∃ c : ℝ, 1 < c ∧ c ^ (m + 1) = 2 := by
  refine ⟨(2 : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)),
    Real.one_lt_rpow (by norm_num) (by positivity), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
    inv_mul_cancel₀ (by positivity), Real.rpow_one]

end Mo286567

open MeasureTheory OMA.S_mo_286567 Mo286567 in
theorem OMA.solution : type_of% @OMA.S_mo_286567.main := by
  intro n hn
  constructor
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨c, hc1, hc⟩ := exists_c m
    have c0 : 0 < c := by linarith
    have hF : IsFundamentalPolytope (Gr (m + 1) c) (box (m + 1) c) :=
      ⟨box_polytope _ c c0.le, box_interior _ c hc1.le, box_cover _ c c0, box_disj _ c c0⟩
    have hconj := Gr_conj m c hc
    have hl := lower (by omega) _ _ c _ (Gr_discrete _ c hc1.le) hF hc1 hconj
    refine ⟨Gr (m + 1) c, box (m + 1) c, c, _, ⟨Gr_discrete _ c hc1.le, cocompact_of _ _ hF⟩,
      Gr_orient _ c, hF, hc1, hconj, ?_⟩
    rw [vol_sim c c0.le, hc, ENNReal.eq_div_iff hl.1 hl.2.1, mul_comm]
    simp
  · rintro r ⟨G, U, c, O, ⟨hD, -⟩, -, hU, hc, hA, rfl⟩
    have hl := lower (by omega) G U c O hD hU hc hA
    rw [ENNReal.le_div_iff_mul_le (Or.inl hl.1) (Or.inl hl.2.1)]
    exact hl.2.2
