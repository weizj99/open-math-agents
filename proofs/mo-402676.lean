import OMAStatements.S_mo_402676

-- Problem: Concentration of $k$-th pairwise distance of random points in a unit square
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_402676.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal

namespace LTS402676

open OMA.S_mo_402676

lemma kth_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (k : ℕ) (hk : k < s.card) (ε : ℝ)
    (h : ∀ i ∈ s, g i ≤ f i + ε) : kth s g k ≤ kth s f k + ε := by
  unfold kth
  have hne : {t : ℝ | k < (s.filter (fun i => f i ≤ t)).card}.Nonempty := by
    refine ⟨∑ i ∈ s, |f i|, ?_⟩
    have : s.filter (fun i => f i ≤ ∑ i ∈ s, |f i|) = s := by
      apply Finset.filter_true_of_mem
      intro i hi
      exact (le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |f i|) (fun j _ => abs_nonneg _) hi)
    simp only [Set.mem_ofPred_eq, this]
    exact hk
  have hbdd : BddBelow {t : ℝ | k < (s.filter (fun i => g i ≤ t)).card} := by
    refine ⟨-∑ i ∈ s, |g i|, ?_⟩
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht
    have hpos : 0 < (s.filter (fun i => g i ≤ t)).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hi
    have h1 : |g i| ≤ ∑ i ∈ s, |g i| :=
      Finset.single_le_sum (f := fun i => |g i|) (fun j _ => abs_nonneg _) hi.1
    have h2 := neg_abs_le (g i)
    linarith [hi.2]
  have key : sInf {t : ℝ | k < (s.filter (fun i => g i ≤ t)).card} - ε ≤
      sInf {t : ℝ | k < (s.filter (fun i => f i ≤ t)).card} := by
    apply le_csInf hne
    intro t ht
    have hmem : t + ε ∈ {t : ℝ | k < (s.filter (fun i => g i ≤ t)).card} := by
      simp only [Set.mem_ofPred_eq] at ht ⊢
      apply lt_of_lt_of_le ht
      apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by linarith [h i hi.1]⟩
    linarith [csInf_le hbdd hmem]
  linarith

lemma kth_abs {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (k : ℕ) (hk : k < s.card) (ε : ℝ)
    (h : ∀ i ∈ s, |f i - g i| ≤ ε) : |kth s f k - kth s g k| ≤ ε := by
  have h1 := kth_le s f g k hk ε (fun i hi => by have := abs_le.mp (h i hi); linarith)
  have h2 := kth_le s g f k hk ε (fun i hi => by have := abs_le.mp (h i hi); linarith)
  rw [abs_le]
  constructor <;> linarith

lemma card_pairs (n : ℕ) : (pairIndices n).card = n.choose 2 := by
  unfold pairIndices
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have h : ∀ j : Fin n, (∑ i : Fin n, if i < j then 1 else 0) = (j : ℕ) := by
    intro j
    rw [← Finset.card_filter]
    have e : (Finset.univ.filter (fun i : Fin n => i < j)) = Finset.Iio j := by
      ext i
      simp
    rw [e, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

lemma point_dist {n : ℕ} (x y : Sample n) (δ : ℝ) (h : ∀ c, |x c - y c| ≤ δ) (i : Fin n) :
    dist (point x i) (point y i) ≤ Real.sqrt 2 * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h (i, 0))
  have h0 := abs_le.mp (h (i, 0))
  have h1 := abs_le.mp (h (i, 1))
  unfold point
  rw [Complex.dist_mk]
  calc Real.sqrt ((x (i, 0) - y (i, 0)) ^ 2 + (x (i, 1) - y (i, 1)) ^ 2)
      ≤ Real.sqrt (2 * δ ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith
    _ = Real.sqrt 2 * δ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hδ]

lemma X_close {n : ℕ} (k : ℕ) (hk : k < n.choose 2) (x y : Sample n) (δ : ℝ)
    (h : ∀ c, |x c - y c| ≤ δ) :
    |distanceOrder k x - distanceOrder k y| ≤ 2 * Real.sqrt 2 * δ := by
  unfold distanceOrder
  apply kth_abs _ _ _ _ (by rw [card_pairs]; exact hk)
  intro p _
  have h3 := dist_dist_dist_le (point x p.1) (point x p.2) (point y p.1) (point y p.2)
  rw [Real.dist_eq] at h3
  linarith [point_dist x y δ h p.1, point_dist x y δ h p.2]

lemma X_cont {n : ℕ} (k : ℕ) (hk : k < n.choose 2) :
    Continuous (distanceOrder (n := n) k) := by
  have hL : LipschitzWith (Real.toNNReal (2 * Real.sqrt 2)) (distanceOrder (n := n) k) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    apply X_close k hk
    intro c
    have h3 := dist_le_pi_dist x y c
    rwa [Real.dist_eq] at h3
  exact hL.continuous

lemma grid_near (q : ℕ) (hq : 0 < q) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - (((gridIndex q hq x).val : ℝ) + 1 / 2) / q| ≤ 1 / (2 * q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqx : 0 ≤ (q : ℝ) * x := mul_nonneg hq'.le hx.1
  have hval : (gridIndex q hq x).val = min (q - 1) ⌊(q : ℝ) * x⌋₊ := rfl
  rw [hval]
  generalize hj : min (q - 1) ⌊(q : ℝ) * x⌋₊ = j
  have hlo : (j : ℝ) ≤ q * x := by
    have h3 : (j : ℝ) ≤ (⌊(q : ℝ) * x⌋₊ : ℝ) := by
      rw [← hj]
      exact_mod_cast min_le_right _ _
    exact h3.trans (Nat.floor_le hqx)
  have hhi : (q : ℝ) * x ≤ j + 1 := by
    rcases le_total ⌊(q : ℝ) * x⌋₊ (q - 1) with h | h
    · have h3 : j = ⌊(q : ℝ) * x⌋₊ := by rw [← hj]; exact min_eq_right h
      rw [h3]
      exact (Nat.lt_floor_add_one _).le
    · have h3 : j = q - 1 := by rw [← hj]; exact min_eq_left h
      have hc : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq]
        simp
      rw [h3, hc]
      nlinarith [hx.2]
  have e : x - ((j : ℝ) + 1 / 2) / q = (q * x - j - 1 / 2) / q := by
    field_simp
    ring
  have e2 : (1 : ℝ) / (2 * q) = (1 / 2) / q := by
    field_simp
  rw [e, abs_div, abs_of_pos hq', e2]
  apply div_le_div_of_nonneg_right _ hq'.le
  rw [abs_le]
  constructor <;> linarith

lemma grid_of_mem (q : ℕ) (hq : 0 < q) (j : Fin q) (x : ℝ)
    (hx : x ∈ Set.Ico ((j.val : ℝ) / q) (((j.val : ℝ) + 1) / q)) :
    gridIndex q hq x = j ∧ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (j.val : ℝ) ≤ q * x := by
    have h3 := (div_le_iff₀ hq').mp hx.1
    linarith
  have h2 : (q : ℝ) * x < j.val + 1 := by
    have h3 := (lt_div_iff₀ hq').mp hx.2
    linarith
  have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hjq : (j.val : ℝ) + 1 ≤ q := by exact_mod_cast j.isLt
  have hfl : ⌊(q : ℝ) * x⌋₊ = j.val := (Nat.floor_eq_iff (by linarith)).mpr ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · apply Fin.ext
    show min (q - 1) ⌊(q : ℝ) * x⌋₊ = j.val
    rw [hfl]
    have := j.isLt
    omega
  · apply le_of_mul_le_mul_left _ hq'
    linarith
  · apply le_of_mul_le_mul_left _ hq'
    linarith

lemma fibre_measure (q : ℕ) (hq : 0 < q) (j : Fin q) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (gridIndex q hq ⁻¹' {j}) = (q : ℝ≥0∞)⁻¹ := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Measure.restrict_apply' measurableSet_Icc]
  have hlen : ENNReal.ofReal (((j.val : ℝ) + 1) / q - (j.val : ℝ) / q) = (q : ℝ≥0∞)⁻¹ := by
    have e : ((j.val : ℝ) + 1) / q - (j.val : ℝ) / q = (q : ℝ)⁻¹ := by
      field_simp
      ring
    rw [e, ENNReal.ofReal_inv_of_pos hq', ENNReal.ofReal_natCast]
  apply le_antisymm
  · calc volume (gridIndex q hq ⁻¹' {j} ∩ Set.Icc (0 : ℝ) 1)
        ≤ volume (Set.Icc ((j.val : ℝ) / q) (((j.val : ℝ) + 1) / q)) := by
          apply measure_mono
          rintro x ⟨hx1, hx2⟩
          have h3 := grid_near q hq x hx2
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hx1
          rw [hx1, abs_le] at h3
          have e1 : (j.val : ℝ) / q = ((j.val : ℝ) + 1 / 2) / q - 1 / (2 * q) := by
            field_simp
            ring
          have e2 : ((j.val : ℝ) + 1) / q = ((j.val : ℝ) + 1 / 2) / q + 1 / (2 * q) := by
            field_simp
            ring
          constructor
          · rw [e1]; linarith
          · rw [e2]; linarith
      _ = (q : ℝ≥0∞)⁻¹ := by rw [Real.volume_Icc, hlen]
  · calc (q : ℝ≥0∞)⁻¹ = volume (Set.Ico ((j.val : ℝ) / q) (((j.val : ℝ) + 1) / q)) := by
          rw [Real.volume_Ico, hlen]
      _ ≤ volume (gridIndex q hq ⁻¹' {j} ∩ Set.Icc (0 : ℝ) 1) := by
          apply measure_mono
          intro x hx
          obtain ⟨h1, h2⟩ := grid_of_mem q hq j x hx
          exact ⟨Set.mem_singleton_iff.mpr h1, h2⟩

lemma gridIndex_meas (q : ℕ) (hq : 0 < q) : Measurable (gridIndex q hq) := by
  have h : gridIndex q hq =
      (fun m : ℕ => (⟨min (q - 1) m, by have := min_le_left (q - 1) m; omega⟩ : Fin q)) ∘
        (fun x : ℝ => ⌊(q : ℝ) * x⌋₊) := rfl
  rw [h]
  exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

lemma encode_meas (n q : ℕ) (hq : 0 < q) : Measurable (encode (n := n) q hq) :=
  measurable_pi_lambda _ (fun c => (gridIndex_meas q hq).comp (measurable_pi_apply c))

lemma cell_measure (n q : ℕ) (hq : 0 < q) (a : Grid n q) :
    cube n (encode q hq ⁻¹' {a}) = ((Fintype.card (Grid n q) : ℕ) : ℝ≥0∞)⁻¹ := by
  have hset : (encode (n := n) q hq ⁻¹' {a}) =
      Set.pi Set.univ (fun c => gridIndex q hq ⁻¹' {a c}) := by
    ext x
    simp [encode, funext_iff]
  rw [hset]
  unfold cube
  rw [Measure.pi_pi]
  simp only [fibre_measure]
  rw [Finset.prod_const, ← ENNReal.inv_pow]
  congr 1
  simp [Fintype.card_pi]

theorem main' (n k q : ℕ) (hk : k < n.choose 2) (hq : 0 < q) :
    (∀ x : Sample n, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      |distanceOrder k x - distanceOrder k (centers (encode q hq x))| ≤ Real.sqrt 2 / q) ∧
    |(∫ x, distanceOrder k x ∂(cube n)) - gridMean n k q| ≤ Real.sqrt 2 / q ∧
    ∀ t : ℝ,
      gridTail n k q (t + 2 * (Real.sqrt 2 / q)) ≤
        cube n {x | t ≤ |distanceOrder k x - ∫ x, distanceOrder k x ∂(cube n)|} ∧
      cube n {x | t ≤ |distanceOrder k x - ∫ x, distanceOrder k x ∂(cube n)|} ≤
        gridTail n k q (t - 2 * (Real.sqrt 2 / q)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  generalize hε : Real.sqrt 2 / (q : ℝ) = ε
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure (cube n) := by unfold cube; infer_instance
  have h1 : ∀ x : Sample n, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      |distanceOrder k x - distanceOrder k (centers (encode q hq x))| ≤ ε := by
    intro x hx
    have h3 := X_close k hk x (centers (encode q hq x)) (1 / (2 * q))
      (fun c => grid_near q hq (x c) (hx c))
    have e : 2 * Real.sqrt 2 * (1 / (2 * (q : ℝ))) = ε := by
      rw [← hε]
      field_simp
    rwa [e] at h3
  have hae : ∀ᵐ x ∂cube n, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    unfold cube
    exact (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_restrict_mem measurableSet_Icc)
  have henc : Measurable (encode (n := n) q hq) := encode_meas n q hq
  have hg : Measurable (fun a : Grid n q => distanceOrder k (centers a)) :=
    measurable_of_countable _
  have hνs : ∀ a : Grid n q, (cube n).map (encode q hq) {a} =
      ((Fintype.card (Grid n q) : ℕ) : ℝ≥0∞)⁻¹ := fun a => by
    rw [Measure.map_apply henc (measurableSet_singleton a)]
    exact cell_measure n q hq a
  have : IsProbabilityMeasure ((cube n).map (encode q hq)) :=
    Measure.isProbabilityMeasure_map henc.aemeasurable
  have hgi : Integrable (fun a : Grid n q => distanceOrder k (centers a))
      ((cube n).map (encode q hq)) := Integrable.of_finite
  have hYint : ∫ x, distanceOrder k (centers (encode q hq x)) ∂cube n = gridMean n k q := by
    have h3 := integral_map (μ := cube n) henc.aemeasurable
      (f := fun a : Grid n q => distanceOrder k (centers a)) hg.aestronglyMeasurable
    rw [← h3, integral_fintype hgi]
    unfold gridMean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Measure.real, hνs, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [div_eq_inv_mul]
  have hYi : Integrable (fun x => distanceOrder k (centers (encode q hq x))) (cube n) :=
    hgi.comp_measurable henc
  have hbd : ∀ᵐ x ∂cube n,
      ‖distanceOrder k x - distanceOrder k (centers (encode q hq x))‖ ≤ ε := by
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs]
    exact h1 x hx
  have hD : Integrable
      (fun x => distanceOrder k x - distanceOrder k (centers (encode q hq x))) (cube n) :=
    Integrable.of_bound ((X_cont k hk).aestronglyMeasurable.sub hYi.aestronglyMeasurable) ε hbd
  have hXi : Integrable (fun x => distanceOrder (n := n) k x) (cube n) := by
    have e : (fun x => distanceOrder (n := n) k x) =
        (fun x => (distanceOrder k x - distanceOrder k (centers (encode q hq x))) +
          distanceOrder k (centers (encode q hq x))) := by
      funext x
      ring
    rw [e]
    exact hD.add hYi
  have h2 : |(∫ x, distanceOrder k x ∂(cube n)) - gridMean n k q| ≤ ε := by
    rw [← hYint, ← integral_sub hXi hYi]
    have h3 := norm_integral_le_of_norm_le_const hbd
    simpa using h3
  have htail : ∀ s : ℝ, gridTail n k q s =
      cube n {x | s ≤ |distanceOrder k (centers (encode q hq x)) - gridMean n k q|} := by
    intro s
    have e : {x : Sample n | s ≤ |distanceOrder k (centers (encode q hq x)) - gridMean n k q|} =
        encode q hq ⁻¹' ((Finset.univ.filter (fun a : Grid n q =>
          s ≤ |distanceOrder k (centers a) - gridMean n k q|) : Finset (Grid n q)) :
            Set (Grid n q)) := by
      ext x
      simp
    rw [e, ← Measure.map_apply henc (Finset.measurableSet _), ← sum_measure_singleton]
    simp only [hνs, Finset.sum_const, nsmul_eq_mul]
    unfold gridTail
    rw [div_eq_mul_inv]
  refine ⟨h1, h2, ?_⟩
  intro t
  constructor
  · rw [htail]
    refine measure_mono_ae (hae.mono fun x hx hxs => ?_)
    have a1 := h1 x hx
    have hxs' : t + 2 * ε ≤
        |distanceOrder k (centers (encode q hq x)) - gridMean n k q| := hxs
    show t ≤ |distanceOrder k x - ∫ x, distanceOrder k x ∂(cube n)|
    have e : distanceOrder k (centers (encode q hq x)) - gridMean n k q =
        (distanceOrder k x - ∫ x, distanceOrder k x ∂(cube n)) +
        (-(distanceOrder k x - distanceOrder k (centers (encode q hq x)))) +
        ((∫ x, distanceOrder k x ∂(cube n)) - gridMean n k q) := by ring
    have h3 := abs_add_three (distanceOrder k x - ∫ x, distanceOrder k x ∂(cube n))
      (-(distanceOrder k x - distanceOrder k (centers (encode q hq x))))
      ((∫ x, distanceOrder k x ∂(cube n)) - gridMean n k q)
    rw [← e, abs_neg] at h3
    linarith
  · rw [htail]
    refine measure_mono_ae (hae.mono fun x hx hxs => ?_)
    have a1 := h1 x hx
    have hxs' : t ≤ |distanceOrder k x - ∫ x, distanceOrder k x ∂(cube n)| := hxs
    show t - 2 * ε ≤ |distanceOrder k (centers (encode q hq x)) - gridMean n k q|
    have e : distanceOrder k x - ∫ x, distanceOrder k x ∂(cube n) =
        (distanceOrder k (centers (encode q hq x)) - gridMean n k q) +
        (distanceOrder k x - distanceOrder k (centers (encode q hq x))) +
        (-((∫ x, distanceOrder k x ∂(cube n)) - gridMean n k q)) := by ring
    have h3 := abs_add_three (distanceOrder k (centers (encode q hq x)) - gridMean n k q)
      (distanceOrder k x - distanceOrder k (centers (encode q hq x)))
      (-((∫ x, distanceOrder k x ∂(cube n)) - gridMean n k q))
    rw [← e, abs_neg] at h3
    linarith

end LTS402676

theorem OMA.solution : type_of% @OMA.S_mo_402676.main := by
  intro n k q _ hk hq
  exact LTS402676.main' n k q hk hq
