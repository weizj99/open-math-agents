import OMAStatements.S_mo_342771

-- Problem: Approximating a volume along a submersion
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_342771.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS342771
open MeasureTheory Set Filter OMA.S_mo_342771
open scoped ENNReal Topology

/-- The points of the circle that the Riemann sums sample. -/
def samplePts : Set CircleT :=
  range (fun p : ℕ × ℕ => (((p.1 : ℝ) / (p.2 : ℝ) : ℝ) : CircleT))

theorem noAtoms_circle : NullSingletonClass (volume : Measure CircleT) := by
  refine ⟨fun x => ?_⟩
  by_contra h
  have hpos : (0 : ℝ≥0∞) < volume ({x} : Set CircleT) := pos_iff_ne_zero.mpr h
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hsub : ({x} : Set CircleT) ⊆ Metric.closedBall x ((r : ℝ) / 4) := by
    intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    exact Metric.mem_closedBall_self (by positivity)
  have h1 : volume ({x} : Set CircleT) ≤ ENNReal.ofReal (min 1 (2 * ((r : ℝ) / 4))) := by
    calc volume ({x} : Set CircleT) ≤ volume (Metric.closedBall x ((r : ℝ) / 4)) :=
          measure_mono hsub
      _ = ENNReal.ofReal (min 1 (2 * ((r : ℝ) / 4))) := by rw [AddCircle.volume_closedBall]
  have h2 : ENNReal.ofReal (min 1 (2 * ((r : ℝ) / 4))) ≤ ENNReal.ofReal (r : ℝ) := by
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (min_le_right _ _) (by linarith)
  have h3 : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have : volume ({x} : Set CircleT) ≤ (r : ℝ≥0∞) := h3 ▸ (h1.trans h2)
  exact absurd hr (not_lt.mpr this)

theorem exists_small_open :
    ∃ U : Set CircleT, samplePts ⊆ U ∧ IsOpen U ∧ volume U < (2 : ℝ≥0∞)⁻¹ := by
  have := noAtoms_circle
  have hc : samplePts.Countable := countable_range _
  have h0 : volume samplePts = 0 := hc.measure_zero _
  obtain ⟨U, hU, hUo, hlt⟩ := samplePts.exists_isOpen_lt_add (μ := volume)
    (by rw [h0]; exact ENNReal.zero_ne_top) (ε := (2 : ℝ≥0∞)⁻¹) (by simp)
  refine ⟨U, hU, hUo, ?_⟩
  rwa [h0, zero_add] at hlt

def X (U : Set CircleT) : Set (CircleT × ℝ) :=
  (univ : Set CircleT) ×ˢ Ioo (0 : ℝ) 1 ∪ U ×ˢ Ioo (0 : ℝ) 2

theorem fiber_eq (U : Set CircleT) (t : CircleT) (ht : t ∈ U) :
    Prod.mk t ⁻¹' X U = Ioo (0 : ℝ) 2 := by
  ext y
  simp only [X, mem_preimage, mem_union, mem_prod, mem_univ, true_and, mem_Ioo]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_, h⟩)
    · exact ⟨h1, by linarith⟩
    · exact h
  · intro h
    exact Or.inr ⟨ht, h⟩

theorem sampled_eq (U : Set CircleT) (hU : samplePts ⊆ U) (k : ℕ) :
    sampled (X U) k = 2 * (k : ℝ≥0∞) := by
  unfold sampled
  have : ∀ j : Fin k, fiberVol (X U) (((j.val : ℝ) / (k : ℝ) : ℝ) : CircleT) = 2 := by
    intro j
    unfold fiberVol
    rw [fiber_eq U _ (hU ⟨(j.val, k), rfl⟩), Real.volume_Ioo]
    norm_num
  rw [Finset.sum_congr rfl (fun j _ => this j)]
  simp [mul_comm]

theorem volume_lt (U : Set CircleT) (hU : volume U < (2 : ℝ≥0∞)⁻¹) :
    volume (X U) < 2 := by
  have h1 : volume ((univ : Set CircleT) ×ˢ Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, AddCircle.measure_univ, Real.volume_Ioo]
    norm_num
  have h2 : volume (U ×ˢ Ioo (0 : ℝ) 2) = volume U + volume U := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    norm_num
    rw [mul_two]
  have h3 : volume U + volume U < 1 := by
    calc volume U + volume U < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := ENNReal.add_lt_add hU hU
      _ = 1 := ENNReal.inv_two_add_inv_two
  calc volume (X U) ≤ volume ((univ : Set CircleT) ×ˢ Ioo (0 : ℝ) 1)
        + volume (U ×ˢ Ioo (0 : ℝ) 2) := measure_union_le _ _
    _ = 1 + (volume U + volume U) := by rw [h1, h2]
    _ < 1 + 1 := ENNReal.add_lt_add_left ENNReal.one_ne_top h3
    _ = 2 := one_add_one_eq_two

end LTS342771

open MeasureTheory Set Filter OMA.S_mo_342771 LTS342771 in
open scoped ENNReal Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342771.main) := by
  intro h
  obtain ⟨U, hU, hUo, hlt⟩ := exists_small_open
  have hopen : IsOpen (X U) :=
    (isOpen_univ.prod isOpen_Ioo).union (hUo.prod isOpen_Ioo)
  have hne : ∀ t : CircleT, ∃ y : ℝ, (t, y) ∈ X U := by
    intro t
    refine ⟨1 / 2, Or.inl ⟨mem_univ _, ?_⟩⟩
    constructor <;> norm_num
  have hfin : ∀ k : ℕ, 0 < k → sampled (X U) k < ⊤ := by
    intro k _
    rw [sampled_eq U hU k]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have htend : Tendsto (fun k : ℕ => sampled (X U) k / k) atTop (𝓝 (2 : ℝ≥0∞)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [sampled_eq U hU k]
    exact (ENNReal.mul_div_cancel_right (by exact_mod_cast hk.ne') (by simp)).symm
  have := (h (X U) hopen hne hfin 2 (by simp) htend).2
  exact absurd this (volume_lt U hlt).ne
