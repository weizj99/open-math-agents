import OMAStatements.S_mo_88382

-- Problem: Another generalized coupon collector's problem
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_88382.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO88382
open Finset OMA.S_mo_88382
open scoped BigOperators ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Survival weight of the words of length `t`. -/
noncomputable def f (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin t → I, if (∑ i, min (d i) (hits w i)) < k then ∏ j, p (w j) else 0

lemma drawMean_eq_tsum (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    drawMean p k d = ∑' t, f p k d t := rfl

lemma hits_cons {t : ℕ} (i : I) (w : Fin t → I) (j : I) :
    hits (Fin.cons i w : Fin (t+1) → I) j = hits w j + if i = j then 1 else 0 := by
  unfold hits
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

lemma cap_cons_zero {t : ℕ} (d : I → ℕ) (i : I) (w : Fin t → I) (h : d i = 0) :
    (∑ j, min (d j) (hits (Fin.cons i w : Fin (t+1) → I) j))
      = ∑ j, min (d j) (hits w j) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hits_cons]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [hij]

lemma cap_cons_pos {t : ℕ} (d : I → ℕ) (i : I) (w : Fin t → I) (h : d i ≠ 0) :
    (∑ j, min (d j) (hits (Fin.cons i w : Fin (t+1) → I) j))
      = (∑ j, min (takeOne d i j) (hits w j)) + 1 := by
  rw [← Finset.add_sum_erase univ
      (fun j => min (d j) (hits (Fin.cons i w : Fin (t+1) → I) j)) (mem_univ i),
    ← Finset.add_sum_erase univ (fun j => min (takeOne d i j) (hits w j)) (mem_univ i)]
  have h1 : ∑ j ∈ univ.erase i, min (d j) (hits (Fin.cons i w : Fin (t+1) → I) j)
      = ∑ j ∈ univ.erase i, min (takeOne d i j) (hits w j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [hits_cons, if_neg (Ne.symm hji), add_zero]
    simp [takeOne, Function.update_of_ne hji]
  have h2 : takeOne d i i = d i - 1 := by simp [takeOne]
  have h3 : hits (Fin.cons i w : Fin (t+1) → I) i = hits w i + 1 := by
    rw [hits_cons, if_pos rfl]
  simp only [h1, h2, h3]
  have : min (d i) (hits w i + 1) = min (d i - 1) (hits w i) + 1 := by
    rw [Nat.min_def, Nat.min_def]; split_ifs <;> omega
  omega

lemma sum_cons {t : ℕ} (g : (Fin (t+1) → I) → ℝ≥0∞) :
    ∑ w, g w = ∑ i, ∑ w' : Fin t → I, g (Fin.cons i w') := by
  calc ∑ w, g w = ∑ x : I × (Fin t → I), g (Fin.cons x.1 x.2) :=
        (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t+1) => I))
          (fun x => g (Fin.cons x.1 x.2)) g (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type' (fun i w' => g (Fin.cons i w'))

lemma f_zero_k (p : I → ℝ≥0∞) (d : I → ℕ) (t : ℕ) : f p 0 d t = 0 := by
  simp [f]

lemma f_zero_t (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) : f p (k+1) d 0 = 1 := by
  simp [f, hits]

lemma f_succ (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) :
    f p (k+1) d (t+1) = ∑ i, (if d i = 0 then p i * f p (k+1) d t
      else p i * f p k (takeOne d i) t) := by
  unfold f
  rw [sum_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : d i = 0
  · rw [if_pos h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [cap_cons_zero d i w h, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs <;> simp
  · rw [if_neg h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [cap_cons_pos d i w h, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.add_lt_add_iff_right]
    split_ifs <;> simp

lemma inv_fix (r : ℝ≥0∞) : (1 - r)⁻¹ = 1 + r * (1 - r)⁻¹ := by
  have h : (∑' n : ℕ, r ^ n) = 1 + r * ∑' n : ℕ, r ^ n := by
    rw [← ENNReal.tsum_mul_left]
    rw [tsum_eq_zero_add' (f := fun n : ℕ => r ^ n) ENNReal.summable]
    simp [pow_succ']
  rw [ENNReal.tsum_geometric] at h
  exact h

lemma lower (r a D : ℝ≥0∞) (hD : D = a + r * D) : (1 - r)⁻¹ * a ≤ D := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ j ∈ range n, r ^ (j + 1) * a = r * ∑ j ∈ range n, r ^ j * a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_range_succ', h, pow_zero, one_mul, add_comm]
    calc a + r * ∑ j ∈ range n, r ^ j * a ≤ a + r * D := by gcongr
      _ = D := hD.symm

lemma comb (p : I → ℝ≥0∞) (d : I → ℕ) (W : I → ℝ≥0∞) (X : ℝ≥0∞) :
    (∑ i, if d i = 0 then p i * X else p i * W i)
      = rejected p d * X + ∑ i, if d i = 0 then 0 else p i * W i := by
  unfold rejected
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- One step of the recursion, with the values one level down given. -/
lemma core (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (W : I → ℝ≥0∞)
    (hW : ∀ i, ∑' t, f p k (takeOne d i) t = W i) :
    ∑' t, f p (k+1) d t
      = (1 - rejected p d)⁻¹ * (1 + ∑ i, if d i = 0 then 0 else p i * W i) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0∞, c = ∑ i, if d i = 0 then 0 else p i * W i := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ≥0∞, D = ∑' t, f p (k+1) d t := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ≥0∞, B = (1 - rejected p d)⁻¹ * (1 + c) := ⟨_, rfl⟩
  rw [← hc, ← hDdef, ← hBdef]
  have hcomb : ∀ X : ℝ≥0∞, (∑ i, if d i = 0 then p i * X else p i * W i)
      = rejected p d * X + c := fun X => by rw [hc]; exact comb p d W X
  -- the fixed point equation for D
  have h1 : D = f p (k+1) d 0 + ∑' t, f p (k+1) d (t+1) := by
    rw [hDdef]
    exact tsum_eq_zero_add' (f := fun t => f p (k+1) d t) ENNReal.summable
  have h2 : ∑' t, f p (k+1) d (t+1) = rejected p d * D + c := by
    rw [← hcomb D]
    have e1 : ∀ t, f p (k+1) d (t+1) = ∑' i, (if d i = 0 then p i * f p (k+1) d t
        else p i * f p k (takeOne d i) t) := fun t => by
      rw [tsum_fintype]; exact f_succ p k d t
    rw [tsum_congr e1, ENNReal.tsum_comm, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : d i = 0
    · simp only [if_pos h]; rw [ENNReal.tsum_mul_left, hDdef]
    · simp only [if_neg h]; rw [ENNReal.tsum_mul_left, hW i]
  have hD : D = (1 + c) + rejected p d * D := by
    calc D = f p (k+1) d 0 + ∑' t, f p (k+1) d (t+1) := h1
      _ = (1 + c) + rejected p d * D := by rw [h2, f_zero_t]; ring
  have hB : B = (1 + c) + rejected p d * B := by
    rw [hBdef]
    conv_lhs => rw [inv_fix (rejected p d)]
    ring
  have hlow : B ≤ D := by
    rw [hBdef]; exact lower _ _ _ hD
  have hup : ∀ T, ∑ t ∈ range T, f p (k+1) d t ≤ B := by
    intro T
    induction T with
    | zero => simp
    | succ T ihT =>
      rw [Finset.sum_range_succ', f_zero_t]
      have h3 : ∑ t ∈ range T, f p (k+1) d (t+1) ≤ rejected p d * B + c := by
        rw [← hcomb B]
        rw [Finset.sum_congr rfl (fun t _ => f_succ p k d t), Finset.sum_comm]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : d i = 0
        · simp only [if_pos h]; rw [← Finset.mul_sum]; gcongr
        · simp only [if_neg h]; rw [← Finset.mul_sum]; gcongr
          rw [← hW i]; exact ENNReal.sum_le_tsum _
      calc ∑ t ∈ range T, f p (k+1) d (t+1) + 1 ≤ (rejected p d * B + c) + 1 := by gcongr
        _ = (1 + c) + rejected p d * B := by ring
        _ = B := hB.symm
  have hup' : D ≤ B := by
    rw [hDdef]; exact ENNReal.tsum_le_of_sum_range_le hup
  exact le_antisymm hup' hlow

theorem drawMean_eq (p : I → ℝ≥0∞) :
    ∀ (k : ℕ) (d : I → ℕ), drawMean p k d = value p k d := by
  intro k
  induction k with
  | zero =>
    intro d
    rw [drawMean_eq_tsum]
    simp [f_zero_k, value]
  | succ k ih =>
    intro d
    rw [drawMean_eq_tsum]
    have h := core p k d (fun i => value p k (takeOne d i))
      (fun i => by rw [← drawMean_eq_tsum]; exact ih _)
    rw [h]
    rfl

lemma cap_takeOne (p : I → ℝ≥0∞) (d : I → ℕ) (i : I) (hp : p i ≠ 0) (hd : d i ≠ 0) :
    capacity p (takeOne d i) + 1 = capacity p d := by
  unfold capacity
  rw [← Finset.add_sum_erase univ (fun j => if p j = 0 then 0 else takeOne d i j) (mem_univ i),
    ← Finset.add_sum_erase univ (fun j => if p j = 0 then 0 else d j) (mem_univ i)]
  have h1 : ∑ j ∈ univ.erase i, (if p j = 0 then 0 else takeOne d i j)
      = ∑ j ∈ univ.erase i, (if p j = 0 then 0 else d j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [takeOne, Function.update_of_ne hji]
  have h2 : takeOne d i i = d i - 1 := by simp [takeOne]
  simp only [h1, h2, if_neg hp]
  omega

lemma sum_split (p : I → ℝ≥0∞) (d : I → ℕ) :
    ∑ i, p i = rejected p d + ∑ i, if d i = 0 then 0 else p i := by
  unfold rejected
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma rejected_lt_one (p : I → ℝ≥0∞) (d : I → ℕ) (hp : ∑ i, p i = 1) (i : I)
    (hpi : p i ≠ 0) (hdi : d i ≠ 0) : rejected p d < 1 := by
  have hs := sum_split p d
  rw [hp] at hs
  have hq : (∑ j, if d j = 0 then 0 else p j) ≠ 0 := by
    intro h0
    have := (Finset.sum_eq_zero_iff.mp h0) i (mem_univ i)
    simp [hdi, hpi] at this
  have hr : rejected p d ≠ ∞ := by
    intro h; rw [h] at hs; simp at hs
  calc rejected p d < rejected p d + ∑ j, (if d j = 0 then 0 else p j) :=
        ENNReal.lt_add_right hr hq
    _ = 1 := hs.symm

lemma exists_of_rejected_lt_one (p : I → ℝ≥0∞) (d : I → ℕ) (hp : ∑ i, p i = 1)
    (hr : rejected p d < 1) : ∃ i, d i ≠ 0 ∧ p i ≠ 0 := by
  by_contra hne
  push Not at hne
  have : rejected p d = 1 := by
    rw [← hp]
    unfold rejected
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact (hne i h).symm
  exact absurd this hr.ne

theorem value_ne_top_iff (p : I → ℝ≥0∞) (hp : ∑ i, p i = 1) :
    ∀ (k : ℕ) (d : I → ℕ), value p k d ≠ ∞ ↔ k ≤ capacity p d := by
  have hpt : ∀ i, p i ≠ ∞ := fun i h => by
    have : p i ≤ ∑ j, p j := Finset.single_le_sum (fun _ _ => by simp) (mem_univ i)
    rw [hp, h] at this
    simp at this
  intro k
  induction k with
  | zero => intro d; simp [value]
  | succ k ih =>
    intro d
    have hval : value p (k+1) d = (1 - rejected p d)⁻¹ *
      (1 + ∑ i, if d i = 0 then 0 else p i * value p k (takeOne d i)) := rfl
    rw [hval]
    constructor
    · intro hfin
      have hinv : (1 - rejected p d)⁻¹ ≠ ∞ := by
        intro h
        apply hfin
        rw [h]
        exact ENNReal.top_mul (by simp)
      have hr : rejected p d < 1 := by
        rw [ENNReal.inv_ne_top] at hinv
        exact tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hinv)
      obtain ⟨i, hdi, hpi⟩ := exists_of_rejected_lt_one p d hp hr
      have hinv0 : (1 - rejected p d)⁻¹ ≠ 0 := by
        rw [ENNReal.inv_ne_zero]
        exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      have hsum : (1 + ∑ j, if d j = 0 then 0 else p j * value p k (takeOne d j)) ≠ ∞ := by
        intro h
        apply hfin
        rw [h]
        exact ENNReal.mul_top hinv0
      have hsum' : (∑ j, if d j = 0 then 0 else p j * value p k (takeOne d j)) ≠ ∞ := by
        intro h; apply hsum; rw [h]; simp
      have hterm := (ENNReal.sum_ne_top.mp hsum') i (mem_univ i)
      rw [if_neg hdi] at hterm
      have hv : value p k (takeOne d i) ≠ ∞ := by
        intro h; apply hterm; rw [h]; exact ENNReal.mul_top hpi
      have h5 := (ih (takeOne d i)).mp hv
      have h6 := cap_takeOne p d i hpi hdi
      omega
    · intro hcap
      have hex : ∃ i, p i ≠ 0 ∧ d i ≠ 0 := by
        by_contra hne
        push Not at hne
        have : capacity p d = 0 := by
          unfold capacity
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases h : p i = 0
          · simp [h]
          · simp [h, hne i h]
        omega
      obtain ⟨i, hpi, hdi⟩ := hex
      have hr := rejected_lt_one p d hp i hpi hdi
      refine ENNReal.mul_ne_top ?_ ?_
      · rw [ENNReal.inv_ne_top]; exact (tsub_pos_iff_lt.mpr hr).ne'
      · refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩
        refine ENNReal.sum_ne_top.mpr fun j _ => ?_
        by_cases hdj : d j = 0
        · simp [hdj]
        · rw [if_neg hdj]
          by_cases hpj : p j = 0
          · simp [hpj]
          · refine ENNReal.mul_ne_top (hpt j) ?_
            have h6 := cap_takeOne p d j hpj hdj
            exact (ih (takeOne d j)).mpr (by omega)

end MO88382

theorem OMA.solution : type_of% @OMA.S_mo_88382.main := by
  intro L p d N hp _ _ _
  have h := MO88382.drawMean_eq p N d
  refine ⟨h, ?_⟩
  rw [h]
  exact MO88382.value_ne_top_iff p hp N d
