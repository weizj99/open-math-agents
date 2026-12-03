import OMAStatements.S_mo_71471

-- Problem: More multinomial type integrals over the hypercube
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_71471.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory Finset

namespace Mo71471

/-- The closed multinomial double sum over an arbitrary finite index set. -/
noncomputable def G {ι : Type} [DecidableEq ι] (M : ℕ → ℝ) (s : Finset ι) (k m : ℕ) : ℝ :=
  ∑ p ∈ piAntidiag s k, ∑ q ∈ piAntidiag s m,
    (Nat.multinomial s p : ℝ) * (Nat.multinomial s q : ℝ) * ∏ i ∈ s, M (2 * p i + q i)

/-- The table recurrence for an arbitrary moment sequence. -/
noncomputable def T (M : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, k, m => if k = 0 ∧ m = 0 then 1 else 0
  | n + 1, k, m =>
    ∑ p ∈ range (k + 1), ∑ q ∈ range (m + 1),
      (k.choose p : ℝ) * (m.choose q : ℝ) * M (2 * p + q) * T M n (k - p) (m - q)

theorem boxTable_eq (b a : ℝ) (n k m : ℕ) :
    OMA.S_mo_71471.boxTable b a n k m = T (OMA.S_mo_71471.moment b a) n k m := by
  induction n generalizing k m with
  | zero => simp [OMA.S_mo_71471.boxTable, T]
  | succ n ih => simp [OMA.S_mo_71471.boxTable, T, ih]

theorem G_empty {ι : Type} [DecidableEq ι] (M : ℕ → ℝ) (k m : ℕ) :
    G M (∅ : Finset ι) k m = if k = 0 ∧ m = 0 then 1 else 0 := by
  unfold G
  by_cases hk : k = 0 <;> by_cases hm : m = 0 <;> simp [hk, hm]

theorem G_cons {ι : Type} [DecidableEq ι] (M : ℕ → ℝ) (s : Finset ι) (a : ι) (ha : a ∉ s)
    (k m : ℕ) :
    G M (cons a s ha) k m =
      ∑ x ∈ antidiagonal k, ∑ y ∈ antidiagonal m,
        (k.choose x.1 : ℝ) * (m.choose y.1 : ℝ) * M (2 * x.1 + y.1) * G M s x.2 y.2 := by
  unfold G
  rw [piAntidiag_cons, sum_disjiUnion]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_map]
  rw [piAntidiag_cons]
  simp_rw [sum_disjiUnion, sum_map]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum]
  refine sum_congr rfl fun g hg => ?_
  rw [mul_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_piAntidiag] at hg hh
  have hga : g a = 0 := not_imp_comm.1 (hg.2 a) ha
  have hha : h a = 0 := not_imp_comm.1 (hh.2 a) ha
  rw [HasAntidiagonal.mem_antidiagonal] at hx hy
  have e1 : ∀ i ∈ s, (addRightEmbedding fun t => if t = a then x.1 else 0) g i = g i := by
    intro i hi
    have : i ≠ a := fun h => ha (h ▸ hi)
    simp [this]
  have e2 : ∀ i ∈ s, (addRightEmbedding fun t => if t = a then y.1 else 0) h i = h i := by
    intro i hi
    have : i ≠ a := fun h => ha (h ▸ hi)
    simp [this]
  have e1a : (addRightEmbedding fun t => if t = a then x.1 else 0) g a = x.1 := by simp [hga]
  have e2a : (addRightEmbedding fun t => if t = a then y.1 else 0) h a = y.1 := by simp [hha]
  rw [Nat.multinomial_cons, Nat.multinomial_cons, prod_cons, e1a, e2a,
    sum_congr rfl e1, sum_congr rfl e2, Nat.multinomial_congr e1, Nat.multinomial_congr e2,
    hg.1, hh.1, hx, hy,
    prod_congr rfl (fun i hi => by rw [e1 i hi, e2 i hi])]
  push_cast
  ring

theorem G_eq_T {ι : Type} [DecidableEq ι] (M : ℕ → ℝ) (s : Finset ι) (k m : ℕ) :
    G M s k m = T M s.card k m := by
  induction s using Finset.cons_induction generalizing k m with
  | empty => rw [G_empty]; rfl
  | cons a s ha ih =>
    rw [G_cons, card_cons, T, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun p _ => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun q _ => ?_
    rw [ih]

theorem T_neg (M : ℕ → ℝ) (n k m : ℕ) :
    T (fun j => -M j) n k m = (-1) ^ n * T M n k m := by
  induction n generalizing k m with
  | zero => simp [T]
  | succ n ih =>
    simp only [T, ih, mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    ring

theorem moment_swap (b a : ℝ) :
    OMA.S_mo_71471.moment b a = fun j => -OMA.S_mo_71471.moment a b j := by
  funext j
  unfold OMA.S_mo_71471.moment
  ring

theorem integrand_expand (n k m : ℕ) (x : Fin n → ℝ) :
    (∑ i, x i ^ 2) ^ k * (∑ i, x i) ^ m =
      ∑ p ∈ piAntidiag (univ : Finset (Fin n)) k, ∑ q ∈ piAntidiag (univ : Finset (Fin n)) m,
        ((Nat.multinomial univ p : ℝ) * (Nat.multinomial univ q : ℝ)) *
          ∏ i, (fun t : ℝ => t ^ (2 * p i + q i)) (x i) := by
  rw [sum_pow_eq_sum_piAntidiag, sum_pow_eq_sum_piAntidiag, sum_mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have : ∏ i, (fun t : ℝ => t ^ (2 * p i + q i)) (x i) =
      (∏ i, (x i ^ 2) ^ p i) * ∏ i, x i ^ q i := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only
    rw [pow_add, pow_mul]
  rw [this]
  ring

theorem int_pow (b a : ℝ) (hab : b ≤ a) (j : ℕ) :
    ∫ t, t ^ j ∂(volume.restrict (Set.Ioc b a)) = OMA.S_mo_71471.moment b a j := by
  rw [← intervalIntegral.integral_of_le hab, integral_pow]
  rfl

theorem boxMoment_eq (b a : ℝ) (hab : b ≤ a) (n k m : ℕ) :
    OMA.S_mo_71471.boxMoment b a n k m =
      G (OMA.S_mo_71471.moment b a) (univ : Finset (Fin n)) k m := by
  unfold OMA.S_mo_71471.boxMoment G
  simp_rw [integrand_expand]
  have hint : ∀ (p q : Fin n → ℕ) (c : ℝ),
      Integrable (fun x : Fin n → ℝ => c * ∏ i, (fun t : ℝ => t ^ (2 * p i + q i)) (x i))
        (Measure.pi (fun _ : Fin n => volume.restrict (Set.Ioc b a))) := by
    intro p q c
    refine Integrable.const_mul ?_ c
    refine Integrable.fintype_prod (f := fun i => fun t : ℝ => t ^ (2 * p i + q i)) ?_
    intro i
    exact (continuous_pow _).integrableOn_Ioc
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q _]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hint p q _]
  refine sum_congr rfl fun q _ => ?_
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => volume.restrict (Set.Ioc b a))
    (fun i (t : ℝ) => t ^ (2 * p i + q i))
  rw [integral_const_mul]
  congr 1
  exact h.trans (by simp_rw [int_pow b a hab])

end Mo71471

theorem OMA.solution : type_of% @OMA.S_mo_71471.main := by
  intro b a n k m
  have key : OMA.S_mo_71471.orientedBoxMoment b a n k m =
      Mo71471.T (OMA.S_mo_71471.moment b a) n k m := by
    unfold OMA.S_mo_71471.orientedBoxMoment
    split_ifs with h
    · rw [Mo71471.boxMoment_eq b a h, Mo71471.G_eq_T, card_univ, Fintype.card_fin]
    · rw [Mo71471.boxMoment_eq a b (le_of_not_ge h), Mo71471.G_eq_T, card_univ, Fintype.card_fin,
        Mo71471.moment_swap b a, Mo71471.T_neg]
  refine ⟨by rw [key, Mo71471.boxTable_eq], ?_⟩
  rw [key, ← Fintype.card_fin n, ← card_univ, ← Mo71471.G_eq_T, card_univ, Fintype.card_fin]
  rfl
