import OMAStatements.S_mo_139960

-- Problem: Row subset selection of matrix to optimize condition number
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_139960.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo139960

open Matrix Finset OMA.S_mo_139960
open scoped ComplexOrder MatrixOrder

/-! ### Part 1 and the window at K = 1 -/

lemma window_transpose {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (K : ℝ) (h : window G K) :
    window Gᵀ K := by
  obtain ⟨hK, t, ht, h1, h2⟩ := h
  refine ⟨hK, t, ht, ?_, ?_⟩
  · have := h1.transpose
    simpa [Matrix.transpose_sub, Matrix.transpose_smul] using this
  · have := h2.transpose
    simpa [Matrix.transpose_sub, Matrix.transpose_smul] using this

lemma window_one_iff {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) :
    window G 1 ↔ ∃ t : ℝ, 0 < t ∧ G = (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  constructor
  · rintro ⟨-, t, ht, h1, h2⟩
    simp only [one_pow, mul_one] at h2
    exact ⟨t, ht, le_antisymm (Matrix.le_iff.mpr h2) (Matrix.le_iff.mpr h1)⟩
  · rintro ⟨t, ht, hG⟩
    refine ⟨zero_le_one, t, ht, ?_, ?_⟩
    · rw [hG, sub_self]; exact Matrix.PosSemidef.zero
    · simp only [one_pow, mul_one]
      rw [hG, sub_self]; exact Matrix.PosSemidef.zero

lemma gram_apply {ι : Type*} (A : Matrix ι (Fin 2) ℤ) (S : Finset ι) (j k : Fin 2) :
    selectedComplexGram A S j k = ((∑ x ∈ S, A x j * A x k : ℤ) : ℂ) := by
  simp only [selectedComplexGram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, Matrix.map_apply, id]
  push_cast
  rw [← Finset.sum_coe_sort S (fun x => ((A x j : ℂ)) * (A x k : ℂ))]
  simp

/-! ### Indicators and sums over the four row blocks -/

def ind {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι) : ℤ := if x ∈ S then 1 else 0

lemma ind_cases {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι) :
    ind S x = 0 ∨ ind S x = 1 := by
  unfold ind; split_ifs <;> simp

def uS {n : ℕ} (S : Finset (Rows n)) (i : Fin n) : ℤ := ind S (Sum.inl (Sum.inl i))
def vS {n : ℕ} (S : Finset (Rows n)) (i : Fin n) : ℤ := ind S (Sum.inl (Sum.inr i))
def pS {n : ℕ} (S : Finset (Rows n)) (i : Fin n) : ℤ := ind S (Sum.inr (Sum.inl i))
def qS {n : ℕ} (S : Finset (Rows n)) (i : Fin n) : ℤ := ind S (Sum.inr (Sum.inr i))

lemma sum_rows {n : ℕ} (S : Finset (Rows n)) (f : Rows n → ℤ) :
    ∑ x ∈ S, f x = ∑ i : Fin n,
      (uS S i * f (Sum.inl (Sum.inl i)) + vS S i * f (Sum.inl (Sum.inr i))
        + pS S i * f (Sum.inr (Sum.inl i)) + qS S i * f (Sum.inr (Sum.inr i))) := by
  have h : ∑ x ∈ S, f x = ∑ x : Rows n, ind S x * f x := by
    have := Finset.sum_ite_mem univ S f
    rw [Finset.univ_inter] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro x _
    unfold ind
    split_ifs <;> simp
  rw [h]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, uS, vS, pS, qS]
  ring

lemma card_rows {n : ℕ} (S : Finset (Rows n)) :
    (S.card : ℤ) = ∑ i : Fin n, (uS S i + vS S i + pS S i + qS S i) := by
  have h : (S.card : ℤ) = ∑ x ∈ S, (1 : ℤ) := by simp
  rw [h, sum_rows]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ### The encoding -/

lemma enc_ll0 {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    encoded a (Sum.inl (Sum.inl i)) 0 = large a i + small a i := rfl
lemma enc_ll1 {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    encoded a (Sum.inl (Sum.inl i)) 1 = 0 := rfl
lemma enc_lr0 {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    encoded a (Sum.inl (Sum.inr i)) 0 = large a i - small a i := rfl
lemma enc_lr1 {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    encoded a (Sum.inl (Sum.inr i)) 1 = 0 := rfl
lemma enc_rl0 {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    encoded a (Sum.inr (Sum.inl i)) 0 = 0 := rfl
lemma enc_rl1 {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    encoded a (Sum.inr (Sum.inl i)) 1 = large a i := rfl
lemma enc_rr0 {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    encoded a (Sum.inr (Sum.inr i)) 0 = 0 := rfl
lemma enc_rr1 {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    encoded a (Sum.inr (Sum.inr i)) 1 = small a i := rfl

lemma offdiag {n : ℕ} (a : Fin n → ℕ) (x : Rows n) : encoded a x 0 * encoded a x 1 = 0 := by
  rcases x with (i | i) | (i | i)
  · rw [enc_ll1, mul_zero]
  · rw [enc_lr1, mul_zero]
  · rw [enc_rl0, zero_mul]
  · rw [enc_rr0, zero_mul]

lemma radix_cast {n : ℕ} (a : Fin n → ℕ) :
    (radix a : ℤ) = 4 * ((n : ℤ) + (∑ i, (a i : ℤ)) + 1) := by
  unfold radix; push_cast; rfl

lemma sum_nonneg' {n : ℕ} (a : Fin n → ℕ) : (0 : ℤ) ≤ ∑ i, (a i : ℤ) :=
  Finset.sum_nonneg (fun i _ => Int.natCast_nonneg _)

lemma radix_ge {n : ℕ} (a : Fin n → ℕ) : (4 : ℤ) ≤ radix a := by
  rw [radix_cast]
  have := sum_nonneg' a
  have : (0 : ℤ) ≤ n := Int.natCast_nonneg _
  linarith

lemma large_sq {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    large a i ^ 2 = (radix a : ℤ) ^ (2 * n + 2) * ((radix a : ℤ) ^ 2) ^ (i : ℕ) := by
  unfold large
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

lemma large_small {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    large a i * small a i = (a i : ℤ) * (radix a : ℤ) ^ (2 * n) := by
  unfold large small
  have h : 2 * n = (n + i.val + 1) + (n - (i.val + 1)) := by omega
  rw [h, pow_add]
  ring

lemma large_pos {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : 0 < large a i := by
  unfold large
  have := radix_ge a
  positivity

lemma small_sq_bound {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    0 ≤ small a i ^ 2 ∧
      small a i ^ 2 ≤ (∑ j, (a j : ℤ)) * ((a i : ℤ) * (radix a : ℤ) ^ (2 * n)) := by
  refine ⟨sq_nonneg _, ?_⟩
  have hr := radix_ge a
  have ha0 : (0 : ℤ) ≤ a i := Int.natCast_nonneg _
  have haT : (a i : ℤ) ≤ ∑ j, (a j : ℤ) :=
    Finset.single_le_sum (f := fun j => (a j : ℤ)) (fun j _ => Int.natCast_nonneg _)
      (Finset.mem_univ i)
  have hpow : ((radix a : ℤ) ^ (n - (i.val + 1))) ^ 2 ≤ (radix a : ℤ) ^ (2 * n) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hp0 : (0 : ℤ) ≤ ((radix a : ℤ) ^ (n - (i.val + 1))) ^ 2 := sq_nonneg _
  unfold small
  calc ((a i : ℤ) * (radix a : ℤ) ^ (n - (i.val + 1))) ^ 2
      = ((a i : ℤ) * (a i : ℤ)) * ((radix a : ℤ) ^ (n - (i.val + 1))) ^ 2 := by ring
    _ ≤ ((∑ j, (a j : ℤ)) * (a i : ℤ)) * (radix a : ℤ) ^ (2 * n) :=
        mul_le_mul (mul_le_mul_of_nonneg_right haT ha0) hpow hp0
          (mul_nonneg (sum_nonneg' a) ha0)
    _ = _ := by ring

/-- The difference of the two diagonal Gram entries, block by block. -/
lemma diff {n : ℕ} (a : Fin n → ℕ) (S : Finset (Rows n)) :
    (∑ x ∈ S, encoded a x 0 * encoded a x 0) - ∑ x ∈ S, encoded a x 1 * encoded a x 1
      = ∑ i : Fin n, ((uS S i + vS S i - pS S i) * large a i ^ 2
          + 2 * (uS S i - vS S i) * ((a i : ℤ) * (radix a : ℤ) ^ (2 * n))
          + (uS S i + vS S i - qS S i) * small a i ^ 2) := by
  rw [sum_rows S (fun x => encoded a x 0 * encoded a x 0),
    sum_rows S (fun x => encoded a x 1 * encoded a x 1), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [enc_ll0, enc_ll1, enc_lr0, enc_lr1, enc_rl0, enc_rl1, enc_rr0, enc_rr1]
  linear_combination (2 * (uS S i - vS S i)) * large_small a i

/-! ### Uniqueness of digits -/

lemma digits_zero (B : ℤ) (hB : 0 < B) : ∀ (n : ℕ) (e : Fin n → ℤ), (∀ i, |e i| < B) →
    ∑ i, e i * B ^ (i : ℕ) = 0 → ∀ i, e i = 0
  | 0, _, _, _ => fun j => j.elim0
  | n + 1, e, hb, hs => by
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hs
    have h2 : ∑ i : Fin n, e i.succ * (B ^ (i : ℕ) * B)
        = B * ∑ i : Fin n, e i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h2] at hs
    have h0 : e 0 = 0 :=
      Int.eq_zero_of_abs_lt_dvd (m := B)
        ⟨-∑ i : Fin n, e i.succ * B ^ (i : ℕ), by rw [mul_neg]; linarith⟩ (hb 0)
    have h3 : ∑ i : Fin n, e i.succ * B ^ (i : ℕ) = 0 := by
      rw [h0, zero_add] at hs
      rcases mul_eq_zero.mp hs with h | h
      · exact absurd h hB.ne'
      · exact h
    have ih := digits_zero B hB n (fun i => e i.succ) (fun i => hb _) h3
    intro i
    exact Fin.cases h0 ih i

/-! ### The arithmetic core of the converse -/

lemma core {n : ℕ} (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) (r T : ℤ) (hT : T = ∑ i, a i)
    (hr : 4 * (T + 1) ≤ r) (u v p q s2 : Fin n → ℤ)
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hv : ∀ i, v i = 0 ∨ v i = 1)
    (hp : ∀ i, p i = 0 ∨ p i = 1) (hq : ∀ i, q i = 0 ∨ q i = 1)
    (hs : ∀ i, 0 ≤ s2 i ∧ s2 i ≤ T * (a i * r ^ (2 * n)))
    (hsum : ∑ i, (u i + v i + p i + q i) = 3 * (n : ℤ))
    (hd : 0 = ∑ i : Fin n, ((u i + v i - p i) * (r ^ (2 * n + 2) * (r ^ 2) ^ (i : ℕ))
          + 2 * (u i - v i) * (a i * r ^ (2 * n)) + (u i + v i - q i) * s2 i)) :
    (∀ i, u i + v i = 1) ∧ ∑ i, (u i - v i) * a i = 0 := by
  have hT0 : 0 ≤ T := by rw [hT]; exact Finset.sum_nonneg (fun i _ => ha i)
  have hr0 : 0 < r := by linarith
  have hR : (0 : ℤ) < r ^ (2 * n) := pow_pos hr0 _
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = ∑ i : Fin n, (u i + v i - p i) * (r ^ 2) ^ (i : ℕ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ∑ i : Fin n,
      (2 * (u i - v i) * (a i * r ^ (2 * n)) + (u i + v i - q i) * s2 i) := ⟨_, rfl⟩
  have hsplit : r ^ (2 * n + 2) * E + M = 0 := by
    rw [hd, hE, hM, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hMabs : |M| < r ^ (2 * n + 2) := by
    calc |M| ≤ ∑ i : Fin n,
          |2 * (u i - v i) * (a i * r ^ (2 * n)) + (u i + v i - q i) * s2 i| := by
          rw [hM]; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, (2 + 2 * T) * (a i * r ^ (2 * n)) := by
          apply Finset.sum_le_sum
          intro i _
          have hX : 0 ≤ a i * r ^ (2 * n) := mul_nonneg (ha i) hR.le
          have hTX : 0 ≤ T * (a i * r ^ (2 * n)) := mul_nonneg hT0 hX
          obtain ⟨hY0, hY⟩ := hs i
          rw [abs_le]
          rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;>
            rcases hq i with h3 | h3 <;> rw [h1, h2, h3] <;> constructor <;> nlinarith
      _ = (2 + 2 * T) * T * r ^ (2 * n) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← hT]; ring
      _ < r ^ 2 * r ^ (2 * n) := by
          apply mul_lt_mul_of_pos_right _ hR
          nlinarith
      _ = r ^ (2 * n + 2) := by ring
  have hM0 : M = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := r ^ (2 * n + 2)) ⟨-E, by rw [mul_neg]; linarith⟩ hMabs
  have hE0 : E = 0 := by
    have h : r ^ (2 * n + 2) * E = 0 := by linarith
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (pow_pos hr0 _).ne'
    · exact h
  have h16 : (16 : ℤ) ≤ r ^ 2 := by nlinarith
  have he : ∀ i, u i + v i - p i = 0 := by
    refine digits_zero (r ^ 2) (by positivity) n (fun i => u i + v i - p i) ?_ (hE ▸ hE0)
    intro i
    show |u i + v i - p i| < r ^ 2
    rw [abs_lt]
    rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;>
      rcases hp i with h3 | h3 <;> rw [h1, h2, h3] <;> constructor <;> linarith
  have hs0 : ∑ i : Fin n, (3 - 2 * p i - q i) = 0 := by
    have h1 : ∑ i : Fin n, (3 - 2 * p i - q i)
        = ∑ i : Fin n, ((3 : ℤ) - (u i + v i + p i + q i)) :=
      Finset.sum_congr rfl (fun i _ => by linarith [he i])
    rw [h1, Finset.sum_sub_distrib, hsum]
    simp
    ring
  have hz : ∀ i, 3 - 2 * p i - q i = 0 := by
    intro i
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hs0 i (Finset.mem_univ i)
    intro j _
    rcases hp j with h3 | h3 <;> rcases hq j with h4 | h4 <;> rw [h3, h4] <;> norm_num
  have hp1 : ∀ i, p i = 1 := by
    intro i
    rcases hp i with h3 | h3 <;> rcases hq i with h4 | h4 <;> have := hz i <;> linarith
  have hq1 : ∀ i, q i = 1 := by
    intro i
    rcases hp i with h3 | h3 <;> rcases hq i with h4 | h4 <;> have := hz i <;> linarith
  have huv : ∀ i, u i + v i = 1 := fun i => by linarith [he i, hp1 i]
  refine ⟨huv, ?_⟩
  have hM2 : M = (2 * r ^ (2 * n)) * ∑ i, (u i - v i) * a i := by
    rw [hM, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have : u i + v i - q i = 0 := by linarith [huv i, hq1 i]
    rw [this]
    ring
  rw [hM0] at hM2
  rcases mul_eq_zero.mp hM2.symm with h | h
  · exfalso; linarith
  · exact h

lemma rev {n : ℕ} (a : Fin n → ℕ) (S : Finset (Rows n)) (hcard : S.card = 3 * n)
    (heq : ∑ x ∈ S, encoded a x 0 * encoded a x 0 = ∑ x ∈ S, encoded a x 1 * encoded a x 1) :
    ∃ P : Finset (Fin n), 2 * (∑ i ∈ P, a i) = ∑ i, a i := by
  have hd := diff a S
  rw [heq, sub_self] at hd
  simp only [large_sq] at hd
  have hsum : ∑ i : Fin n, (uS S i + vS S i + pS S i + qS S i) = 3 * (n : ℤ) := by
    rw [← card_rows, hcard]; push_cast; ring
  have hr : 4 * ((∑ i, (a i : ℤ)) + 1) ≤ (radix a : ℤ) := by
    rw [radix_cast]
    have : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    linarith
  obtain ⟨huv, hD⟩ := core (fun i => (a i : ℤ)) (fun i => Int.natCast_nonneg _) (radix a : ℤ)
    (∑ i, (a i : ℤ)) rfl hr (uS S) (vS S) (pS S) (qS S) (fun i => small a i ^ 2)
    (fun i => ind_cases _ _) (fun i => ind_cases _ _) (fun i => ind_cases _ _)
    (fun i => ind_cases _ _) (small_sq_bound a) hsum hd
  refine ⟨Finset.univ.filter (fun i => Sum.inl (Sum.inl i) ∈ S), ?_⟩
  have hP : ∑ i ∈ Finset.univ.filter (fun i => Sum.inl (Sum.inl i) ∈ S), (a i : ℤ)
      = ∑ i, uS S i * (a i : ℤ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    unfold uS ind
    split_ifs <;> simp
  have hall : ∑ i, (a i : ℤ) = ∑ i, (uS S i + vS S i) * (a i : ℤ) :=
    Finset.sum_congr rfl (fun i _ => by rw [huv i, one_mul])
  have key : ∑ i, (uS S i - vS S i) * (a i : ℤ)
      = 2 * ∑ i, uS S i * (a i : ℤ) - ∑ i, (uS S i + vS S i) * (a i : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hfin : 2 * (∑ i ∈ Finset.univ.filter (fun i => Sum.inl (Sum.inl i) ∈ S), (a i : ℤ))
      = ∑ i, (a i : ℤ) := by
    rw [hP, hall]; linarith
  exact_mod_cast hfin

/-! ### The forward direction -/

def sel {n : ℕ} (P : Finset (Fin n)) : Rows n → Prop :=
  Sum.elim (Sum.elim (fun i => i ∈ P) (fun i => i ∉ P)) (fun _ => True)

lemma fwd {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ) (P : Finset (Fin n))
    (hP : 2 * (∑ i ∈ P, a i) = ∑ i, a i) :
    ∃ S : Finset (Rows n), S.card = 3 * n ∧
      (∑ x ∈ S, encoded a x 0 * encoded a x 0 = ∑ x ∈ S, encoded a x 1 * encoded a x 1) ∧
      0 < ∑ x ∈ S, encoded a x 1 * encoded a x 1 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Rows n), S = Finset.univ.filter (sel P) := ⟨_, rfl⟩
  have hm : ∀ x, x ∈ S ↔ sel P x := by
    intro x; rw [hS]; simp
  have hu : ∀ i, uS S i = if i ∈ P then 1 else 0 := by
    intro i
    by_cases h : i ∈ P
    · have h' : Sum.inl (Sum.inl i) ∈ S := (hm _).mpr h
      simp [uS, ind, h, h']
    · have h' : Sum.inl (Sum.inl i) ∉ S := fun hc => h ((hm _).mp hc)
      simp [uS, ind, h, h']
  have hv : ∀ i, vS S i = 1 - uS S i := by
    intro i
    rw [hu]
    by_cases h : i ∈ P
    · have h' : Sum.inl (Sum.inr i) ∉ S := fun hc => ((hm _).mp hc) h
      simp [vS, ind, h, h']
    · have h' : Sum.inl (Sum.inr i) ∈ S := (hm _).mpr h
      simp [vS, ind, h, h']
  have hp : ∀ i, pS S i = 1 := by
    intro i
    have h' : Sum.inr (Sum.inl i) ∈ S := (hm _).mpr trivial
    simp [pS, ind, h']
  have hq : ∀ i, qS S i = 1 := by
    intro i
    have h' : Sum.inr (Sum.inr i) ∈ S := (hm _).mpr trivial
    simp [qS, ind, h']
  have hPu : ∑ i, uS S i * (a i : ℤ) = ∑ i ∈ P, (a i : ℤ) := by
    have := Finset.sum_ite_mem Finset.univ P (fun i => (a i : ℤ))
    rw [Finset.univ_inter] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu]
    split_ifs <;> simp
  have hPz : 2 * (∑ i ∈ P, (a i : ℤ)) = ∑ i, (a i : ℤ) := by exact_mod_cast hP
  refine ⟨S, ?_, ?_, ?_⟩
  · have h := card_rows S
    have h3 : ∑ i : Fin n, (uS S i + vS S i + pS S i + qS S i) = ∑ i : Fin n, (3 : ℤ) :=
      Finset.sum_congr rfl (fun i _ => by rw [hv, hp, hq]; ring)
    rw [h3] at h
    simp at h
    have h' : (S.card : ℤ) = ((3 * n : ℕ) : ℤ) := by rw [h]; push_cast; ring
    exact_mod_cast h'
  · have hd := diff a S
    have h0 : ∑ i : Fin n, ((uS S i + vS S i - pS S i) * large a i ^ 2
          + 2 * (uS S i - vS S i) * ((a i : ℤ) * (radix a : ℤ) ^ (2 * n))
          + (uS S i + vS S i - qS S i) * small a i ^ 2)
        = (2 * (radix a : ℤ) ^ (2 * n)) *
          (2 * ∑ i, uS S i * (a i : ℤ) - ∑ i, (a i : ℤ)) := by
      rw [Finset.mul_sum (a := (2 : ℤ)), ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hv, hp, hq]
      ring
    rw [h0, hPu, hPz, sub_self, mul_zero] at hd
    linarith
  · rw [sum_rows]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    simp only [enc_ll1, enc_lr1, enc_rl1, enc_rr1, hp, hq]
    have := large_pos a i
    nlinarith [mul_self_nonneg (small a i)]

/-! ### Part 3 -/

lemma small_le {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    0 ≤ small a i ∧ small a i ≤ (radix a : ℤ) ^ (2 * n) := by
  have hr := radix_ge a
  have ha0 : (0 : ℤ) ≤ a i := Int.natCast_nonneg _
  have haT : (a i : ℤ) ≤ ∑ j, (a j : ℤ) :=
    Finset.single_le_sum (f := fun j => (a j : ℤ)) (fun j _ => Int.natCast_nonneg _)
      (Finset.mem_univ i)
  have har : (a i : ℤ) ≤ radix a := by
    rw [radix_cast]
    have : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    linarith
  have hp0 : (0 : ℤ) < (radix a : ℤ) ^ (n - (i.val + 1)) := pow_pos (by linarith) _
  unfold small
  refine ⟨mul_nonneg ha0 hp0.le, ?_⟩
  calc (a i : ℤ) * (radix a : ℤ) ^ (n - (i.val + 1))
      ≤ (radix a : ℤ) * (radix a : ℤ) ^ (n - (i.val + 1)) :=
        mul_le_mul_of_nonneg_right har hp0.le
    _ = (radix a : ℤ) ^ (n - (i.val + 1) + 1) := by ring
    _ ≤ (radix a : ℤ) ^ (2 * n) := pow_le_pow_right₀ (by linarith) (by omega)

lemma large_le {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    large a i ≤ (radix a : ℤ) ^ (2 * n) := by
  have hr := radix_ge a
  unfold large
  exact pow_le_pow_right₀ (by linarith) (by omega)

lemma bound {n : ℕ} (a : Fin n → ℕ) (x : Rows n) :
    |encoded a x 0| ≤ 2 * (radix a : ℤ) ^ (2 * n) ∧
      |encoded a x 1| ≤ 2 * (radix a : ℤ) ^ (2 * n) := by
  rcases x with (i | i) | (i | i)
  · rw [enc_ll0, enc_ll1, abs_le, abs_le]
    have := large_pos a i; have := large_le a i; have := small_le a i
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [enc_lr0, enc_lr1, abs_le, abs_le]
    have := large_pos a i; have := large_le a i; have := small_le a i
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [enc_rl0, enc_rl1, abs_le, abs_le]
    have := large_pos a i; have := large_le a i; have := small_le a i
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [enc_rr0, enc_rr1, abs_le, abs_le]
    have := large_pos a i; have := large_le a i; have := small_le a i
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

end Mo139960

open Matrix Finset OMA.S_mo_139960 Mo139960 in
theorem OMA.solution : type_of% @OMA.S_mo_139960.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L M A K
    have hT : A.transpose * A.transpose.conjTranspose = (A.conjTranspose * A).transpose := by
      ext i j
      simp [Matrix.mul_apply, mul_comm]
    rw [hT]
    constructor
    · exact window_transpose _ K
    · intro h
      have := window_transpose _ K h
      rwa [Matrix.transpose_transpose] at this
  · intro n hn a
    constructor
    · rintro ⟨P, hP⟩
      obtain ⟨S, hc, heq, hpos⟩ := fwd hn a P hP
      refine ⟨S, hc, (window_one_iff _).mpr
        ⟨((∑ x ∈ S, encoded a x 1 * encoded a x 1 : ℤ) : ℝ), by exact_mod_cast hpos, ?_⟩⟩
      have h01 : ∑ x ∈ S, encoded a x 0 * encoded a x 1 = 0 :=
        Finset.sum_eq_zero (fun x _ => offdiag a x)
      have h10 : ∑ x ∈ S, encoded a x 1 * encoded a x 0 = 0 :=
        Finset.sum_eq_zero (fun x _ => by rw [mul_comm]; exact offdiag a x)
      ext j k
      rw [gram_apply]
      fin_cases j <;> fin_cases k
      · simp [heq]
      · simp [h01]
      · simp [h10]
      · simp
    · rintro ⟨S, hc, hw⟩
      obtain ⟨t, ht, hG⟩ := (window_one_iff _).mp hw
      have h0 := congrFun (congrFun hG 0) 0
      have h1 := congrFun (congrFun hG 1) 1
      rw [gram_apply] at h0 h1
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0 h1
      have h : ((∑ x ∈ S, encoded a x 0 * encoded a x 0 : ℤ) : ℂ)
          = ((∑ x ∈ S, encoded a x 1 * encoded a x 1 : ℤ) : ℂ) := h0.trans h1.symm
      exact rev a S hc (by exact_mod_cast h)
  · intro n a i j
    have h := bound a i
    fin_cases j
    · exact h.1
    · exact h.2
