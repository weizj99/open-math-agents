import OMAStatements.S_mo_59886

-- Problem: Talagrand's concentration inequality with limited independence
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_59886.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof of mo-59886 with k = 2 (pairwise independence), n = 15.

Take `a` uniform in `F_2^4` (16 points) and `X_i = <i+1, a>` for `i = 0..14`
(the simplex code).  The `X_i` are pairwise independent uniform bits.  For
`F(x) = (sum x_i) / sqrt 15` (linear, 1-Lipschitz for the Euclidean norm) the value is
`0` when `a = 0` and `8 / sqrt 15` otherwise, so `M = 8 / sqrt 15` is a median and
`Pr[|F - M| > 2] = 1/16 > 2 e^{-4}`.
-/

namespace Mo59886

open Finset OMA.S_mo_59886

/-- The simplex codeword of `a`: bit `i` is the inner product of `i+1` and `a` over `F_2`. -/
def c (a : Fin 16) (i : Fin 15) : Bool :=
  (((i.val + 1) &&& a.val).testBit 0 != ((i.val + 1) &&& a.val).testBit 1) !=
  (((i.val + 1) &&& a.val).testBit 2 != ((i.val + 1) &&& a.val).testBit 3)

/-- The distribution: uniform on the 16 codewords. -/
noncomputable def w (x : Fin 15 → Bool) : ℝ :=
  ∑ a : Fin 16, if x = c a then (1 / 16 : ℝ) else 0

/-- The test function. -/
noncomputable def F (v : EuclideanSpace ℝ (Fin 15)) : ℝ := (∑ i, v i) / √15

set_option maxRecDepth 100000 in
lemma dA : ∀ (i : Fin 15) (p : Bool),
    (univ.filter (fun a : Fin 16 => c a i = p)).card = 8 := by decide +kernel

set_option maxRecDepth 100000 in
lemma dB : ∀ (i j : Fin 15), i ≠ j → ∀ (p q : Bool),
    (univ.filter (fun a : Fin 16 => c a i = p ∧ c a j = q)).card = 4 := by decide +kernel

set_option maxRecDepth 100000 in
lemma dC : ∀ (a : Fin 16),
    (univ.filter (fun i : Fin 15 => c a i = true)).card = if a = 0 then 0 else 8 := by
  decide +kernel

lemma d15 : (univ.filter (fun a : Fin 16 => a ≠ 0)).card = 15 := by decide +kernel

lemma w_nonneg (x : Fin 15 → Bool) : 0 ≤ w x := by
  unfold w
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs <;> norm_num

/-- Sums against `w` are averages over the 16 codewords. -/
lemma push (P : (Fin 15 → Bool) → Prop) {inst : DecidablePred P} :
    ∑ x, @ite ℝ (P x) (inst x) (w x) 0 =
      ∑ a : Fin 16, @ite ℝ (P (c a)) (inst (c a)) (1 / 16) 0 := by
  have h1 : ∀ x, @ite ℝ (P x) (inst x) (w x) 0 =
      ∑ a : Fin 16, if x = c a then @ite ℝ (P (c a)) (inst (c a)) (1 / 16) 0 else 0 := by
    intro x
    by_cases hx : P x
    · rw [if_pos hx]
      unfold w
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hxa : x = c a
      · subst hxa
        rw [if_pos rfl, if_pos rfl, if_pos hx]
      · rw [if_neg hxa, if_neg hxa]
    · rw [if_neg hx]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hxa : x = c a
      · subst hxa
        rw [if_pos rfl, if_neg hx]
      · rw [if_neg hxa]
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq']
  simp

lemma w_sum : ∑ x, w x = 1 := by
  have h := push (fun _ => True) (inst := fun _ => instDecidableTrue)
  simp only [if_true] at h
  rw [h]
  simp

lemma sum16cl (Q : Fin 16 → Prop) {i1 : DecidablePred Q} (i2 : DecidablePred Q) (m : ℕ)
    (h : (@Finset.filter _ Q i2 univ).card = m) :
    ∑ a : Fin 16, @ite ℝ (Q a) (i1 a) (1 / 16) 0 = m / 16 := by
  have : i1 = i2 := Subsingleton.elim _ _
  subst this
  rw [← Finset.sum_filter, Finset.sum_const, h, nsmul_eq_mul]
  ring

lemma sum_ge (Q : Fin 16 → Prop) {i1 : DecidablePred Q} (h : ∀ a, a ≠ 0 → Q a) :
    (1 / 2 : ℝ) ≤ ∑ a : Fin 16, @ite ℝ (Q a) (i1 a) (1 / 16) 0 := by
  have h1 : ∑ a : Fin 16, (if a ≠ 0 then (1 / 16 : ℝ) else 0) ≤
      ∑ a : Fin 16, @ite ℝ (Q a) (i1 a) (1 / 16) 0 := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases ha : a ≠ 0
    · rw [if_pos ha, if_pos (h a ha)]
    · rw [if_neg ha]
      split_ifs <;> norm_num
  have h2 : ∑ a : Fin 16, (if a ≠ 0 then (1 / 16 : ℝ) else 0) = 15 / 16 := by
    rw [← Finset.sum_filter, Finset.sum_const, d15, nsmul_eq_mul]
    norm_num
  linarith

lemma sum_zero (Q : Fin 16 → Prop) {i1 : DecidablePred Q} (h : Q 0) :
    (1 / 16 : ℝ) ≤ ∑ a : Fin 16, @ite ℝ (Q a) (i1 a) (1 / 16) 0 := by
  have h1 := Finset.single_le_sum (f := fun a : Fin 16 => @ite ℝ (Q a) (i1 a) (1 / 16) 0)
    (s := univ) (fun a _ => by split_ifs <;> norm_num) (Finset.mem_univ 0)
  simpa [if_pos h] using h1

lemma F_pt (a : Fin 16) : F (pt (c a)) = if a = 0 then 0 else 8 / √15 := by
  have h1 : F (pt (c a)) = ((univ.filter (fun i : Fin 15 => c a i = true)).card : ℝ) / √15 := by
    unfold F pt
    congr 1
    simp [Finset.sum_boole]
  rw [h1, dC]
  split_ifs <;> simp

lemma sqrt15_pos : (0 : ℝ) < √15 := Real.sqrt_pos.mpr (by norm_num)

lemma sqrt15_lt : √(15 : ℝ) < 4 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

lemma F_convex : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
  simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

lemma F_lip : LipschitzWith 1 F := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq]
  have hd : F x - F y = (∑ i, (x i - y i)) / √15 := by
    simp only [F, Finset.sum_sub_distrib]
    ring
  rw [hd, abs_div, abs_of_pos sqrt15_pos, div_le_iff₀ sqrt15_pos,
    ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  apply Real.abs_le_sqrt
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 15))) (f := fun i => x i - y i)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  linarith

lemma exp_bound : 2 * Real.exp (-((2 : ℝ) ^ 2)) < 1 / 16 := by
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) (by norm_num)
    linarith
  have hx : (32 : ℝ) < Real.exp 4 := by
    rw [h4]
    have : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have h3 : Real.exp 1 ^ 4 = Real.exp 1 ^ 4 := rfl
    have e1 := Real.exp_one_gt_d9
    have : (2.7 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at this
    linarith
  have hi : (Real.exp 4)⁻¹ < (32 : ℝ)⁻¹ := (inv_lt_inv₀ (Real.exp_pos 4) (by norm_num)).mpr hx
  have he : -((2 : ℝ) ^ 2) = -4 := by norm_num
  rw [he, Real.exp_neg]
  norm_num at hi ⊢
  linarith

lemma indep (S : Finset (Fin 15)) (b : Fin 15 → Bool) (hS : S.card ≤ 2)
    {i1 : DecidablePred fun x : Fin 15 → Bool => ∀ i ∈ S, x i = b i} :
    ∑ x, @ite ℝ (∀ i ∈ S, x i = b i) (i1 x) (w x) 0 =
      ∏ i ∈ S, ∑ x, (if x i = b i then w x else 0) := by
  have hA : ∀ i : Fin 15, ∑ x : Fin 15 → Bool, (if x i = b i then w x else 0) = 1 / 2 := by
    intro i
    rw [push (fun x => x i = b i), sum16cl _ _ 8 (dA i (b i))]
    norm_num
  rw [Finset.prod_congr rfl (fun i _ => hA i), push]
  have h3 : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases h3 with h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    rw [Finset.prod_empty]
    rw [sum16cl (fun a => ∀ i ∈ (∅ : Finset (Fin 15)), c a i = b i)
      (fun _ => Classical.propDecidable _) 16]
    · norm_num
    · rw [Finset.card_eq_of_equiv_fin]
      exact (Equiv.subtypeUnivEquiv (by simp)).trans (Equiv.refl _)
  · rw [Finset.card_eq_one] at h
    obtain ⟨i, rfl⟩ := h
    rw [Finset.prod_singleton]
    rw [sum16cl (fun a => ∀ j ∈ ({i} : Finset (Fin 15)), c a j = b j)
      (fun _ => Classical.propDecidable _) 8]
    · norm_num
    · rw [← dA i (b i)]
      congr 1
      ext a
      simp
  · rw [Finset.card_eq_two] at h
    obtain ⟨i, j, hij, rfl⟩ := h
    rw [Finset.prod_pair hij]
    rw [sum16cl (fun a => ∀ l ∈ ({i, j} : Finset (Fin 15)), c a l = b l)
      (fun _ => Classical.propDecidable _) 4]
    · norm_num
    · rw [← dB i j hij (b i) (b j)]
      congr 1
      ext a
      simp

end Mo59886

open Mo59886 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  intro h
  have key := h 15 2 le_rfl w w_nonneg w_sum (fun S b hS => indep S b hS) F F_convex F_lip
    (8 / √15) ?_ ?_ 2 (by norm_num)
  · rw [push] at key
    have h0 : (2 : ℝ) < |F (OMA.S_mo_59886.pt (c 0)) - 8 / √15| := by
      rw [F_pt, if_pos rfl, zero_sub, abs_neg, abs_of_pos (div_pos (by norm_num) sqrt15_pos),
        lt_div_iff₀ sqrt15_pos]
      linarith [sqrt15_lt]
    have h1 := le_trans
      (sum_zero (fun a => (2 : ℝ) < |F (OMA.S_mo_59886.pt (c a)) - 8 / √15|) h0) key
    have h2 := exp_bound
    linarith
  · rw [push]
    refine le_trans (sum_ge _ fun a _ => ?_) le_rfl
    rw [F_pt]
    split_ifs
    · exact (div_pos (by norm_num) sqrt15_pos).le
    · exact le_rfl
  · rw [push]
    refine le_trans (sum_ge _ fun a ha => ?_) le_rfl
    rw [F_pt, if_neg ha]
