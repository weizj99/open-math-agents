import OMAStatements.S_mo_420885

-- Problem: Expected value of number of collisions for a matrix valued random function
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_420885.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset OMA.S_mo_420885 OMA.S_mo_420885.SubsetProductTransfer
  OMA.S_mo_420885.MatrixCollisionCounts

namespace Mo420885

theorem sum_snoc {X : Type*} [Fintype X] {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : (Fin (k+1) → X) → M) :
    ∑ a, f a = ∑ a : Fin k → X, ∑ s : X, f (Fin.snoc a s) := by
  rw [← (Fin.snocEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

section transfer
variable {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]

theorem wp_snoc {k : ℕ} (a : Fin k → A) (s : A) (w : Fin (k+1) → Bool) :
    wordProduct (Fin.snoc a s : Fin (k+1) → A) w =
      if w (Fin.last k) then wordProduct a (Fin.init w) * s else wordProduct a (Fin.init w) := by
  simp [wordProduct]

theorem mult_snoc {k : ℕ} (a : Fin k → A) (s z : A) :
    SubsetProductTransfer.multiplicity (Fin.snoc a s : Fin (k+1) → A) z =
      SubsetProductTransfer.multiplicity a z + ∑ b ∈ univ.filter (fun b : A => b * s = z), SubsetProductTransfer.multiplicity a b := by
  unfold SubsetProductTransfer.multiplicity
  rw [sum_snoc, Finset.sum_comm (s := univ.filter (fun b : A => b * s = z))]
  simp only [wp_snoc, Fintype.sum_bool, Fin.init_snoc, Fin.snoc_last, ↓reduceIte,
    Bool.false_eq_true]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem mult_init {k : ℕ} (a : Fin (k+1) → A) (z : A) :
    SubsetProductTransfer.multiplicity a z = SubsetProductTransfer.multiplicity (Fin.init a) z +
      ∑ b ∈ univ.filter (fun b : A => b * a (Fin.last k) = z), SubsetProductTransfer.multiplicity (Fin.init a) b := by
  conv_lhs => rw [← Fin.snoc_init_self a]
  exact mult_snoc _ _ _

theorem cap_sum (x : ℕ) (s : Finset A) (f : A → ℕ) :
    cap (x + ∑ b ∈ s, f b) = cap ((cap x).val + ∑ b ∈ s, (cap (f b)).val) := by
  have h : min 2 (∑ b ∈ s, f b) = min 2 (∑ b ∈ s, min 2 (f b)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb]; omega
  apply Fin.ext
  simp only [cap]
  omega

def prof {k : ℕ} (a : Fin k → A) : Profile A := fun z => cap (SubsetProductTransfer.multiplicity a z)

theorem prof_snoc {k : ℕ} (a : Fin k → A) (s : A) :
    prof (Fin.snoc a s : Fin (k+1) → A) = advance (prof a) s := by
  funext z
  simp only [prof, advance, mult_snoc]
  exact cap_sum _ _ _

theorem prof_zero (a : Fin 0 → A) : prof a = empty A := by
  funext z
  simp only [prof, empty, SubsetProductTransfer.multiplicity, wordProduct, Finset.univ_unique, Finset.sum_singleton]
  by_cases h : z = 1
  · subst h; simp [cap]
  · have h' : ¬ (1 : A) = z := fun e => h e.symm
    simp [cap, h, h']

theorem weight_eq (k : ℕ) : ∀ c : Profile A,
    weight k c = ∑ a : Fin k → A, if prof a = c then 1 else 0 := by
  induction k with
  | zero =>
    intro c
    simp [weight, prof_zero]
  | succ k ih =>
    intro c
    rw [weight, sum_snoc]
    simp only [prof_snoc, ih, transition, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp

theorem hits_eq {k : ℕ} (a : Fin k → A) : hits a = stateHits (prof a) := by
  unfold hits stateHits
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  simp only [prof, cap, Fin.ext_iff]
  omega

theorem transfer (k : ℕ) (f : ℕ → ℚ) :
    ∑ a : Fin k → A, f (hits a) = ∑ c : Profile A, (weight k c : ℚ) * f (stateHits c) := by
  simp only [weight_eq, hits_eq, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

theorem part1 (k j : ℕ) :
    ((univ.filter (fun a : Fin k → A => hits a = j)).card : ℚ) =
      ∑ c ∈ univ.filter (fun c : Profile A => stateHits c = j), (weight k c : ℚ) := by
  have h := transfer (A := A) k (fun m => if m = j then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_filter, ← h, Finset.card_filter]
  push_cast
  rfl

theorem part2 (k : ℕ) :
    (∑ a : Fin k → A, (hits a : ℚ)) / (Fintype.card A : ℚ)^k = transferMean A k := by
  unfold transferMean
  rw [transfer (A := A) k (fun m => (m : ℚ))]

theorem one_le_mult_one : ∀ (k : ℕ) (a : Fin k → A), 1 ≤ SubsetProductTransfer.multiplicity a 1 := by
  intro k
  induction k with
  | zero => intro a; simp [SubsetProductTransfer.multiplicity, wordProduct]
  | succ k ih =>
    intro a
    rw [mult_init]
    have := ih (Fin.init a)
    omega

theorem term_le {k : ℕ} (a : Fin (k+1) → A) (z b : A) (hb : b * a (Fin.last k) = z) :
    SubsetProductTransfer.multiplicity (Fin.init a) z + SubsetProductTransfer.multiplicity (Fin.init a) b ≤ SubsetProductTransfer.multiplicity a z := by
  rw [mult_init a z]
  have : SubsetProductTransfer.multiplicity (Fin.init a) b ≤
      ∑ b ∈ univ.filter (fun b : A => b * a (Fin.last k) = z), SubsetProductTransfer.multiplicity (Fin.init a) b :=
    Finset.single_le_sum (f := fun b => SubsetProductTransfer.multiplicity (Fin.init a) b)
      (fun _ _ => Nat.zero_le _) (by simp [hb])
  omega

theorem one_le_mult : ∀ (k : ℕ) (a : Fin k → A) (z : A), (∃ i, a i = z) → 1 ≤ SubsetProductTransfer.multiplicity a z := by
  intro k
  induction k with
  | zero => rintro a z ⟨i, _⟩; exact i.elim0
  | succ k ih =>
    intro a z h
    rw [Fin.exists_fin_succ'] at h
    rcases h with ⟨i, hi⟩ | h
    · have := ih (Fin.init a) z ⟨i, hi⟩
      rw [mult_init]
      omega
    · have h1 := term_le a z 1 (by rw [one_mul]; exact h)
      have := one_le_mult_one k (Fin.init a)
      omega

theorem two_le_mult : ∀ (k : ℕ) (a : Fin k → A), (∃ j, a j = 1) → ∀ z : A, (∃ i, a i = z) →
    2 ≤ SubsetProductTransfer.multiplicity a z := by
  intro k
  induction k with
  | zero => rintro a ⟨i, _⟩; exact i.elim0
  | succ k ih =>
    intro a h1 z hz
    rw [Fin.exists_fin_succ'] at h1 hz
    rcases h1 with ⟨j, hj⟩ | h1
    · rcases hz with ⟨i, hi⟩ | hz
      · have := ih (Fin.init a) ⟨j, hj⟩ z ⟨i, hi⟩
        rw [mult_init]
        omega
      · have h2 := term_le a z 1 (by rw [one_mul]; exact hz)
        have := ih (Fin.init a) ⟨j, hj⟩ 1 ⟨j, hj⟩
        omega
    · have h2 := term_le a z z (by rw [h1, mul_one])
      rcases hz with ⟨i, hi⟩ | hz
      · have := one_le_mult k (Fin.init a) z ⟨i, hi⟩
        omega
      · have := one_le_mult_one k (Fin.init a)
        rw [← hz, h1] at h2 ⊢
        omega

theorem hits_of_surj {k : ℕ} (a : Fin k → A) (h : ∀ z : A, ∃ i, a i = z) :
    hits a = Fintype.card A := by
  unfold hits
  rw [Finset.filter_true_of_mem, Finset.card_univ]
  intro z _
  exact two_le_mult k a (h 1) z (h z)

theorem part4_card (k : ℕ) :
    (univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card ≤
      Fintype.card A * (Fintype.card A - 1)^k := by
  calc _ ≤ (univ.biUnion (fun z : A => Fintype.piFinset (fun _ : Fin k => univ.erase z))).card := by
        apply Finset.card_le_card
        intro a ha
        rw [Finset.mem_filter] at ha
        by_contra hne
        refine absurd ha.2 (not_lt.mpr (le_of_eq (hits_of_surj a ?_).symm))
        intro z
        by_contra hz
        apply hne
        rw [Finset.mem_biUnion]
        refine ⟨z, mem_univ _, ?_⟩
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_erase]
        exact ⟨fun h => hz ⟨i, h⟩, mem_univ _⟩
    _ ≤ ∑ z : A, (Fintype.piFinset (fun _ : Fin k => univ.erase z)).card := Finset.card_biUnion_le
    _ = _ := by simp [Fintype.card_piFinset, Finset.card_univ]

theorem part4 (k : ℕ) :
    ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) /
      (Fintype.card A : ℚ)^k ≤ (Fintype.card A : ℚ) * (1 - 1/(Fintype.card A : ℚ))^k := by
  have hN : 1 ≤ Fintype.card A := Fintype.card_pos
  have hN' : (0 : ℚ) < Fintype.card A := by exact_mod_cast hN
  have h := part4_card (A := A) k
  have h' : ((univ.filter (fun a : Fin k → A => hits a < Fintype.card A)).card : ℚ) ≤
      (Fintype.card A : ℚ) * ((Fintype.card A : ℚ) - 1)^k := by
    have := (Nat.cast_le (α := ℚ)).mpr h
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hN, Nat.cast_one] at this
    exact this
  rw [div_le_iff₀ (pow_pos hN' k)]
  calc _ ≤ _ := h'
    _ = _ := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      field_simp

end transfer

section grp
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem pm_card : ∀ (k : ℕ) (u v : Fin k → Bool), u ≠ v →
    SubsetGroup.pairMatches (G := G) u v * Fintype.card G = Fintype.card G ^ k := by
  intro k
  induction k with
  | zero => intro u v h; exact absurd (Subsingleton.elim u v) h
  | succ k ih =>
    intro u v h
    unfold SubsetGroup.pairMatches
    rw [sum_snoc]
    simp only [wp_snoc]
    by_cases hl : u (Fin.last k) = v (Fin.last k)
    · have hne : Fin.init u ≠ Fin.init v := by
        intro e
        apply h
        rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, e, hl]
      have key : ∀ a : Fin k → G, (∑ s : G,
          if (if u (Fin.last k) then wordProduct a (Fin.init u) * s else wordProduct a (Fin.init u)) =
            (if v (Fin.last k) then wordProduct a (Fin.init v) * s else wordProduct a (Fin.init v))
          then 1 else 0) =
          Fintype.card G * (if wordProduct a (Fin.init u) = wordProduct a (Fin.init v) then 1 else 0) := by
        intro a
        rw [← hl]
        cases u (Fin.last k) <;> simp [Finset.card_univ]
      simp only [key]
      rw [← Finset.mul_sum, mul_assoc]
      have := ih (Fin.init u) (Fin.init v) hne
      unfold SubsetGroup.pairMatches at this
      rw [this, pow_succ, mul_comm]
    · have key : ∀ a : Fin k → G, (∑ s : G,
          if (if u (Fin.last k) then wordProduct a (Fin.init u) * s else wordProduct a (Fin.init u)) =
            (if v (Fin.last k) then wordProduct a (Fin.init v) * s else wordProduct a (Fin.init v))
          then 1 else 0) = 1 := by
        intro a
        cases hu : u (Fin.last k) <;> cases hv : v (Fin.last k)
        · rw [hu, hv] at hl; exact absurd rfl hl
        · simp only [Bool.false_eq_true, if_false, if_true]
          have : ∀ s : G, (wordProduct a (Fin.init u) = wordProduct a (Fin.init v) * s) ↔
              s = (wordProduct a (Fin.init v))⁻¹ * wordProduct a (Fin.init u) := by
            intro s; rw [eq_inv_mul_iff_mul_eq, eq_comm]
          simp [this]
        · simp only [Bool.false_eq_true, if_false, if_true]
          have : ∀ s : G, (wordProduct a (Fin.init u) * s = wordProduct a (Fin.init v)) ↔
              s = (wordProduct a (Fin.init u))⁻¹ * wordProduct a (Fin.init v) := by
            intro s; rw [eq_inv_mul_iff_mul_eq]
          simp [this]
        · rw [hu, hv] at hl; exact absurd rfl hl
      simp only [key]
      simp [pow_succ]

end grp

end Mo420885

namespace Mo420885

section rank
variable {F : Type*} [Field F] [Fintype F]

theorem finrank_sup_notMem {n : ℕ} (W : Submodule F (Fin n → F)) (x : Fin n → F) (hx : x ∉ W) :
    Module.finrank F ↥(W ⊔ Submodule.span F {x}) = Module.finrank F W + 1 := by
  have h1 : W < W ⊔ Submodule.span F {x} := by
    refine lt_of_le_of_ne le_sup_left fun e => hx ?_
    rw [e]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have h2 := Submodule.finrank_lt_finrank_of_lt h1
  have h3 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span F {x})
  have hx0 : x ≠ 0 := fun e => hx (e ▸ W.zero_mem)
  have h4 := finrank_span_singleton (K := F) hx0
  omega

theorem rank_count (n : ℕ) (w : ℕ → ℕ) : ∀ (t : ℕ) (W : Submodule F (Fin n → F)),
    ∑ v : Fin t → (Fin n → F), w (Module.finrank F ↥(W ⊔ Submodule.span F (Set.range v))) =
      rankRec (Fintype.card F) n w t (Module.finrank F W) := by
  classical
  intro t
  induction t with
  | zero =>
    intro W
    rw [Finset.univ_unique, Finset.sum_singleton, Set.range_eq_empty, Submodule.span_empty,
      sup_bot_eq, rankRec]
  | succ t ih =>
    intro W
    rw [sum_snoc, Finset.sum_comm]
    have key : ∀ x : Fin n → F, ∑ v : Fin t → (Fin n → F),
        w (Module.finrank F ↥(W ⊔ Submodule.span F
          (Set.range (Fin.snoc v x : Fin (t+1) → (Fin n → F))))) =
        rankRec (Fintype.card F) n w t (Module.finrank F ↥(W ⊔ Submodule.span F {x})) := by
      intro x
      rw [← ih]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fin.range_snoc, Submodule.span_insert, ← sup_assoc]
    simp only [key]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ W)]
    have hin : ∀ x ∈ univ.filter (fun x : Fin n → F => x ∈ W),
        rankRec (Fintype.card F) n w t (Module.finrank F ↥(W ⊔ Submodule.span F {x})) =
        rankRec (Fintype.card F) n w t (Module.finrank F W) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem x W).mpr hx.2)]
    have hout : ∀ x ∈ univ.filter (fun x : Fin n → F => ¬ x ∈ W),
        rankRec (Fintype.card F) n w t (Module.finrank F ↥(W ⊔ Submodule.span F {x})) =
        rankRec (Fintype.card F) n w t (Module.finrank F W + 1) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [finrank_sup_notMem W x hx.2]
    rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul]
    have c1 : (univ.filter (fun x : Fin n → F => x ∈ W)).card =
        Fintype.card F ^ Module.finrank F W := by
      rw [← Module.card_eq_pow_finrank (K := F) (V := W)]
      exact (Fintype.card_of_subtype _ (by simp)).symm
    have c2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → F)))
      (fun x : Fin n → F => x ∈ W)
    have c3 : (univ : Finset (Fin n → F)).card = Fintype.card F ^ n := by simp
    rw [c3, c1] at c2
    have c4 : (univ.filter (fun x : Fin n → F => ¬ x ∈ W)).card =
        Fintype.card F ^ n - Fintype.card F ^ Module.finrank F W := by omega
    rw [c1, c4, rankRec]

theorem ker_count {n : ℕ} (X : Matrix (Fin n) (Fin n) F)
    [DecidablePred fun Y : Matrix (Fin n) (Fin n) F => X * Y = 0] :
    (univ.filter (fun Y : Matrix (Fin n) (Fin n) F => X * Y = 0)).card =
      Fintype.card F ^ (n * (n - X.rank)) := by
  classical
  let e : Matrix (Fin n) (Fin n) F ≃ (Fin n → Fin n → F) :=
    { toFun := fun Y j i => Y i j, invFun := fun v => Matrix.of fun i j => v j i,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h1 : (univ.filter (fun Y : Matrix (Fin n) (Fin n) F => X * Y = 0)).card =
      (Fintype.piFinset (fun _ : Fin n =>
        univ.filter (fun y : Fin n → F => X.mulVec y = 0))).card := by
    refine Finset.card_equiv e fun Y => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      funext i
      have := congrFun (congrFun h i) j
      rw [Matrix.mul_apply] at this
      exact this
    · intro h
      ext i j
      have := congrFun (h j) i
      rw [Matrix.mul_apply]
      exact this
  have h2 : (univ.filter (fun y : Fin n → F => X.mulVec y = 0)).card =
      Fintype.card F ^ (n - X.rank) := by
    have hk : Module.finrank F (LinearMap.ker X.mulVecLin) = n - X.rank := by
      have := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
      rw [Module.finrank_fin_fun] at this
      have hr : X.rank = Module.finrank F (LinearMap.range X.mulVecLin) := rfl
      omega
    rw [← hk, ← Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker X.mulVecLin)]
    exact (Fintype.card_of_subtype _ (by simp [LinearMap.mem_ker])).symm
  rw [h1, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h2,
    ← pow_mul, mul_comm]

theorem T_eq (n : ℕ) :
    T F n = ∑ X : Matrix (Fin n) (Fin n) F, Fintype.card F ^ (n * (n - X.rank)) := by
  classical
  unfold T
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun X _ => ?_
  have := ker_count X
  rw [Finset.card_filter] at this
  exact this

theorem T_rank (n : ℕ) :
    T F n = rankRec (Fintype.card F) n (fun r => Fintype.card F ^ (n*(n-r))) n 0 := by
  rw [T_eq]
  have := rank_count (F := F) n (fun r => Fintype.card F ^ (n*(n-r))) n ⊥
  rw [finrank_bot] at this
  rw [← this, ← (Matrix.of (m := Fin n) (n := Fin n) (α := F)).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.rank_eq_finrank_span_row, bot_sup_eq]
  rfl

end rank

end Mo420885

namespace Mo420885

section four
variable {α : Type*} [DecidableEq α]

def E (p1 p2 p3 p4 : α) : ℚ :=
  (if p1 = p2 then 1 else 0) + (if p1 = p3 then 1 else 0) + (if p1 = p4 then 1 else 0) +
  (if p2 = p3 then 1 else 0) + (if p2 = p4 then 1 else 0) + (if p3 = p4 then 1 else 0) -
  2 * ((if p1 = p2 ∧ p1 = p3 then 1 else 0) + (if p1 = p2 ∧ p1 = p4 then 1 else 0) +
    (if p1 = p3 ∧ p1 = p4 then 1 else 0) + (if p2 = p3 ∧ p2 = p4 then 1 else 0)) +
  3 * (if p1 = p2 ∧ p1 = p3 ∧ p1 = p4 then 1 else 0)

def E2 (p1 p2 p3 p4 : α) : ℚ :=
  (if p1 = p2 ∧ p3 = p4 then 1 else 0) + (if p1 = p3 ∧ p2 = p4 then 1 else 0) +
  (if p1 = p4 ∧ p2 = p3 then 1 else 0) - 3 * (if p1 = p2 ∧ p1 = p3 ∧ p1 = p4 then 1 else 0)

theorem E_sq (p1 p2 p3 p4 : α) : E p1 p2 p3 p4 ^ 2 = E p1 p2 p3 p4 + 2 * E2 p1 p2 p3 p4 := by
  unfold E E2
  by_cases h12 : p1 = p2 <;> by_cases h13 : p1 = p3 <;> by_cases h14 : p1 = p4 <;>
    by_cases h23 : p2 = p3 <;> by_cases h24 : p2 = p4 <;> by_cases h34 : p3 = p4 <;>
    simp_all <;> norm_num

theorem card_two [Fintype α] (p1 p2 p3 p4 : α) :
    ((univ.filter (fun z : α => 2 ≤ (if p1 = z then 1 else 0) + (if p2 = z then 1 else 0) +
      (if p3 = z then 1 else 0) + (if p4 = z then 1 else 0))).card : ℚ) = E p1 p2 p3 p4 := by
  have pt : ∀ z : α, (if 2 ≤ (if p1 = z then 1 else 0) + (if p2 = z then 1 else 0) +
      (if p3 = z then 1 else 0) + (if p4 = z then 1 else 0) then (1 : ℚ) else 0) =
      (if p2 = z then (if p1 = z then 1 else 0) else 0) +
      (if p3 = z then (if p1 = z then 1 else 0) else 0) +
      (if p4 = z then (if p1 = z then 1 else 0) else 0) +
      (if p3 = z then (if p2 = z then 1 else 0) else 0) +
      (if p4 = z then (if p2 = z then 1 else 0) else 0) +
      (if p4 = z then (if p3 = z then 1 else 0) else 0) -
      2 * ((if p3 = z then (if p1 = z ∧ p2 = z then 1 else 0) else 0) +
        (if p4 = z then (if p1 = z ∧ p2 = z then 1 else 0) else 0) +
        (if p4 = z then (if p1 = z ∧ p3 = z then 1 else 0) else 0) +
        (if p4 = z then (if p2 = z ∧ p3 = z then 1 else 0) else 0)) +
      3 * (if p4 = z then (if p1 = z ∧ p2 = z ∧ p3 = z then 1 else 0) else 0) := by
    intro z
    by_cases h1 : p1 = z <;> by_cases h2 : p2 = z <;> by_cases h3 : p3 = z <;>
      by_cases h4 : p4 = z <;> simp [h1, h2, h3, h4] <;> norm_num
  rw [Finset.card_filter]
  push_cast
  simp only [pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold E
  by_cases h12 : p1 = p2 <;> by_cases h13 : p1 = p3 <;> by_cases h14 : p1 = p4 <;>
    by_cases h23 : p2 = p3 <;> by_cases h24 : p2 = p4 <;> by_cases h34 : p3 = p4 <;>
    simp_all

end four

section k2
variable {A : Type*} [Monoid A] [Fintype A] [DecidableEq A]

theorem mult2 (a : Fin 2 → A) (z : A) :
    SubsetProductTransfer.multiplicity a z = (if 1 = z then 1 else 0) +
      (if a 0 = z then 1 else 0) + (if a 1 = z then 1 else 0) +
      (if a 0 * a 1 = z then 1 else 0) := by
  unfold SubsetProductTransfer.multiplicity
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  have e1 : wordProduct a ((finTwoArrowEquiv Bool).symm (true, true)) = 1 * a 0 * a 1 := rfl
  have e2 : wordProduct a ((finTwoArrowEquiv Bool).symm (true, false)) = 1 * a 0 := rfl
  have e3 : wordProduct a ((finTwoArrowEquiv Bool).symm (false, true)) = 1 * a 1 := rfl
  have e4 : wordProduct a ((finTwoArrowEquiv Bool).symm (false, false)) = 1 := rfl
  simp only [Fintype.sum_bool, e1, e2, e3, e4, one_mul]
  ring

theorem hits2 (a : Fin 2 → A) : (hits a : ℚ) = E 1 (a 0) (a 1) (a 0 * a 1) := by
  unfold hits
  simp only [mult2]
  exact card_two _ _ _ _

theorem sum_fin2 (g : A → A → ℚ) :
    ∑ a : Fin 2 → A, g (a 0) (a 1) = ∑ x : A, ∑ y : A, g x y := by
  rw [← (finTwoArrowEquiv A).symm.sum_comp, Fintype.sum_prod_type]
  rfl

end k2

end Mo420885

namespace Mo420885

section ring2
variable {R : Type*} [Ring R] [Fintype R] [DecidableEq R]

theorem cnt_congr (P Q : R → R → Prop) [∀ x y, Decidable (P x y)] [∀ x y, Decidable (Q x y)]
    (h : ∀ x y, P x y ↔ Q x y) :
    (∑ x : R, ∑ y : R, if P x y then (1 : ℚ) else 0) = ∑ x : R, ∑ y : R, if Q x y then 1 else 0 :=
  Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr (h x y) rfl rfl

theorem cnt_pt (c d : R) : (∑ x : R, ∑ y : R, if x = c ∧ y = d then (1 : ℚ) else 0) = 1 := by
  simp [ite_and]

theorem cnt_l (c : R) : (∑ x : R, ∑ y : R, if x = c then (1 : ℚ) else 0) = Fintype.card R := by
  simp [Finset.card_univ]

theorem cnt_r (d : R) : (∑ x : R, ∑ y : R, if y = d then (1 : ℚ) else 0) = Fintype.card R := by
  simp [Finset.card_univ]

theorem cnt_diag (Q : R → Prop) [DecidablePred Q] :
    (∑ x : R, ∑ y : R, if y = x ∧ Q x then (1 : ℚ) else 0) = Nat.card {x : R // Q x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_and]

theorem cnt_nat (P : R → R → Prop) [∀ x y, Decidable (P x y)] :
    (∑ x : R, ∑ y : R, if P x y then (1 : ℚ) else 0) = Nat.card {p : R × R // P p.1 p.2} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  rfl

theorem cnt_units (hc : ∀ x y : R, x * y = 1 → y * x = 1) :
    (∑ x : R, ∑ y : R, if 1 = x * y then (1 : ℚ) else 0) = Nat.card Rˣ := by
  rw [cnt_congr (fun x y : R => 1 = x * y) (fun x y => x * y = 1) (fun x y => eq_comm), cnt_nat]
  congr 1
  refine Nat.card_congr ?_
  exact
    { toFun := fun p => ⟨p.1.1, p.1.2, p.2, hc _ _ p.2⟩
      invFun := fun u => ⟨(u.1, u.2), u.3⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem cnt_T1 : (∑ x : R, ∑ y : R, if x = x * y then (1 : ℚ) else 0) =
    Nat.card (ZeroPairs R) := by
  unfold ZeroPairs
  rw [← cnt_nat (fun x y : R => x * y = 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft (1 : R)) (fun y => if x * y = 0 then (1 : ℚ) else 0)]
  refine Finset.sum_congr rfl fun y _ => if_congr ?_ rfl rfl
  simp only [Equiv.subLeft_apply, mul_sub, mul_one, sub_eq_zero]

theorem cnt_T2 : (∑ x : R, ∑ y : R, if y = x * y then (1 : ℚ) else 0) =
    Nat.card (ZeroPairs R) := by
  unfold ZeroPairs
  rw [← cnt_nat (fun x y : R => x * y = 0), Finset.sum_comm,
    Finset.sum_comm (f := fun x y : R => if x * y = 0 then (1 : ℚ) else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.subLeft (1 : R)) (fun x => if x * y = 0 then (1 : ℚ) else 0)]
  refine Finset.sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  simp only [Equiv.subLeft_apply, sub_mul, one_mul, sub_eq_zero]

theorem cnt_one3 : (∑ x : R, ∑ y : R,
    if (1 : R) = x ∧ 1 = y ∧ 1 = x * y then (1 : ℚ) else 0) = 1 := by
  rw [cnt_congr (fun x y : R => 1 = x ∧ 1 = y ∧ 1 = x * y) (fun x y => x = 1 ∧ y = 1) ?_, cnt_pt]
  intro x y
  constructor
  · rintro ⟨rfl, rfl, _⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp

theorem sumE (hc : ∀ x y : R, x * y = 1 → y * x = 1) :
    (∑ x : R, ∑ y : R, E 1 x y (x * y)) = 3 * Fintype.card R + Nat.card Rˣ +
      2 * Nat.card (ZeroPairs R) - 2 * Nat.card (Idempotents R) - 3 := by
  have t1 : (∑ x : R, ∑ y : R, if (1 : R) = x then (1 : ℚ) else 0) = Fintype.card R := by
    rw [cnt_congr (fun x y : R => 1 = x) (fun x y => x = 1) (fun x y => eq_comm), cnt_l]
  have t2 : (∑ x : R, ∑ y : R, if (1 : R) = y then (1 : ℚ) else 0) = Fintype.card R := by
    rw [cnt_congr (fun x y : R => 1 = y) (fun x y => y = 1) (fun x y => eq_comm), cnt_r]
  have t4 : (∑ x : R, ∑ y : R, if x = y then (1 : ℚ) else 0) = Fintype.card R := by
    simp
  have u1 : (∑ x : R, ∑ y : R, if (1 : R) = x ∧ 1 = y then (1 : ℚ) else 0) = 1 := by
    rw [cnt_congr (fun x y : R => 1 = x ∧ 1 = y) (fun x y => x = 1 ∧ y = 1)
      (fun x y => by rw [eq_comm, @eq_comm _ 1 y]), cnt_pt]
  have u2 : (∑ x : R, ∑ y : R, if (1 : R) = x ∧ 1 = x * y then (1 : ℚ) else 0) = 1 := by
    rw [cnt_congr (fun x y : R => 1 = x ∧ 1 = x * y) (fun x y => x = 1 ∧ y = 1) ?_, cnt_pt]
    intro x y
    constructor
    · rintro ⟨rfl, h⟩
      rw [one_mul] at h
      exact ⟨rfl, h.symm⟩
    · rintro ⟨rfl, rfl⟩
      simp
  have u3 : (∑ x : R, ∑ y : R, if (1 : R) = y ∧ 1 = x * y then (1 : ℚ) else 0) = 1 := by
    rw [cnt_congr (fun x y : R => 1 = y ∧ 1 = x * y) (fun x y => x = 1 ∧ y = 1) ?_, cnt_pt]
    intro x y
    constructor
    · rintro ⟨rfl, h⟩
      rw [mul_one] at h
      exact ⟨h.symm, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp
  have u4 : (∑ x : R, ∑ y : R, if x = y ∧ x = x * y then (1 : ℚ) else 0) =
      Nat.card (Idempotents R) := by
    rw [cnt_congr (fun x y : R => x = y ∧ x = x * y) (fun x y => y = x ∧ x * x = x) ?_]
    · exact cnt_diag (fun x : R => x * x = x)
    intro x y
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h.symm⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h.symm⟩
  simp only [E, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [t1, t2, cnt_units hc, t4, cnt_T1, cnt_T2, u1, u2, u3, u4, cnt_one3]
  ring

theorem sumE2 :
    (∑ x : R, ∑ y : R, E2 1 x y (x * y)) = 2 * Fintype.card R +
      Nat.card (Involutions R) - 3 := by
  have v1 : (∑ x : R, ∑ y : R, if (1 : R) = x ∧ y = x * y then (1 : ℚ) else 0) =
      Fintype.card R := by
    rw [cnt_congr (fun x y : R => 1 = x ∧ y = x * y) (fun x y => x = 1) ?_, cnt_l]
    intro x y
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl; simp
  have v2 : (∑ x : R, ∑ y : R, if (1 : R) = y ∧ x = x * y then (1 : ℚ) else 0) =
      Fintype.card R := by
    rw [cnt_congr (fun x y : R => 1 = y ∧ x = x * y) (fun x y => y = 1) ?_, cnt_r]
    intro x y
    constructor
    · rintro ⟨rfl, _⟩; rfl
    · rintro rfl; simp
  have v3 : (∑ x : R, ∑ y : R, if (1 : R) = x * y ∧ x = y then (1 : ℚ) else 0) =
      Nat.card (Involutions R) := by
    rw [cnt_congr (fun x y : R => 1 = x * y ∧ x = y) (fun x y => y = x ∧ x * x = 1) ?_]
    · exact cnt_diag (fun x : R => x * x = 1)
    intro x y
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨rfl, h.symm⟩
    · rintro ⟨rfl, h⟩
      exact ⟨h.symm, rfl⟩
  simp only [E2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [v1, v2, v3, cnt_one3]
  ring

theorem k2_first (hc : ∀ x y : R, x * y = 1 → y * x = 1) :
    (∑ a : Fin 2 → R, (hits a : ℚ)) = 3 * Fintype.card R + Nat.card Rˣ +
      2 * Nat.card (ZeroPairs R) - 2 * Nat.card (Idempotents R) - 3 := by
  simp only [hits2]
  rw [sum_fin2 (fun x y : R => E 1 x y (x * y))]
  exact sumE hc

theorem k2_second (hc : ∀ x y : R, x * y = 1 → y * x = 1) :
    (∑ a : Fin 2 → R, (hits a : ℚ) ^ 2) = 7 * Fintype.card R + Nat.card Rˣ +
      2 * Nat.card (Involutions R) + 2 * Nat.card (ZeroPairs R) -
      2 * Nat.card (Idempotents R) - 9 := by
  simp only [hits2, E_sq]
  rw [sum_fin2 (fun x y : R => E 1 x y (x * y) + 2 * E2 1 x y (x * y))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sumE hc, sumE2]
  ring

end ring2

end Mo420885

theorem OMA.solution : type_of% @OMA.S_mo_420885.main := by
  intro F _ _ _ n k
  dsimp only
  have hc : ∀ x y : Mat F n, x * y = 1 → y * x = 1 := fun x y h => mul_eq_one_comm.mp h
  have hM : (Fintype.card (Mat F n) : ℚ) = (Fintype.card F : ℚ) ^ (n * n) := by
    have h0 : Fintype.card (Fin n → Fin n → F) = Fintype.card F ^ (n * n) := by
      simp [pow_mul]
    have h1 : Fintype.card (Mat F n) = Fintype.card F ^ (n * n) := h0
    rw [h1]
    push_cast
    rfl
  refine ⟨fun j => ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Mo420885.part1]
  · exact Mo420885.part2 k
  · rw [Mo420885.part2]
    exact congrArg (fun t => t / ((Fintype.card (Mat F n) : ℚ)) ^ k)
      (Mo420885.transfer (A := Mat F n) k (fun m => ((m : ℚ) - transferMean (Mat F n) k) ^ 2))
  · exact Mo420885.part4 k
  · have h1 := Mo420885.k2_first (R := Mat F n) hc
    rw [hM] at h1
    rw [h1]
    rfl
  · have h1 := Mo420885.k2_first (R := Mat F n) hc
    have h2 := Mo420885.k2_second (R := Mat F n) hc
    rw [hM] at h1 h2
    have hc2 : ((Fintype.card (Fin 2 → Mat F n) : ℕ) : ℚ) = ((Fintype.card F : ℚ) ^ (n * n)) ^ 2 := by
      rw [← hM]
      simp
    have e : ∀ μ : ℚ, ∑ a : Fin 2 → Mat F n, ((hits a : ℚ) - μ) ^ 2 =
        ∑ a : Fin 2 → Mat F n, (hits a : ℚ) ^ 2 - 2 * μ * ∑ a : Fin 2 → Mat F n, (hits a : ℚ) +
          ((Fintype.card F : ℚ) ^ (n * n)) ^ 2 * μ ^ 2 := by
      intro μ
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hc2]
      ring
    have hq : (Fintype.card F : ℚ) ^ (n * n) ≠ 0 := by
      have : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
      positivity
    rw [e, h1, h2]
    simp only [G, T, D, J]
    field_simp
    ring
  · exact Mo420885.T_rank n
  · exact Matrix.card_GL_field n
  · exact fun u v h => Mo420885.pm_card k u v h
