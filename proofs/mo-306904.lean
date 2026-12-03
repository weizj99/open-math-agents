import OMAStatements.S_mo_306904

-- Problem: Bounds related to Monomial Symmetric Functions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_306904.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Equiv Equiv.Perm

namespace Mo306904

open OMA.S_mo_306904

theorem exists_nat_pow {α : Type*} [Finite α] (f : Perm α) {x y : α} (h : SameCycle f x y) :
    ∃ n : ℕ, (f ^ n) x = y := by
  obtain ⟨i, hi⟩ := h
  have hpos : (0 : ℤ) < orderOf f := by exact_mod_cast orderOf_pos f
  refine ⟨(i % (orderOf f : ℤ)).toNat, ?_⟩
  have h1 : ((i % (orderOf f : ℤ)).toNat : ℤ) = i % (orderOf f : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  rw [← zpow_natCast, h1, zpow_mod_orderOf]
  exact hi

theorem fwd {m : ℕ} (σ : Perm (Fin (m + 1))) (e : Perm (Fin m))
    (hstep : ∀ x, SameCycle σ (Fin.succ x) (Fin.succ (e x))) {x y : Fin m}
    (h : SameCycle e x y) : SameCycle σ (Fin.succ x) (Fin.succ y) := by
  obtain ⟨n, hn⟩ := exists_nat_pow e h
  have key : ∀ n : ℕ, SameCycle σ (Fin.succ x) (Fin.succ ((e ^ n) x)) := by
    intro n
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (hstep _)
  have := key n
  rwa [hn] at this

theorem bwd {m : ℕ} (σ : Perm (Fin (m + 1))) (e : Perm (Fin m)) (π : Fin (m + 1) → Fin m)
    (hπ : ∀ x, π (Fin.succ x) = x) (hstep : ∀ v, SameCycle e (π v) (π (σ v))) {x y : Fin m}
    (h : SameCycle σ (Fin.succ x) (Fin.succ y)) : SameCycle e x y := by
  obtain ⟨n, hn⟩ := exists_nat_pow σ h
  have key : ∀ n : ℕ, SameCycle e (π (Fin.succ x)) (π ((σ ^ n) (Fin.succ x))) := by
    intro n
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.trans (hstep _)
  have := key n
  rwa [hn, hπ, hπ] at this

theorem H_zero {m : ℕ} (e : Perm (Fin m)) (x y : Fin m) :
    SameCycle (decomposeFin.symm ((0 : Fin (m + 1)), e)) (Fin.succ x) (Fin.succ y) ↔
      SameCycle e x y := by
  have hs : ∀ w : Fin m,
      decomposeFin.symm ((0 : Fin (m + 1)), e) (Fin.succ w) = Fin.succ (e w) := by
    intro w
    rw [decomposeFin_symm_apply_succ, swap_self]
    rfl
  obtain ⟨π, hπ0, hπs⟩ : ∃ π : Fin (m + 1) → Fin m, π 0 = x ∧ ∀ w, π (Fin.succ w) = w :=
    ⟨fun v => Fin.cases x id v, by simp, fun w => by simp⟩
  constructor
  · intro h
    refine bwd _ e π hπs ?_ h
    intro v
    cases v using Fin.cases with
    | zero =>
      rw [decomposeFin_symm_apply_zero]
    | succ w =>
      rw [hs w, hπs, hπs]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  · intro h
    refine fwd _ e ?_ h
    intro w
    rw [← hs w]
    exact sameCycle_apply_right.2 (SameCycle.refl _ _)

theorem H_succ {m : ℕ} (q : Fin m) (e : Perm (Fin m)) (x y : Fin m) :
    SameCycle (decomposeFin.symm (Fin.succ q, e)) (Fin.succ x) (Fin.succ y) ↔
      SameCycle e x y := by
  have h0 : decomposeFin.symm (Fin.succ q, e) 0 = Fin.succ q :=
    decomposeFin_symm_apply_zero _ _
  have hs1 : ∀ w, e w = q → decomposeFin.symm (Fin.succ q, e) (Fin.succ w) = 0 := by
    intro w hw
    rw [decomposeFin_symm_apply_succ, hw, swap_apply_right]
  have hs2 : ∀ w, e w ≠ q →
      decomposeFin.symm (Fin.succ q, e) (Fin.succ w) = Fin.succ (e w) := by
    intro w hw
    rw [decomposeFin_symm_apply_succ]
    exact swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h => hw (Fin.succ_injective _ h))
  obtain ⟨π, hπ0, hπs⟩ : ∃ π : Fin (m + 1) → Fin m, π 0 = q ∧ ∀ w, π (Fin.succ w) = w :=
    ⟨fun v => Fin.cases q id v, by simp, fun w => by simp⟩
  constructor
  · intro h
    refine bwd _ e π hπs ?_ h
    intro v
    cases v using Fin.cases with
    | zero =>
      rw [h0, hπ0, hπs]
    | succ w =>
      by_cases hw : e w = q
      · rw [hs1 w hw, hπ0, hπs, ← hw]
        exact sameCycle_apply_right.2 (SameCycle.refl _ _)
      · rw [hs2 w hw, hπs, hπs]
        exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  · intro h
    refine fwd _ e ?_ h
    intro w
    by_cases hw : e w = q
    · have h2 : decomposeFin.symm (Fin.succ q, e)
          (decomposeFin.symm (Fin.succ q, e) (Fin.succ w)) = Fin.succ (e w) := by
        rw [hs1 w hw, h0, hw]
      rw [← h2]
      exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))
    · rw [← hs2 w hw]
      exact sameCycle_apply_right.2 (SameCycle.refl _ _)

theorem card_eq {m : ℕ} (σ : Perm (Fin (m + 1))) (e : Perm (Fin m))
    (H : ∀ x y, SameCycle σ (Fin.succ x) (Fin.succ y) ↔ SameCycle e x y)
    (q : Fin m) (hq : SameCycle σ 0 (Fin.succ q)) :
    Nat.card (Cycles σ) = Nat.card (Cycles e) := by
  let f : Cycles e → Cycles σ := Quotient.map Fin.succ (fun x y h => (H x y).2 h)
  have hf : Function.Bijective f := by
    constructor
    · intro c d
      induction c using Quotient.inductionOn with | _ x =>
      induction d using Quotient.inductionOn with | _ y =>
      intro h
      have h' : Quotient.mk (SameCycle.setoid σ) (Fin.succ x) =
          Quotient.mk (SameCycle.setoid σ) (Fin.succ y) := h
      exact Quotient.sound ((H x y).1 (Quotient.exact h'))
    · intro c
      induction c using Quotient.inductionOn with | _ v =>
      cases v using Fin.cases with
      | zero => exact ⟨Quotient.mk _ q, Quotient.sound hq.symm⟩
      | succ x => exact ⟨Quotient.mk _ x, rfl⟩
  exact (Nat.card_eq_of_bijective f hf).symm

theorem card_succ' {m : ℕ} (σ : Perm (Fin (m + 1))) (e : Perm (Fin m))
    (H : ∀ x y, SameCycle σ (Fin.succ x) (Fin.succ y) ↔ SameCycle e x y)
    (h0 : ∀ x, ¬ SameCycle σ 0 (Fin.succ x)) :
    Nat.card (Cycles σ) = Nat.card (Cycles e) + 1 := by
  let f : Cycles e → Cycles σ := Quotient.map Fin.succ (fun x y h => (H x y).2 h)
  let g : Option (Cycles e) → Cycles σ :=
    fun o => Option.elim o (Quotient.mk (SameCycle.setoid σ) 0) f
  have hg : Function.Bijective g := by
    constructor
    · intro c d
      cases c with
      | none =>
        cases d with
        | none => intro _; rfl
        | some d =>
          induction d using Quotient.inductionOn with | _ y =>
          intro h
          have h' : Quotient.mk (SameCycle.setoid σ) 0 =
              Quotient.mk (SameCycle.setoid σ) (Fin.succ y) := h
          exact absurd (Quotient.exact h') (h0 y)
      | some c =>
        cases d with
        | none =>
          induction c using Quotient.inductionOn with | _ y =>
          intro h
          have h' : Quotient.mk (SameCycle.setoid σ) (Fin.succ y) =
              Quotient.mk (SameCycle.setoid σ) 0 := h
          exact absurd (Quotient.exact h'.symm) (h0 y)
        | some d =>
          induction c using Quotient.inductionOn with | _ x =>
          induction d using Quotient.inductionOn with | _ y =>
          intro h
          have h' : Quotient.mk (SameCycle.setoid σ) (Fin.succ x) =
              Quotient.mk (SameCycle.setoid σ) (Fin.succ y) := h
          exact congrArg some (Quotient.sound ((H x y).1 (Quotient.exact h')))
    · intro c
      induction c using Quotient.inductionOn with | _ v =>
      cases v using Fin.cases with
      | zero => exact ⟨none, rfl⟩
      | succ x => exact ⟨some (Quotient.mk _ x), rfl⟩
  rw [← Nat.card_eq_of_bijective g hg, Finite.card_option]

theorem cyc_zero_case {m : ℕ} (e : Perm (Fin m)) :
    Nat.card (Cycles (decomposeFin.symm ((0 : Fin (m + 1)), e))) =
      Nat.card (Cycles e) + 1 := by
  refine card_succ' _ e (H_zero e) ?_
  intro x h
  obtain ⟨i, hi⟩ := h
  have hfix : decomposeFin.symm ((0 : Fin (m + 1)), e) 0 = 0 :=
    decomposeFin_symm_apply_zero _ _
  rw [zpow_apply_eq_self_of_apply_eq_self hfix] at hi
  exact Fin.succ_ne_zero x hi.symm

theorem cyc_succ_case {m : ℕ} (q : Fin m) (e : Perm (Fin m)) :
    Nat.card (Cycles (decomposeFin.symm (Fin.succ q, e))) = Nat.card (Cycles e) := by
  refine card_eq _ e (H_succ q e) q ?_
  have h := sameCycle_apply_right.2
    (SameCycle.refl (decomposeFin.symm (Fin.succ q, e)) 0)
  rwa [decomposeFin_symm_apply_zero] at h

theorem sum_pow_cyc (z : ℝ) : ∀ m : ℕ,
    (∑ σ : Perm (Fin m), z ^ Nat.card (Cycles σ)) = ∏ i : Fin m, (z + (i.val : ℝ))
  | 0 => by
    simp
  | m + 1 => by
    rw [← Equiv.sum_comp (decomposeFin (n := m)).symm, Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    simp only [cyc_zero_case, cyc_succ_case]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← sum_pow_cyc z m]
    simp only [pow_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
    ring

theorem card_merged {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).card = Nat.card (Cycles σ) := by
  unfold mergedParts
  simp
  exact (@Nat.card_eq_fintype_card _ (Fintype.ofFinite _)).symm

theorem merged_pos {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m))
    (k : ℕ) (hk : k ∈ mergedParts a σ) : 0 < k := by
  unfold mergedParts at hk
  simp only [Multiset.mem_map] at hk
  obtain ⟨c, -, rfl⟩ := hk
  induction c using Quotient.inductionOn with | _ i =>
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp [ha i]⟩

theorem merged_sum {m : ℕ} (a : Fin m → ℕ) (σ : Perm (Fin m)) :
    (mergedParts a σ).sum = ∑ i, a i := by
  unfold mergedParts
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

noncomputable def partOf {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (σ : Perm (Fin m)) :
    Nat.Partition (∑ i, a i) where
  parts := mergedParts a σ
  parts_pos := fun hi => merged_pos a ha σ _ hi
  parts_sum := merged_sum a σ

theorem G {ι κ : Type*} [Fintype ι] [Fintype κ] (g : ι → κ) (P : ι → κ → Prop)
    [dP : ∀ i k, Decidable (P i k)] (hP : ∀ i k, P i k ↔ g i = k) (s : ι → ℕ) (t : κ → ℕ)
    (hs : ∀ i, s i = t (g i)) (u : κ → ℝ) (L : ℝ) (hL : 0 < L) :
    (∑ k, |(∑ i, if P i k then (-1 : ℝ) ^ (s i) else 0) / L| * u k) =
      (∑ i, u (g i)) / L := by
  classical
  have h1 : ∀ k, (∑ i, if P i k then (-1 : ℝ) ^ (s i) else 0) =
      (-1) ^ (t k) * ∑ i, if g i = k then (1 : ℝ) else 0 := by
    intro k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g i = k
    · rw [if_pos ((hP i k).2 h), if_pos h, hs i, h, mul_one]
    · rw [if_neg (fun h' => h ((hP i k).1 h')), if_neg h, mul_zero]
  have h2 : ∀ k, |(∑ i, if P i k then (-1 : ℝ) ^ (s i) else 0) / L| * u k =
      (∑ i, if g i = k then u k else 0) / L := by
    intro k
    rw [h1 k, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hL,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num),
      div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [h2]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

end Mo306904

open Mo306904 OMA.S_mo_306904 in
theorem OMA.solution : type_of% @OMA.S_mo_306904.main := by
  intro m a ha z hz
  have hL : (0 : ℝ) < (labelingFactor a : ℝ) := by
    have : 0 < labelingFactor a := by
      unfold labelingFactor
      exact Finset.prod_pos fun j _ => Nat.factorial_pos _
    exact_mod_cast this
  have key0 := G (partOf a ha) (fun σ b => mergedParts a σ = b.parts)
      (fun σ b => ⟨fun h => Nat.Partition.ext h, fun h => by rw [← h]; rfl⟩)
      (fun σ => m - Nat.card (Cycles σ)) (fun b => m - b.parts.card)
      (fun σ => by
        show m - Nat.card (Cycles σ) = m - (mergedParts a σ).card
        rw [card_merged])
      (fun b => z ^ b.parts.card) (labelingFactor a : ℝ) hL
  have key : (∑ b : Nat.Partition (∑ i, a i), |coefficient a b.parts| * z ^ b.parts.card) =
      (∑ σ : Perm (Fin m), z ^ (partOf a ha σ).parts.card) / (labelingFactor a : ℝ) := by
    unfold coefficient
    convert key0
  rw [key]
  congr 1
  rw [← sum_pow_cyc z m]
  refine Finset.sum_congr rfl fun σ _ => ?_
  show z ^ (mergedParts a σ).card = _
  rw [card_merged]
