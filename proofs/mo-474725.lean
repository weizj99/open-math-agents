import OMAStatements.S_mo_474725

-- Problem: Skew Jack polynomial when the Jack parameter is zero
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_474725.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo474725

open Finset OMA.S_mo_474725

lemma sum_ext_zero (f : ℕ → ℕ) (T T' : ℕ) (hT : T ≤ T') (hf : ∀ t, T ≤ t → f t = 0) :
    ∑ t ∈ range T', f t = ∑ t ∈ range T, f t := by
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [mem_range] at hx ⊢
    omega
  · intro x _ hx
    simp only [mem_range] at hx
    exact hf x (by omega)

lemma sum_ind (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (a : ℕ)
    (hp : ∀ t, p t → t = a) :
    ∑ t ∈ S, (if p t then 1 else 0) = if (a ∈ S ∧ p a) then 1 else 0 := by
  by_cases h : a ∈ S ∧ p a
  · rw [if_pos h, Finset.sum_eq_single a]
    · rw [if_pos h.2]
    · intro b _ hb
      rw [if_neg (fun hpb => hb (hp b hpb))]
    · intro ha
      exact absurd h.1 ha
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg]
    intro hpt
    have := hp t hpt
    subst this
    exact h ⟨ht, hpt⟩

lemma cert_zero : Certificate 0 0 0 := by
  refine ⟨0, 0, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp

lemma cert_add {o1 i1 w1 o2 i2 w2 : ℕ → ℕ} (h1 : Certificate o1 i1 w1)
    (h2 : Certificate o2 i2 w2) : Certificate (o1 + o2) (i1 + i2) (w1 + w2) := by
  obtain ⟨R1, T1, A1, a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨R2, T2, A2, b1, b2, b3, b4, b5⟩ := h2
  refine ⟨max R1 R2, max T1 T2, fun r t => A1 r t + A2 r t, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t hrt
    have e1 : A1 r t = 0 := a1 r t (by omega)
    have e2 : A2 r t = 0 := b1 r t (by omega)
    simp [e1, e2]
  · intro r
    have e1 := sum_ext_zero (fun t => A1 r t) T1 (max T1 T2) (le_max_left _ _)
      (fun t ht => a1 r t (Or.inr ht))
    have e2 := sum_ext_zero (fun t => A2 r t) T2 (max T1 T2) (le_max_right _ _)
      (fun t ht => b1 r t (Or.inr ht))
    simp only [Pi.add_apply, Finset.sum_add_distrib] at e1 e2 ⊢
    have := a2 r
    have := b2 r
    omega
  · intro t
    have e1 := sum_ext_zero (fun r => A1 r t) R1 (max R1 R2) (le_max_left _ _)
      (fun r hr => a1 r t (Or.inl hr))
    have e2 := sum_ext_zero (fun r => A2 r t) R2 (max R1 R2) (le_max_right _ _)
      (fun r hr => b1 r t (Or.inl hr))
    simp only [Pi.add_apply, Finset.sum_add_distrib] at e1 e2 ⊢
    have := a3 t
    have := b3 t
    omega
  · intro r t
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have := a4 r t
    have := b4 r t
    omega
  · intro r t
    simp only [Finset.sum_add_distrib]
    have := a5 r t
    have := b5 r t
    omega

lemma cert_column (h i : ℕ) (hi : i ≤ h) :
    Certificate (column h) (column i) (column (h - i)) := by
  refine ⟨h, h - i, fun r t => if r = i + t ∧ t < h - i then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro r t hrt
    show (if r = i + t ∧ t < h - i then 1 else 0) = 0
    rw [if_neg]
    omega
  · intro r
    have e1 : ∑ t ∈ range (h - i), (if r = i + t ∧ t < h - i then 1 else 0)
        = if (r - i ∈ range (h - i) ∧ (r = i + (r - i) ∧ r - i < h - i)) then 1 else 0 :=
      sum_ind _ (fun t => r = i + t ∧ t < h - i) (r - i) (by intro t ht; omega)
    rw [e1]
    simp only [column, mem_range]
    split_ifs <;> omega
  · intro t
    have e1 : ∑ r ∈ range h, (if r = i + t ∧ t < h - i then 1 else 0)
        = if (i + t ∈ range h ∧ (i + t = i + t ∧ t < h - i)) then 1 else 0 :=
      sum_ind _ (fun r => r = i + t ∧ t < h - i) (i + t) (by intro r hr; omega)
    rw [e1]
    simp only [column, mem_range, true_and]
    split_ifs <;> omega
  · intro r t
    have e1 : ∑ s ∈ range (t + 1), (if r + 1 = i + s ∧ s < h - i then 1 else 0)
        = if (r + 1 - i ∈ range (t + 1) ∧ (r + 1 = i + (r + 1 - i) ∧ r + 1 - i < h - i))
          then 1 else 0 :=
      sum_ind _ (fun s => r + 1 = i + s ∧ s < h - i) (r + 1 - i) (by intro s hs; omega)
    have e2 : ∑ s ∈ range t, (if r = i + s ∧ s < h - i then 1 else 0)
        = if (r - i ∈ range t ∧ (r = i + (r - i) ∧ r - i < h - i)) then 1 else 0 :=
      sum_ind _ (fun s => r = i + s ∧ s < h - i) (r - i) (by intro s hs; omega)
    rw [e1, e2]
    simp only [column, mem_range]
    split_ifs <;> omega
  · intro r t
    have e1 : ∑ j ∈ range (r + 1), (if j = i + (t + 1) ∧ t + 1 < h - i then 1 else 0)
        = if (i + (t + 1) ∈ range (r + 1) ∧ (i + (t + 1) = i + (t + 1) ∧ t + 1 < h - i))
          then 1 else 0 :=
      sum_ind _ (fun j => j = i + (t + 1) ∧ t + 1 < h - i) (i + (t + 1))
        (by intro s hs; omega)
    have e2 : ∑ j ∈ range r, (if j = i + t ∧ t < h - i then 1 else 0)
        = if (i + t ∈ range r ∧ (i + t = i + t ∧ t < h - i)) then 1 else 0 :=
      sum_ind _ (fun j => j = i + t ∧ t < h - i) (i + t) (by intro s hs; omega)
    rw [e1, e2]
    simp only [mem_range, true_and]
    split_ifs <;> omega

lemma heightSum_succ {m : ℕ} (h : Fin (m + 1) → ℕ) :
    heightSum h = column (h 0) + heightSum (fun j : Fin m => h j.succ) := by
  funext r
  simp only [heightSum, Pi.add_apply, column, Fin.sum_univ_succ]

lemma key : ∀ (m : ℕ) (h : Fin m → ℕ) (x : (ℕ → ℕ) × (ℕ → ℕ)),
    (∏ j, splitColumn (h j)).coeff x ≠ 0 → Certificate (heightSum h) x.1 x.2 := by
  intro m
  induction m with
  | zero =>
    intro h x hx
    rw [Fin.prod_univ_zero] at hx
    have hx0 : x = 0 := by
      by_contra hne
      classical
      apply hx
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        if_neg (fun e => hne e.symm)]
    subst hx0
    have : heightSum h = 0 := by
      funext r
      simp [heightSum]
    rw [this]
    exact cert_zero
  | succ m ih =>
    intro h x hx
    rw [Fin.prod_univ_succ, splitColumn, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply] at hx
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    by_cases hd : ∃ d, (column i.val, column (h 0 - i.val)) + d = x
    · obtain ⟨d, rfl⟩ := hd
      rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul] at hi
      have c1 := ih (fun j : Fin m => h j.succ) d hi
      have c2 := cert_column (h 0) i.val (by have := i.isLt; omega)
      rw [heightSum_succ]
      exact cert_add c2 c1
    · exfalso
      apply hi
      apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
      intro d hd'
      exact hd ⟨d, hd'⟩

end Mo474725

theorem OMA.solution : type_of% @OMA.S_mo_474725.main := by
  intro m h μ ν hc
  exact Mo474725.key m h (μ, ν) hc
