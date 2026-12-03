import OMAStatements.S_mo_458470

-- Problem: Commutant of irrep of $S_n$ (over local field)
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_458470.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo458470

variable {k : Type} [Field k] {n : ℕ}

lemma mulVec_formula (M : Matrix (Fin n) (Fin n) k) (c d : k)
    (hM : ∀ i j, M i j = c + if i = j then d else 0) (v : Fin n → k) (i : Fin n) :
    M.mulVec v i = c * ∑ j, v j + d * v i := by
  simp only [Matrix.mulVec, dotProduct, hM, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma comm_of_formula (M : Matrix (Fin n) (Fin n) k) (c d : k)
    (hM : ∀ i j, M i j = c + if i = j then d else 0) (σ : Equiv.Perm (Fin n)) (v : Fin n → k) :
    M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ := by
  funext i
  rw [Function.comp_apply, mulVec_formula M c d hM, mulVec_formula M c d hM]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ v]

lemma back (hn : (n : k) ≠ 0) (M : Matrix (Fin n) (Fin n) k) (a b : k)
    (h1 : M.mulVec (fun _ => (1 : k)) = a • (fun _ => (1 : k)))
    (h2 : ∀ v : Fin n → k, ∑ i, v i = 0 → M.mulVec v = b • v) (v : Fin n → k) (i : Fin n) :
    M.mulVec v i = (a - b) / n * ∑ j, v j + b * v i := by
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, v j = s := ⟨_, rfl⟩
  have hv : v = (s / n) • (fun _ : Fin n => (1 : k)) + (v - (s / n) • (fun _ : Fin n => (1 : k))) := by
    abel
  have hns : (n : k) * (s / n) = s := by
    rw [mul_comm]; exact div_mul_cancel₀ s hn
  have hw : ∑ j, (v - (s / n) • (fun _ : Fin n => (1 : k))) j = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib, hs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hns, sub_self]
  have e : M.mulVec v = (s / n) • (a • (fun _ : Fin n => (1 : k)))
      + b • (v - (s / n) • (fun _ : Fin n => (1 : k))) := by
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, h1, h2 _ hw]
  rw [e, hs]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one]
  ring

lemma entry (M : Matrix (Fin n) (Fin n) k)
    (h : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k), M.mulVec (v ∘ σ) = (M.mulVec v) ∘ σ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : M (σ i) (σ j) = M i j := by
  have key := congrFun (h σ (Pi.single (σ j) 1)) i
  have e : (Pi.single (σ j) (1 : k)) ∘ σ = Pi.single j 1 := by
    funext x
    simp [Pi.single_apply, σ.injective.eq_iff]
  rw [e] at key
  simpa [Matrix.mulVec_single_one] using key.symm

lemma offdiag (M : Matrix (Fin n) (Fin n) k)
    (hE : ∀ (σ : Equiv.Perm (Fin n)) (i j : Fin n), M (σ i) (σ j) = M i j)
    {i j i' j' : Fin n} (hij : i ≠ j) (hij' : i' ≠ j') : M i j = M i' j' := by
  have A : ∀ {i j j' : Fin n}, i ≠ j → i ≠ j' → M i j = M i j' := by
    intro i j j' h1 h2
    have := hE (Equiv.swap j j') i j
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left] at this
    exact this.symm
  have B : ∀ {i j : Fin n}, M i j = M j i := by
    intro i j
    have := hE (Equiv.swap i j) i j
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    exact this.symm
  by_cases h : i = i'
  · subst h; exact A hij hij'
  · exact (A hij h).trans (B.trans (A (Ne.symm h) hij'))

end Mo458470

theorem OMA.solution : type_of% @OMA.S_mo_458470.main := by
  intro k _ n hn2 hn
  refine ⟨fun M => ⟨fun h => ?_, ?_⟩, fun a b => ?_⟩
  · have hE := Mo458470.entry M h
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro hh
      have := congrArg Fin.val hh
      simp [i0, i1] at this
    have hM : ∀ i j, M i j = M i0 i1 + if i = j then (M i0 i0 - M i0 i1) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have := hE (Equiv.swap i0 i) i0 i0
        rw [Equiv.swap_apply_left] at this
        rw [this]; simp
      · rw [if_neg hij, add_zero]
        exact Mo458470.offdiag M hE hij h01
    refine ⟨M i0 i1 * ∑ _j : Fin n, (1 : k) + (M i0 i0 - M i0 i1) * 1, M i0 i0 - M i0 i1, ?_, ?_⟩
    · funext i
      rw [Mo458470.mulVec_formula M _ _ hM]
      simp
    · intro v hv
      funext i
      rw [Mo458470.mulVec_formula M _ _ hM, hv]
      simp
  · rintro ⟨a, b, h1, h2⟩ σ v
    funext i
    rw [Function.comp_apply, Mo458470.back hn M a b h1 h2, Mo458470.back hn M a b h1 h2]
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]
  · let M : Matrix (Fin n) (Fin n) k := Matrix.of fun i j => (a - b) / n + if i = j then b else 0
    have hM : ∀ i j, M i j = (a - b) / n + if i = j then b else 0 := fun i j => rfl
    refine ⟨M, Mo458470.comm_of_formula M _ _ hM, ?_, ?_⟩
    · funext i
      rw [Mo458470.mulVec_formula M _ _ hM]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hn]
      ring
    · intro v hv
      funext i
      rw [Mo458470.mulVec_formula M _ _ hM, hv]
      simp
