import OMAStatements.S_mo_351785

-- Problem: Naive generalization of determinant from matrices to higher rank tensors
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_351785.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace CayleyHyperdet

open OMA.S_mo_351785

lemma sign_mul' {n : ℕ} (a b : Equiv.Perm (Fin n)) : sign (a * b) = sign a * sign b := by
  unfold sign
  rw [Equiv.Perm.sign_mul]
  push_cast
  rfl

lemma sign_sq {n : ℕ} (a : Equiv.Perm (Fin n)) : sign a * sign a = 1 := by
  unfold sign
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h | h <;> simp [h]

lemma sum_relabel (n r : ℕ) (T : (Fin r → Fin n) → ℝ) (τ : Fin r → Equiv.Perm (Fin n)) :
    ∑ σ : Fin r → Equiv.Perm (Fin n),
        (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => τ j (σ j i))
      = (∏ j, sign (τ j)) * ∑ σ : Fin r → Equiv.Perm (Fin n),
        (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i) := by
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  simp only [Equiv.coe_mulLeft, Pi.mul_apply, Equiv.Perm.mul_apply, sign_mul',
    Finset.prod_mul_distrib]
  have h : (∏ j, sign (τ j)) * (∏ j, sign (τ j)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [sign_sq]
  have e : ∀ P A B : ℝ, P * P = 1 → A * B = P * (P * A * B) := by
    intro P A B h
    linear_combination (-(A * B)) * h
  exact e _ _ _ h

lemma sum_odd_zero (m r : ℕ) (T : (Fin r → Fin (m + 2)) → ℝ) (hr : Odd r) :
    ∑ σ : Fin r → Equiv.Perm (Fin (m + 2)),
        (∏ j, sign (σ j)) * ∏ i : Fin (m + 2), T (fun j => σ j i) = 0 := by
  have hc : sign (Equiv.swap (0 : Fin (m + 2)) 1) = -1 := by
    unfold sign
    rw [Equiv.Perm.sign_swap (by simp)]
    simp
  have key : ∑ σ : Fin r → Equiv.Perm (Fin (m + 2)),
        (∏ j, sign (σ j)) * ∏ i : Fin (m + 2), T (fun j => σ j i)
      = ∑ σ : Fin r → Equiv.Perm (Fin (m + 2)),
        -((∏ j, sign (σ j)) * ∏ i : Fin (m + 2), T (fun j => σ j i)) := by
    apply Fintype.sum_equiv (Equiv.mulRight (fun _ => Equiv.swap (0 : Fin (m + 2)) 1))
    intro σ
    simp only [Equiv.coe_mulRight, Pi.mul_apply, Equiv.Perm.mul_apply, sign_mul',
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hp : ∏ i : Fin (m + 2), T (fun j => σ j (Equiv.swap (0 : Fin (m + 2)) 1 i))
        = ∏ i : Fin (m + 2), T (fun j => σ j i) :=
      Equiv.prod_comp (Equiv.swap (0 : Fin (m + 2)) 1) (fun i => T (fun j => σ j i))
    rw [hc, hr.neg_one_pow, hp]
    ring
  rw [Finset.sum_neg_distrib] at key
  linarith

end CayleyHyperdet

theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  refine ⟨?_, ?_⟩
  · intro n r T τ
    simp only [OMA.S_mo_351785.cayley]
    rw [CayleyHyperdet.sum_relabel, mul_div_assoc]
  · intro n r T hn hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [OMA.S_mo_351785.cayley]
    rw [CayleyHyperdet.sum_odd_zero m r T hr, zero_div]
