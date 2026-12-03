import OMAStatements.S_arxiv_2002_06164

-- Problem: The positive tropical Grassmannian, the hypersimplex, and the m=2 amplituhedron
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2002_06164.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Aux2002

open OMA.S_arxiv_2002_06164

theorem count (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    aeColoopless (hat σ) + 1 = aeLoopless σ := by
  unfold aeColoopless aeLoopless hat
  have h1 : (Finset.univ.filter fun i => (σ * (finRotate (m + 1))⁻¹) i < i).card
      = (Finset.univ.filter fun j => σ j < finRotate (m + 1) j).card := by
    apply Finset.card_equiv (finRotate (m + 1)).symm
    intro i
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  have h2 : (Finset.univ.filter fun j => σ j < finRotate (m + 1) j)
      = (Finset.univ.filter fun j => σ j ≤ j).erase (Fin.last m) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = Fin.last m
    · subst hj
      simp
    · have := coe_finRotate_of_ne_last hj
      simp only [hj, ne_eq, not_false_eq_true, true_and, Fin.lt_def, Fin.le_def]
      omega
  rw [h1, h2, Finset.card_erase_add_one]
  simp [Fin.le_last]

theorem hat_mul (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) :
    hat (τ * finRotate (m + 1)) = τ := by
  simp [hat]

end Aux2002

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_06164.main := by
  intro m
  refine ⟨Aux2002.count m, fun k => ⟨?_, ?_, ?_⟩⟩
  · intro σ hσ
    have h := Aux2002.count m σ
    simp only [Set.mem_ofPred_eq] at hσ ⊢
    omega
  · intro a _ b _ h
    exact mul_right_cancel h
  · intro τ hτ
    refine ⟨τ * finRotate (m + 1), ?_, Aux2002.hat_mul m τ⟩
    have h := Aux2002.count m (τ * finRotate (m + 1))
    rw [Aux2002.hat_mul] at h
    simp only [Set.mem_ofPred_eq] at hτ ⊢
    omega
