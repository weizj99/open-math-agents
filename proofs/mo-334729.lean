import OMAStatements.S_mo_334729

-- Problem: Structure of the variety of $n$-tuples of $m \times m$ matrices with zero product
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_334729.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO334729

theorem card_pairs :
    Nat.card {p : Matrix (Fin 1) (Fin 1) (ZMod 2) × Matrix (Fin 1) (Fin 1) (ZMod 2) //
      p.1 * p.2 = 0} = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

end MO334729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334729.main) := by
  intro h
  have h0 := h (ZMod 2) 1
  have h2 : Nat.card (ZMod 2) = 2 := by simp
  rw [MO334729.card_pairs, h2] at h0
  revert h0
  simp [Finset.sum_range_succ, OMA.S_mo_334729.qbinom, OMA.S_mo_334729.glOrder]
