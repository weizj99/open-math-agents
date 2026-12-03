import OMAStatements.S_mo_383627

-- Problem: Relation between root subgroups and the root system in unitary groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_383627.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo383627

/-- The count over `Fin 4 → Fin 4`, with `z` playing the role of zero: nonzero vectors with an
even number of coordinates different from `z`. -/
theorem count_fin : ∀ z : Fin 4,
    Fintype.card {w : Fin 4 → Fin 4 // w ≠ (fun _ => z) ∧
      ((if w 0 = z then 0 else 1) + (if w 1 = z then 0 else 1) +
        (if w 2 = z then 0 else 1) + (if w 3 = z then 0 else 1) : ℕ) % 2 = 0} = 135 := by
  decide +kernel

theorem two_eq_zero {F : Type} [Field F] (h3 : ∀ x : F, x ≠ 0 → x ^ 3 = 1) : (2 : F) = 0 := by
  by_contra h2
  have h7 : (7 : F) = 0 := by linear_combination h3 2 h2
  by_cases h3z : (3 : F) = 0
  · have : (1 : F) = 0 := by linear_combination h7 - 2 * h3z
    exact one_ne_zero this
  · have h26 : (26 : F) = 0 := by linear_combination h3 3 h3z
    exact h2 (by linear_combination 4 * h7 - h26)

theorem cast_eq_zero_iff {F : Type} [Field F] (h2 : (2 : F) = 0) (n : ℕ) :
    ((n : F) = 0 ↔ n % 2 = 0) := by
  have hc : (n : F) = ((n % 2 : ℕ) : F) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [Nat.cast_add, Nat.cast_mul]
    simp [h2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [hc, h] <;> simp

end Mo383627

theorem OMA.solution : type_of% @OMA.S_mo_383627.main := by
  intro F _ _ _ hF
  have h3 : ∀ x : F, x ≠ 0 → x ^ 3 = 1 := by
    intro x hx
    have := FiniteField.pow_card_sub_one_eq_one x hx
    rwa [hF] at this
  have h2 : (2 : F) = 0 := Mo383627.two_eq_zero h3
  let e : F ≃ Fin 4 := Fintype.equivFinOfCardEq hF
  have key : ∀ x : F, x * x ^ 2 = ((if e x = e 0 then 0 else 1 : ℕ) : F) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hne : e x ≠ e 0 := fun h => hx (e.injective h)
      rw [if_neg hne, Nat.cast_one, ← h3 x hx]
      ring
  have hcard := Mo383627.count_fin (e 0)
  rw [show (45 * 3 : ℕ) = 135 from rfl, ← hcard]
  refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight (fun _ => e)) ?_)
  intro v
  have hv : (Equiv.piCongrRight (fun _ : Fin 4 => e)) v = fun i => e (v i) := rfl
  rw [hv]
  refine and_congr (not_congr ?_) ?_
  · constructor
    · intro h
      subst h
      rfl
    · intro h
      funext i
      exact e.injective (congrFun h i)
  · rw [Fin.sum_univ_four, key, key, key, key, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
    exact Mo383627.cast_eq_zero_iff h2 _
