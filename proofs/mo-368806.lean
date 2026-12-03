import OMAStatements.S_mo_368806

-- Problem: Probability of a given string being a substring of another string
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_368806.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Aux368806
open Finset OMA.S_mo_368806

theorem key {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ) (n l : ℕ) (w : Fin l → A) :
    (∑ x ∈ univ.filter (fun x : Fin n → A =>
        ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
        ∏ j, p (x j)) =
      ∑ S ∈ (starts n l).powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a := by
  set E : ℕ → Finset (Fin n → A) := fun k =>
    univ.filter (fun x => ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i) with hE
  have h1 : univ.filter (fun x : Fin n → A =>
      ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i)
      = (starts n l).biUnion E := by
    ext x; simp [hE]
  rw [h1, Finset.inclusion_exclusion_sum_biUnion]
  rw [← Finset.sum_coe_sort ((starts n l).powerset.filter (·.Nonempty))
    (fun S => (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a)]
  apply Finset.sum_congr rfl
  rintro ⟨S, hS⟩ _
  have h2 : S.inf' (mem_filter.1 hS).2 E = Fintype.piFinset (allowed w S) := by
    ext x
    simp only [Finset.mem_inf', hE, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, allowed]
    exact ⟨fun h j k hk i hij => h k hk j i hij, fun h k hk j i hij => h j k hk i hij⟩
  simp only [h2]
  rw [Finset.prod_univ_sum, zsmul_eq_mul]
  push_cast
  rfl

end Aux368806

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := by
  intro A _ _ p _ _ n l w
  exact Aux368806.key p n l w
