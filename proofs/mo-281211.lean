import OMAStatements.S_mo_281211

-- Problem: Singular hypersurface containing subvariety of the same degree
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_281211.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo281211Sol
open MvPolynomial OMA.S_mo_281211

noncomputable def F : MvPolynomial (Fin 4) ℂ := X 0 ^ 2 * X 3 - X 1 ^ 3

def a : Fin 4 → ℕ := ![0, 1, 2, 3]

theorem F_hom : F.IsHomogeneous 3 := by
  have h1 : (X 0 ^ 2 * X 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 3 :=
    ((isHomogeneous_X ℂ (0 : Fin 4)).pow 2).mul (isHomogeneous_X ℂ (3 : Fin 4))
  have h2 : (X 1 ^ 3 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 3 :=
    (isHomogeneous_X ℂ (1 : Fin 4)).pow 3
  exact h1.sub h2

theorem weights_eq (n : ℕ) : weights a n = Finset.range (3 * n + 1) := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    ext m
    simp only [weights, ih, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, i, rfl⟩
      fin_cases i <;> simp [a] <;> omega
    · intro hm
      have hc : m < 3 * n + 1 ∨ m = 3 * n + 1 ∨ m = 3 * n + 2 ∨ m = 3 * n + 3 := by omega
      rcases hc with h | h | h | h
      · exact ⟨m, h, 0, by simp [a]⟩
      · exact ⟨3 * n, by omega, 1, by simp [a]; omega⟩
      · exact ⟨3 * n, by omega, 2, by simp [a]; omega⟩
      · exact ⟨3 * n, by omega, 3, by simp [a]; omega⟩

theorem lin_indep (c : Fin 4 → ℂ) (h : ∀ t, ∑ i, c i * pt a t i = 0) : c = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  have h2 := h 2
  simp [pt, a, Fin.sum_univ_four] at h0 h1 hm h2
  have e0 : c 0 = 0 := h0
  have e2 : c 2 = 0 := by linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * hm - h0
  have e3 : c 3 = 0 := by
    linear_combination (1/6 : ℂ) * h2 - (1/6 : ℂ) * h1 + (1/6 : ℂ) * hm - (1/6 : ℂ) * h0 - (2/3 : ℂ) * e2
  have e1 : c 1 = 0 := by linear_combination h1 - e0 - e2 - e3
  funext i
  fin_cases i <;> simpa
end Mo281211Sol

open MvPolynomial OMA.S_mo_281211 Mo281211Sol in
theorem OMA.solution : type_of% @OMA.S_mo_281211.main := by
  refine ⟨3, F, fun x _ => x ^ 3, a, by norm_num, F_hom, ?_, ?_, ?_, rfl, ?_, ?_, lin_indep⟩
  · intro x y z
    simp [F]
  · exact ⟨![0, 1, 0, 0], rfl, by simp [F]⟩
  · refine ⟨![0, 0, 1, 0], ?_, by simp [F], ?_⟩
    · intro h
      have := congrFun h 2
      simp at this
    · intro i
      fin_cases i <;> simp [F]
  · intro t
    simp [F, pt, a]
  · intro n
    rw [weights_eq, Finset.card_range]
