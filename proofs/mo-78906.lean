import OMAStatements.S_mo_78906

-- Problem: How many ways to partition $n=a.b$ into $a$ equal sized parts with equal sums?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_78906.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo78906

open OMA.S_mo_78906 MvPolynomial

lemma bd_none {n : ℕ} (B : Finset (Fin n)) : blockDegree B none = 1 := by
  simp [blockDegree, Finsupp.finsetSum_apply]

lemma bd_some {n : ℕ} (B : Finset (Fin n)) (j : Fin n) :
    blockDegree B (some j) = if j ∈ B then 1 else 0 := by
  simp [blockDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma td_none (a n : ℕ) : targetDegree a n none = a := by
  simp [targetDegree, Finsupp.finsetSum_apply]

lemma td_some (a n : ℕ) (j : Fin n) : targetDegree a n (some j) = 1 := by
  simp [targetDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma key {n : ℕ} (a : ℕ) (P : Finset (Finset (Fin n))) :
    (∑ B ∈ P, blockDegree B = targetDegree a n) ↔
      (P.card = a ∧ ∀ i, (P.filter (fun B => i ∈ B)).card = 1) := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have h1 := DFunLike.congr_fun h none
      simpa [Finsupp.finsetSum_apply, bd_none, td_none] using h1
    · have h1 := DFunLike.congr_fun h (some i)
      simpa [Finsupp.finsetSum_apply, bd_some, td_some] using h1
  · rintro ⟨h1, h2⟩
    ext o
    cases o with
    | none => simp [Finsupp.finsetSum_apply, bd_none, td_none, h1]
    | some i =>
      have := h2 i
      simpa [Finsupp.finsetSum_apply, bd_some, td_some] using this

end Mo78906

theorem OMA.solution : type_of% @OMA.S_mo_78906.main := by
  intro a b _ _
  unfold OMA.S_mo_78906.generatingPolynomial OMA.S_mo_78906.partitions
  rw [Finset.prod_one_add]
  simp_rw [← MvPolynomial.monomial_sum_one]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  apply Finset.filter_congr
  intro P _
  exact Mo78906.key a P
