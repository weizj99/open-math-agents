import OMAStatements.S_mo_103196

-- Problem: mo-103196
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_103196.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial OMA.S_mo_103196

namespace MO103196

theorem weight_monomial_sum (s : Finset ℕ) (p : (ZMod 2)[X])
    (hp : p = ∑ k ∈ s, X ^ k) : weight p = s.card := by
  have hs : p.support = s := by
    ext i
    by_cases hi : i ∈ s <;>
      simp [hp, mem_support_iff, finsetSum_coeff, coeff_X_pow, hi]
  exact congrArg Finset.card hs

theorem two_zero : (2 : (ZMod 2)[X]) = 0 :=
  CharP.cast_eq_zero ((ZMod 2)[X]) 2

theorem f_product (N : ℕ) :
    f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
  rw [f, pow_succ X N]
  linear_combination (X ^ 3 + X ^ 2 + X) * two_zero

theorem g_product (N : ℕ) :
    g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
  rw [g, pow_succ X N]
  linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * two_zero

theorem f_weight (N : ℕ) (hN : 6 ≤ N) : weight (f N) = 5 := by
  have fresh : N ∉ ({3, 2, 1, 0} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    _ = ({N, 3, 2, 1, 0} : Finset ℕ).card := by
      apply weight_monomial_sum
      simp [f, Finset.sum_insert, fresh, add_assoc]
    _ = 5 := by simp [Finset.card_insert_of_notMem, fresh]

theorem g_weight (N : ℕ) (hN : 6 ≤ N) : weight (g N) = 6 := by
  have fresh : N ∉ ({4, 3, 2, 1, 0} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    _ = ({N, 4, 3, 2, 1, 0} : Finset ℕ).card := by
      apply weight_monomial_sum
      simp [g, Finset.sum_insert, fresh, add_assoc]
    _ = 6 := by simp [Finset.card_insert_of_notMem, fresh]

theorem four_weight (N k : ℕ) (hk : 0 < k) (hN : k < N) :
    weight (X ^ (N + 1) + X ^ N + X ^ k + 1) = 4 := by
  have h₀ : k ≠ 0 := by omega
  have h₁ : N ∉ ({k, 0} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h₂ : N + 1 ∉ ({N, k, 0} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    _ = ({N + 1, N, k, 0} : Finset ℕ).card := by
      apply weight_monomial_sum
      simp [Finset.sum_insert, h₀, h₁, h₂, add_assoc]
    _ = 4 := by simp [Finset.card_insert_of_notMem, h₀, h₁, h₂]

end MO103196

open MO103196

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  constructor
  · intro h
    simpa using congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
  · rw [f_product, g_product, four_weight N 4 (by decide) (by omega),
      four_weight N 5 (by decide) (by omega), f_weight N hN, g_weight N hN]
    decide
