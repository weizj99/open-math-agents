import OMAStatements.S_oeis_a397307

-- Problem: A397307: Number of primes of the form n - 2^k, where k >= 1.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a397307.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

namespace A397307Proof

open OMA.S_oeis_a397307

theorem mem_exponents (n k : ℕ) :
    k ∈ exponents n ↔ k < n + 1 ∧ 1 ≤ k ∧ (n - 2 ^ k).Prime := by
  simp only [exponents, Finset.mem_filter, Finset.mem_range]

theorem mem_primeRepresentations (n p : ℕ) :
    p ∈ primeRepresentations n ↔
      p < n + 1 ∧ p.Prime ∧ ∃ k, k < n + 1 ∧ 1 ≤ k ∧ p + 2 ^ k = n := by
  simp only [primeRepresentations, Finset.mem_filter, Finset.mem_range]

end A397307Proof

open OMA.S_oeis_a397307 A397307Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := by
  intro n _
  unfold OMA.S_oeis_a397307.a
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    rw [mem_exponents] at hk
    rw [mem_primeRepresentations]
    obtain ⟨hk1, hk2, hp⟩ := hk
    have h2 := hp.two_le
    have hpos := Nat.two_pow_pos k
    exact ⟨by omega, hp, k, hk1, hk2, by omega⟩
  · intro k1 h1 k2 h2 h
    rw [mem_exponents] at h1 h2
    have e1 := h1.2.2.two_le
    have e2 := h2.2.2.two_le
    have hpos1 := Nat.two_pow_pos k1
    have hpos2 := Nat.two_pow_pos k2
    have h3 : 2 ^ k1 = 2 ^ k2 := by omega
    exact Nat.pow_right_injective (le_refl 2) h3
  · intro p hp
    rw [mem_primeRepresentations] at hp
    obtain ⟨_, hpp, k, hk, hk1, hkn⟩ := hp
    have hpos := Nat.two_pow_pos k
    have hsub : n - 2 ^ k = p := by omega
    refine ⟨k, ?_, hsub⟩
    rw [mem_exponents]
    exact ⟨hk, hk1, by rw [hsub]; exact hpp⟩
