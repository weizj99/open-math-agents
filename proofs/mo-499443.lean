import OMAStatements.S_mo_499443

-- Problem: A natural metric on commutative rings
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_499443.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace NilpotencyMetric

open OMA.S_mo_499443

variable {R : Type} [CommRing R]

/-- The nilpotency degree is at most `k` exactly when the `k`-th power vanishes. -/
theorem deg_le_iff (r : R) (k : ℕ) : deg r ≤ (k : ℕ∞) ↔ r ^ k = 0 := by
  unfold deg
  by_cases h : IsNilpotent r
  · rw [if_pos h, Nat.cast_le]
    constructor
    · intro hle
      exact pow_eq_zero_of_le hle (pow_nilpotencyClass h)
    · intro hk
      exact Nat.sInf_le hk
  · rw [if_neg h]
    constructor
    · intro hle
      exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top k)
    · intro hk
      exact absurd ⟨k, hk⟩ h

theorem le_of_forall_nat {a b : ℕ∞} (h : ∀ k : ℕ, b ≤ k → a ≤ k) : a ≤ b := by
  induction b using ENat.recTopCoe with
  | top => exact le_top
  | coe n => exact h n le_rfl

theorem neg_pow_zero {r : R} {k : ℕ} (h : r ^ k = 0) : (-r) ^ k = 0 := by
  rw [neg_pow, h, mul_zero]

theorem deg_neg_le (r : R) : deg (-r) ≤ deg r := by
  apply le_of_forall_nat
  intro k hk
  rw [deg_le_iff] at hk ⊢
  exact neg_pow_zero hk

theorem deg_neg (r : R) : deg (-r) = deg r := by
  apply le_antisymm (deg_neg_le r)
  have := deg_neg_le (-r)
  rwa [neg_neg] at this

theorem de_eq_zero_iff (x y : R) : de x y = 0 ↔ x = y := by
  unfold de
  rw [tsub_eq_zero_iff_le]
  have h := deg_le_iff (x - y) 1
  rw [Nat.cast_one] at h
  rw [h, pow_one, sub_eq_zero]

theorem de_comm (x y : R) : de x y = de y x := by
  unfold de
  rw [← deg_neg (x - y), neg_sub]

theorem de_le_of_pow {x y : R} {k : ℕ} (h : (x - y) ^ (k + 1) = 0) : de x y ≤ (k : ℕ∞) := by
  unfold de
  rw [tsub_le_iff_right]
  have := (deg_le_iff (x - y) (k + 1)).mpr h
  rwa [Nat.cast_add, Nat.cast_one] at this

theorem de_triangle (x y z : R) : de x z ≤ de x y + de y z := by
  rcases hm : deg (x - y) with _ | m
  · have : de x y = ⊤ := by
      unfold de; rw [hm]; rfl
    rw [this, top_add]; exact le_top
  rcases hn : deg (y - z) with _ | n
  · have : de y z = ⊤ := by
      unfold de; rw [hn]; rfl
    rw [this, add_top]; exact le_top
  have ha : (x - y) ^ m = 0 := (deg_le_iff _ _).mp (le_of_eq hm)
  have hb : (y - z) ^ n = 0 := (deg_le_iff _ _).mp (le_of_eq hn)
  have hxz : x - z = (x - y) + (y - z) := by ring
  have key : ∀ k : ℕ, m + n ≤ k + 1 → (x - z) ^ k = 0 := by
    intro k hk
    rw [hxz]
    exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero ha hb hk
  have hxy : de x y = ((m - 1 : ℕ) : ℕ∞) := by
    unfold de; rw [hm]; rfl
  have hyz : de y z = ((n - 1 : ℕ) : ℕ∞) := by
    unfold de; rw [hn]; rfl
  rw [hxy, hyz, ← Nat.cast_add]
  apply de_le_of_pow
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0
    have h1 : (1 : R) = 0 := by simpa using ha
    calc (x - z) ^ (0 - 1 + (n - 1) + 1) = (x - z) ^ (0 - 1 + (n - 1) + 1) * 1 := by rw [mul_one]
      _ = 0 := by rw [h1, mul_zero]
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · subst h0
    have h1 : (1 : R) = 0 := by simpa using hb
    calc (x - z) ^ (m - 1 + (0 - 1) + 1) = (x - z) ^ (m - 1 + (0 - 1) + 1) * 1 := by rw [mul_one]
      _ = 0 := by rw [h1, mul_zero]
  apply key
  omega

end NilpotencyMetric

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  exact ⟨NilpotencyMetric.de_eq_zero_iff, NilpotencyMetric.de_comm, NilpotencyMetric.de_triangle⟩
