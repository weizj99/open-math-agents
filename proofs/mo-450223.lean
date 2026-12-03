import OMAStatements.S_mo_450223

-- Problem: How many elliptic curves over a finite field have a square discriminant?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_450223.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTSmo450223

/-- A finite field with `q % 3 = 1` elements has a root of `X^2 + X + 1`. -/
theorem exists_cube_root {F : Type} [Field F] [Fintype F] (h : Fintype.card F % 3 = 1) :
    ∃ w : F, w ^ 2 + w + 1 = 0 := by
  classical
  have hcard : 3 ∣ Fintype.card Fˣ := by
    rw [Fintype.card_units]; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 3 hcard
  have hx3 : (x : F) ^ 3 = 1 := by
    have h3 : x ^ 3 = 1 := by
      have := pow_orderOf_eq_one x
      rwa [hx] at this
    have := congrArg Units.val h3
    simpa using this
  have hx1 : (x : F) ≠ 1 := by
    intro h1
    have h2 : x = 1 := Units.ext h1
    rw [h2, orderOf_one] at hx
    omega
  have hmul : ((x : F) - 1) * ((x : F) ^ 2 + x + 1) = 0 := by
    linear_combination hx3
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hx1
  · exact ⟨x, h0⟩

end LTSmo450223

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  obtain ⟨w, hw⟩ := LTSmo450223.exists_cube_root h
  refine ⟨12 * (2 * w + 1), ?_⟩
  linear_combination (-576) * hw
