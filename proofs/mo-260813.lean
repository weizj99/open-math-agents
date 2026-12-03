import OMAStatements.S_mo_260813

-- Problem: Occurrence of simultaneous small remainders?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_260813.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

namespace SmallRemainders

/-- Exhaustive check over the nonzero residues modulo 1213. -/
theorem no_small_pair :
    ∀ m < 1213, 1 ≤ m →
      ¬ (245 * (245 * m % 1213) ≤ 1213 ∧ 245 * (1188 * m % 1213) ≤ 1213) := by
  decide +kernel

end SmallRemainders

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, h1, h2, h3, h4⟩
  exact SmallRemainders.no_small_pair m h2 h1 ⟨h3, h4⟩
