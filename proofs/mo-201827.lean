import OMAStatements.S_mo_201827

-- Problem: Polytopes whose intersections have few vertices
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_201827.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  constructor
  · rintro ⟨h1, h2⟩
    rcases abs_cases (x - t / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases x with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (x - t) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
  · intro h1
    constructor <;>
    rcases abs_cases (x - t / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rcases abs_cases x with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (x - t) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
