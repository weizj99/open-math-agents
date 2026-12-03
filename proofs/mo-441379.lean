import OMAStatements.S_mo_441379

-- Problem: Multidimensional van der Waerden, bounds for squares
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_441379.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Combinatorics.HalesJewett

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  obtain ⟨a, ha, b, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) C
  obtain ⟨x, y⟩ := b
  have h00 : C (x, y) = c := by
    have := h (0, 0) (by simp)
    simpa [add_comm] using this
  have h10 : C (x + a, y) = c := by
    have := h (1, 0) (by simp)
    simpa [add_comm] using this
  have h01 : C (x, y + a) = c := by
    have := h (0, 1) (by simp)
    simpa [add_comm] using this
  have h11 : C (x + a, y + a) = c := by
    have := h (1, 1) (by simp)
    simpa [add_comm] using this
  exact ⟨x, y, a, ha, by rw [h00, h10], by rw [h00, h01], by rw [h00, h11]⟩
