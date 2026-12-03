import OMAStatements.S_mo_429871

-- Problem: Robust (=error-correcting) configurations in Conway's Game of Life
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_429871.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LifeSmallConfig

open OMA.S_mo_429871

/-- The live neighbours of `x` are cells of `C` other than `x`. -/
theorem liveNeighbours_le_card_erase (C : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    liveNeighbours C x ≤ (C.erase x).card := by
  unfold liveNeighbours
  apply Finset.card_le_card
  intro y hy
  rw [Finset.mem_filter] at hy
  exact Finset.mem_erase.mpr ⟨hy.2.1, hy.1⟩

end LifeSmallConfig

theorem OMA.solution : type_of% @OMA.S_mo_429871.main := by
  intro C hC x h
  have hn := LifeSmallConfig.liveNeighbours_le_card_erase C x
  rcases h with ⟨hx, h⟩ | ⟨hx, h⟩
  · rw [Finset.card_erase_of_mem hx] at hn
    omega
  · have hle := Finset.card_erase_le (s := C) (a := x)
    omega
