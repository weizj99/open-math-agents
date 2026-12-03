import OMAStatements.S_mo_439793

-- Problem: Generating a random matrix with large spark (i.e., each $k$-tuple of columns is linearly independent)
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_439793.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo439793

/-- There are exactly three nonzero vectors in `(ZMod 2)^2`. -/
theorem card_nonzero : Fintype.card {v : Fin 2 → ZMod 2 // v ≠ 0} = 3 := by
  decide

end Mo439793

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  -- distinct columns are distinct vectors
  have hinj : Function.Injective (fun i : Fin 4 => A.col i) := by
    intro i j hij
    by_contra hne
    have h := (hA i j hne).injective
    have h01 : (0 : Fin 2) = 1 := h (by simpa using hij)
    exact absurd h01 (by decide)
  -- every column is nonzero
  have hne : ∀ i : Fin 4, A.col i ≠ 0 := by
    intro i
    have hi : i ≠ i + 1 := by fin_cases i <;> decide
    have h := (hA i (i + 1) hi).ne_zero 0
    simpa using h
  -- pigeonhole: four distinct nonzero vectors among three
  let f : Fin 4 → {v : Fin 2 → ZMod 2 // v ≠ 0} := fun i => ⟨A.col i, hne i⟩
  have hf : Function.Injective f := fun i j h => hinj (Subtype.ext_iff.mp h)
  have hle := Fintype.card_le_of_injective f hf
  rw [Mo439793.card_nonzero, Fintype.card_fin] at hle
  omega
