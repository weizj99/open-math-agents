import OMAStatements.S_mo_86981

-- Problem: measuring $n\ 2$-planes in $\mathbb{R}^{2n}$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_86981.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace PlaneWedge

theorem det_cast_abs {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix m m ℤ) (hU : IsUnit U.det) :
    |(U.map (Int.castRingHom ℝ)).det| = 1 := by
  have h : (U.map (Int.castRingHom ℝ)).det = ((U.det : ℤ) : ℝ) := by
    have := (Int.castRingHom ℝ).map_det U
    simpa using this.symm
  rw [h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

end PlaneWedge

theorem OMA.solution : type_of% @OMA.S_mo_86981.main := by
  intro n V
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_eq_zero, Matrix.linearIndependent_cols_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  · intro C
    rw [Matrix.det_mul, Matrix.det_blockDiagonal, abs_mul, Finset.abs_prod]
  · intro U hU
    rw [Matrix.det_mul, abs_mul, PlaneWedge.det_cast_abs U hU, one_mul]
