import OMAStatements.S_mo_410392

-- Problem: Inserting points into a polygon
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_410392.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo410392

theorem floor_bound : Int.floor (((1 : ℝ) + 4 * 1) / (Real.pi * 1 ^ 2)) + 1 < 4 := by
  have hpi := Real.pi_gt_three
  have h : Int.floor (((1 : ℝ) + 4 * 1) / (Real.pi * 1 ^ 2)) < 3 := by
    rw [Int.floor_lt, div_lt_iff₀ (by positivity)]
    push_cast
    nlinarith
  omega

end Mo410392

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0, 0), (1, 0), (0, 1), (1, 1)], ?_, ?_, Mo410392.floor_bound⟩
  · intro k
    fin_cases k <;> norm_num
  · intro k l h
    fin_cases k <;> fin_cases l <;>
      first
        | exact absurd rfl h
        | (rw [Real.le_sqrt' one_pos]; norm_num)
