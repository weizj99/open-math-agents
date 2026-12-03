import OMAStatements.S_mo_376719

-- Problem: A tri-grading on the de Rham complex of a Lie group?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_376719.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_376719 in
theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have hb : bracket E F = H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bracket, E, F, H]
  refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [eta, bracket, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
