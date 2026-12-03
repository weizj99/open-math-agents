import OMAStatements.S_mo_362150

-- Problem: Euclidean volume of symmetric matrices in operator norm
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_362150.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  constructor
  · have h : {x : ℝ | |x| ≤ 1} = Set.Icc (-1) 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
    rw [h, Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num]
    simp
  · have h : {x : ℝ | |2 * x| ≤ 1} = Set.Icc (-1 / 2) (1 / 2) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [h, Real.volume_Icc, show (1 : ℝ) / 2 - -1 / 2 = 1 by norm_num]
    simp
