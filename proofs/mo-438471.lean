import OMAStatements.S_mo_438471

-- Problem: The homotopy type of the space of symplectic structures of $\mathbb R^{2n}$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_438471.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · intro A hA
    have h00 : A 0 0 = -A 0 0 := congrFun (congrFun hA 0) 0
    have h01 : A 1 0 = -A 0 1 := congrFun (congrFun hA 0) 1
    have h11 : A 1 1 = -A 1 1 := congrFun (congrFun hA 1) 1
    have a00 : A 0 0 = 0 := by linarith
    have a11 : A 1 1 = 0 := by linarith
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_438471.J, a00, a11, h01]
    · rw [Matrix.det_fin_two, a00, a11, h01]
      ring
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_setOf_eq]
    constructor
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt h
    · intro h
      rcases lt_or_gt_of_ne h with h | h
      · exact Or.inr h
      · exact Or.inl h
