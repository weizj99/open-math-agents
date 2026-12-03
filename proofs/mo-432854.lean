import OMAStatements.S_mo_432854

-- Problem: Filtration of Chow variety based on the dimension of the intersection of cycles
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_432854.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' h
    have h0 : a 0 = a' 0 := congrFun h 0
    have h1 : a 1 = a' 1 := congrFun h 1
    have h2 : a 2 = a' 2 := congrFun h 2
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro b b' h
    have h0 : b 0 = b' 0 := congrFun h 3
    have h1 : b 1 = b' 1 := congrFun h 4
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro a b h
    have h0 : a 0 = 0 := congrFun h 0
    have h1 : a 1 = 0 := congrFun h 1
    have h2 : a 2 = 0 := congrFun h 2
    have h3 : (0 : ℂ) = b 0 := congrFun h 3
    have h4 : (0 : ℂ) = b 1 := congrFun h 4
    constructor
    · funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · funext i
      fin_cases i
      · exact h3.symm
      · exact h4.symm
