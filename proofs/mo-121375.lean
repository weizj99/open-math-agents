import OMAStatements.S_mo_121375

-- Problem: Exactness is often an open condition. How often?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_121375.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_121375.main := by
  intro R _ M _ _ d e hex hanti i v
  constructor
  · intro h
    have h1 : d i v.1 = 0 := congrArg Prod.fst h
    have h2 : e i v.1 + d i v.2 = 0 := congrArg Prod.snd h
    obtain ⟨w1, hw1⟩ := (hex i v.1).1 h1
    have h3 : d i (v.2 - e (i+1) w1) = 0 := by
      have h4 := hanti i w1
      rw [hw1] at h4
      rw [map_sub, sub_eq_zero]
      exact add_left_cancel (h2.trans h4.symm)
    obtain ⟨w2, hw2⟩ := (hex i _).1 h3
    refine ⟨(w1, w2), Prod.ext hw1 ?_⟩
    show e (i+1) w1 + d (i+1) w2 = v.2
    rw [hw2]
    abel
  · rintro ⟨w, rfl⟩
    have a : d i (d (i+1) w.1) = 0 := (hex i _).2 ⟨w.1, rfl⟩
    have b : d i (d (i+1) w.2) = 0 := (hex i _).2 ⟨w.2, rfl⟩
    refine Prod.ext a ?_
    show e i (d (i+1) w.1) + d i (e (i+1) w.1 + d (i+1) w.2) = 0
    rw [map_add, b, add_zero]
    exact hanti i w.1
