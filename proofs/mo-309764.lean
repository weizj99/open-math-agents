import OMAStatements.S_mo_309764

-- Problem: Sobolev extension with boundary condition
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_309764.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨by norm_num [v], by norm_num [v], ?_, ?_⟩
  · intro x hx
    simp only [v]
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  · intro x y
    simp only [v]
    rw [Real.dist_eq, Real.dist_eq]
    have h := abs_abs_sub_abs_le_abs_sub (y-1) (x-1)
    have e1 : 1 - |x-1| - (1 - |y-1|) = |y-1| - |x-1| := by ring
    have e2 : y - 1 - (x - 1) = -(x - y) := by ring
    rw [e1]
    rw [e2, abs_neg] at h
    exact h
