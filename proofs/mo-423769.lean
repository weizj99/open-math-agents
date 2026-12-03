import OMAStatements.S_mo_423769

-- Problem: The adjoint of the Cesaro operator on $H^p$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_423769.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_423769.main := by
  intro n b c
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring
