import OMAStatements.S_mo_150708

-- Problem: Quartic surfaces with separate tritangents
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_150708.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  constructor
  · intro z
    have h : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      funext w
      rw [(hasDerivAt_pow 4 w).deriv]
      norm_num
    have h2 : deriv (fun w : ℂ => 4 * w ^ 3) z = 4 * (((3:ℕ):ℂ) * z ^ (3-1)) :=
      ((hasDerivAt_pow 3 z).const_mul 4).deriv
    rw [h, h2]
    norm_num
    ring
  · intro x
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_const]
    simp
