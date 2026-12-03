import OMAStatements.S_mo_439826

-- Problem: K3 surfaces with no −2 curves
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_439826.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  constructor
  · intro v h1 h3 h
    rw [h1, h3] at h
    have h' : 4 * (v 0 * v 0 - v 2 * v 2) = -2 := by linear_combination h
    generalize v 0 * v 0 - v 2 * v 2 = k at h'
    omega
  · intro m hm v h1 h3
    constructor
    · apply mul_left_cancel₀ hm
      rw [h1]
      ring
    · apply mul_left_cancel₀ hm
      rw [h3]
      ring
