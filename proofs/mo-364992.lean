import OMAStatements.S_mo_364992

-- Problem: Two closed lagrangians embedded in $\mathbb{R}^{2n}$ can be shifted and perturbed to intersect at two points
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_364992.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d^2/4 := by nlinarith
  have hs : 0 < Real.sqrt (1-d^2/4) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (1-d^2/4) ^ 2 = 1 - d^2/4 := Real.sq_sqrt hpos.le
  refine ⟨hs, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have hx : x = d/2 := by
      have h3 : d * (d - 2*x) = 0 := by linear_combination h2 - h1
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · linarith
    refine ⟨hx, ?_⟩
    have h4 : y ^ 2 = Real.sqrt (1-d^2/4) ^ 2 := by
      rw [hsq]
      rw [hx] at h1
      linarith
    exact eq_or_eq_neg_of_sq_eq_sq _ _ h4
  · rintro ⟨hx, hy | hy⟩
    · rw [hx, hy]
      constructor
      · linear_combination hsq
      · linear_combination hsq
    · rw [hx, hy]
      constructor
      · linear_combination hsq
      · linear_combination hsq
