import OMAStatements.S_mo_324303

-- Problem: Transitivity of Diff on the space of embeddings of balls
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_324303.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  intro E w
  have hw : ‖w‖ = 1 / 2 := by
    simp only [w]
    rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    calc ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le _ _
      _ < 1 := by rw [hw]; linarith
  · intro y
    exact (hasFDerivAt_id y).add_const w
  · rintro ⟨φ, h1, h2⟩
    have h0 : ‖(0 : E)‖ < 1 / 4 := by rw [norm_zero]; norm_num
    have a := h1 0 h0
    have b := h2 0 h0
    rw [a, zero_add] at b
    have hz : ‖w‖ = 0 := by rw [← b, norm_zero]
    rw [hw] at hz
    norm_num at hz
