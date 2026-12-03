import OMAStatements.S_mo_431828

-- Problem: Special property of flat spaces
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_431828.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hκ ht
  have hκ0 : 0 < κ := lt_of_lt_of_le hε hκ
  have hpos : 0 < 1 + t * κ := by positivity
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => 1 + s * κ) κ t := by
      simpa using ((hasDerivAt_id t).mul_const κ).const_add 1
    have h2 := (hasDerivAt_const t κ).div h1 hpos.ne'
    have e : (0 * (1 + t * κ) - κ * κ) / (1 + t * κ) ^ 2 = -(κ / (1 + t * κ)) ^ 2 := by
      field_simp
      ring
    rw [e] at h2
    exact h2
  · have h3 : (t + 1 / ε)⁻¹ = ε / (1 + t * ε) := by
      field_simp
      ring
    have hpos2 : 0 < 1 + t * ε := by positivity
    rw [h3]
    show ε / (1 + t * ε) ≤ κ / (1 + t * κ)
    rw [div_le_div_iff₀ hpos2 hpos]
    nlinarith [mul_nonneg ht hε.le]
