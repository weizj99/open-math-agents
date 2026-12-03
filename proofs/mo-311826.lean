import OMAStatements.S_mo_311826

-- Problem: Comparing the cohomology rings of two central extensions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_311826.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f hf g
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [mul_one] at h
    omega
  have hp : ∀ n : ℕ, f (g ^ n) = (n : ℤ) * f g := by
    intro n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hf, ih]
      push_cast
      ring
  have h := hp (orderOf g)
  rw [pow_orderOf_eq_one, h1] at h
  have hpos : 0 < orderOf g := orderOf_pos g
  rcases mul_eq_zero.mp h.symm with h0 | h0
  · omega
  · exact h0
