import OMAStatements.S_mo_306313

-- Problem: Restriction of $\mathcal{T}_{X / R}$ to the special fiber
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_306313.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306313.main) := by
  intro h
  obtain ⟨s, A, B, hs, h1, ⟨C, hC⟩, ⟨D, hD⟩⟩ :=
    h OMA.S_mo_306313.x 0 ⟨1, by ring⟩
  have hA : A = s * OMA.S_mo_306313.x
      + OMA.S_mo_306313.x * OMA.S_mo_306313.y * C := by
    linear_combination hC
  have hB : B = OMA.S_mo_306313.x * OMA.S_mo_306313.y * D := by
    linear_combination hD
  have h2 : OMA.S_mo_306313.x * OMA.S_mo_306313.y
      * (s + OMA.S_mo_306313.y * C + OMA.S_mo_306313.x * D) = 0 := by
    rw [hA, hB] at h1
    linear_combination h1
  have hxy : OMA.S_mo_306313.x * OMA.S_mo_306313.y ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
  have h0 := (mul_eq_zero.mp h2).resolve_left hxy
  apply hs
  have h3 := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) h0
  simpa using h3
