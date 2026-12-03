import OMAStatements.S_mo_383427

-- Problem: Weighted translation semigroup
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_383427.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_383427.main := by
  intro f f' hf t x u
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    have h := (hasDerivAt_neg t).exp
    rw [mul_neg_one] at h
    exact h
  have h1 : HasDerivAt (fun s : ℝ => (1 + x) * Real.exp (-s) - 1)
      ((1 + x) * (-Real.exp (-t))) t := (hE.const_mul (1 + x)).sub_const 1
  have h2 : HasDerivAt (fun s : ℝ => f ((1 + x) * Real.exp (-s) - 1))
      (f' ((1 + x) * Real.exp (-t) - 1) * ((1 + x) * (-Real.exp (-t)))) t :=
    (hf ((1 + x) * Real.exp (-t) - 1)).comp t h1
  have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s) * f ((1 + x) * Real.exp (-s) - 1))
      (-Real.exp (-t) * f ((1 + x) * Real.exp (-t) - 1) +
        Real.exp (-t) * (f' ((1 + x) * Real.exp (-t) - 1) * ((1 + x) * (-Real.exp (-t))))) t :=
    hE.mul h2
  have g0 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have g1 : HasDerivAt (fun y : ℝ => (1 + y) * Real.exp (-t) - 1) (1 * Real.exp (-t)) x :=
    (g0.mul_const (Real.exp (-t))).sub_const 1
  have g2 : HasDerivAt (fun y : ℝ => f ((1 + y) * Real.exp (-t) - 1))
      (f' ((1 + x) * Real.exp (-t) - 1) * (1 * Real.exp (-t))) x :=
    (hf ((1 + x) * Real.exp (-t) - 1)).comp x g1
  have g3 : HasDerivAt (fun y : ℝ => (1 + y) * (Real.exp (-t) * f ((1 + y) * Real.exp (-t) - 1)))
      (1 * (Real.exp (-t) * f ((1 + x) * Real.exp (-t) - 1)) +
        (1 + x) * (Real.exp (-t) * (f' ((1 + x) * Real.exp (-t) - 1) * (1 * Real.exp (-t))))) x :=
    g0.mul (g2.const_mul (Real.exp (-t)))
  exact ⟨_, _, h3, g3, by ring⟩
