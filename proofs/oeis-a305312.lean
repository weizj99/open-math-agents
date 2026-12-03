import OMAStatements.S_oeis_a305312

-- Problem: A305312: Discriminant a(n) of the indefinite binary quadratic Markoff form m(n)*F_{m(n)}(x, y) with m(n) = A002559(n), for n >= 1.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a305312.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a305312.main := by
  intro x y m _ _ _ h
  simp only [OMA.S_oeis_a305312.form, OMA.S_oeis_a305312.disc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h
  · linear_combination h
  · ring
  · ring
  · intro u v huv
    linear_combination (-4 : ℤ) * huv
