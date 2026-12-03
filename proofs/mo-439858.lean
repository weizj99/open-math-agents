import OMAStatements.S_mo_439858

-- Problem: Algebraic dependence of the elliptic functions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_439858.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := by
  intro n D e f P hP hz
  refine ⟨MvPolynomial.rename (e : Fin 2 → Fin n) P, ?_, ?_⟩
  · intro h
    apply hP
    apply MvPolynomial.rename_injective (e : Fin 2 → Fin n) e.injective
    rw [h, map_zero]
  · intro z
    rw [MvPolynomial.eval_rename]
    exact hz z
