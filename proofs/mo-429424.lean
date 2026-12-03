import OMAStatements.S_mo_429424

-- Problem: What algebraic varieties arise as intersections of finitely many cluster charts?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_429424.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  intro S T
  refine ⟨
    { toFun := fun p => ⟨(p.val.1, p.val.1 * p.val.2 + 1), p.2.1, p.2.2.2, ?_⟩
      invFun := fun q => ⟨(q.val.1, (q.val.2 - 1) / q.val.1), q.2.1, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }, fun p => rfl⟩
  · intro h
    have h0 : p.val.1 * p.val.2 = 0 := by linear_combination h
    exact mul_ne_zero p.2.1 p.2.2.1 h0
  · exact div_ne_zero (sub_ne_zero.mpr q.2.2.2) q.2.1
  · have hq := q.2.1
    have h : q.val.1 * ((q.val.2 - 1) / q.val.1) + 1 = q.val.2 := by
      field_simp
      ring
    simp only [h]
    exact q.2.2.1
  · intro p
    apply Subtype.ext
    have hp := p.2.1
    apply Prod.ext
    · rfl
    · show (p.val.1 * p.val.2 + 1 - 1) / p.val.1 = p.val.2
      field_simp
      ring
  · intro q
    apply Subtype.ext
    have hq := q.2.1
    apply Prod.ext
    · rfl
    · show q.val.1 * ((q.val.2 - 1) / q.val.1) + 1 = q.val.2
      field_simp
      ring
