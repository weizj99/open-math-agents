import OMAStatements.S_mo_440002

-- Problem: When is $BG \rightarrow BH \rightarrow BK$ a principal fibration?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_440002.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_440002.main := by
  intro a t
  show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ 3 = 1 ∧
    (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 ∧
    Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * (Equiv.swap (0 : Fin 3) 1)⁻¹
      = (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ ∧
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹
  decide
