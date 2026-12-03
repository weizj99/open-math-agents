import OMAStatements.S_mo_319896

-- Problem: Does the Hurwitz action of the braid group on rank-into-rank embeddings tend to increase the critical points?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_319896.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hsd n
  refine ⟨?_, ?_⟩
  · intro i h x
    funext j
    have f1 : i ≠ i + 1 + 1 := by omega
    have f2 : i + 1 + 1 ≠ i := by omega
    by_cases h0 : j.val = i
    · simp [OMA.S_mo_319896.s, h0, f1, f2]
      exact (hsd _ _ _).symm
    · by_cases h1 : j.val = i + 1
      · simp [OMA.S_mo_319896.s, h1, f1, f2]
      · by_cases h2 : j.val = i + 2
        · simp [OMA.S_mo_319896.s, h2, f1, f2]
        · simp [OMA.S_mo_319896.s, h0, h1, h2]
  · intro i j hi hj x hij
    funext k
    have e1 : i ≠ j := by omega
    have e2 : i ≠ j + 1 := by omega
    have e3 : i + 1 ≠ j := by omega
    have e4 : i + 1 ≠ j + 1 := by omega
    by_cases h0 : k.val = i
    · simp [OMA.S_mo_319896.s, h0, e1, e2, e3]
    · by_cases h1 : k.val = i + 1
      · simp [OMA.S_mo_319896.s, h1, e1, e2, e3]
      · by_cases h2 : k.val = j
        · simp [OMA.S_mo_319896.s, h2, e4, e1.symm, e2.symm, e3.symm, e4.symm]
        · by_cases h3 : k.val = j + 1
          · simp [OMA.S_mo_319896.s, h3, e4, e1.symm, e2.symm, e3.symm, e4.symm]
          · simp [OMA.S_mo_319896.s, h0, h1, h2, h3]
