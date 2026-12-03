import OMAStatements.S_mo_83482

-- Problem: Conditioning on the current value of a stochastic process
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_83482.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  constructor
  · intro t ht
    simpa using ht.ne
  · intro z h0 hpos δ hδ
    refine ⟨δ / 2, by linarith, by linarith, ?_⟩
    rw [hpos (δ / 2) (by linarith) true, h0 true]
    norm_num
