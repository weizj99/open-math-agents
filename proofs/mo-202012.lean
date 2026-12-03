import OMAStatements.S_mo_202012

-- Problem: Constants for Rosser's Sieve
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_202012.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e : (Real.log 3 / Real.log 2) * (1 + K / Real.log 2)
      = Real.log 3 * (Real.log 2 + K) / (Real.log 2) ^ 2 := by
    field_simp
  rw [e, lt_div_iff₀ (by positivity)] at h
  rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]
  nlinarith [h]
