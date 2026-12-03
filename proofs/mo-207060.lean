import OMAStatements.S_mo_207060

-- Problem: Kinematics of rolling knots
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_207060.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq hp hq
  have h : crossProduct ω (p - q) = 0 := by
    rw [map_sub]
    have e1 : crossProduct ω p = -v := eq_neg_of_add_eq_zero_right hp
    have e2 : crossProduct ω q = -v := eq_neg_of_add_eq_zero_right hq
    rw [e1, e2, sub_self]
  refine ⟨h, ?_⟩
  rw [← crossProduct_ne_zero_iff_linearIndependent]
  simp [h]
