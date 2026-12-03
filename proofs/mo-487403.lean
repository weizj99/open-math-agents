import OMAStatements.S_mo_487403

-- Problem: Vanishing linear combination of cubed arctangents
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_487403.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  show 15 * Real.arctan 1 ^ 2 - 10 * Real.arctan 2 ^ 2 - 2 * Real.arctan 3 ^ 2 +
      3 * Real.arctan 7 ^ 2 = 0
  have h23 : Real.arctan 2 + Real.arctan 3 = Real.arctan (-1) + Real.pi := by
    have h := Real.arctan_add_eq_add_pi (x := 2) (y := 3) (by norm_num) (by norm_num)
    rw [h]
    norm_num
  have h22 : Real.arctan 2 + Real.arctan 2 = Real.arctan (-(4 / 3)) + Real.pi := by
    have h := Real.arctan_add_eq_add_pi (x := 2) (y := 2) (by norm_num) (by norm_num)
    rw [h]
    norm_num
  have h71 : Real.arctan 7 + Real.arctan 1 = Real.arctan (-(4 / 3)) + Real.pi := by
    have h := Real.arctan_add_eq_add_pi (x := 7) (y := 1) (by norm_num) (by norm_num)
    rw [h]
    norm_num
  rw [Real.arctan_neg, Real.arctan_one] at h23
  have h1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have h3 : Real.arctan 3 = 3 * Real.pi / 4 - Real.arctan 2 := by linarith
  have h7 : Real.arctan 7 = 2 * Real.arctan 2 - Real.pi / 4 := by linarith
  rw [h3, h7, h1]
  ring
