import OMAStatements.S_mo_311890

-- Problem: Analytic continuation of an NLS soliton
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_311890.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace SechSoliton

open Filter Topology

theorem hasDerivAt_sech (x : ℝ) :
    HasDerivAt OMA.S_mo_311890.Q (-Real.sinh x / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  exact h

theorem deriv_sech : deriv OMA.S_mo_311890.Q = fun x => -Real.sinh x / Real.cosh x ^ 2 :=
  funext fun x => (hasDerivAt_sech x).deriv

theorem hasDerivAt_deriv_sech (x : ℝ) :
    HasDerivAt (fun y => -Real.sinh y / Real.cosh y ^ 2)
      ((-Real.cosh x * Real.cosh x ^ 2 - -Real.sinh x * (2 * Real.cosh x ^ 1 * Real.sinh x))
        / (Real.cosh x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun y => -Real.sinh y) (-Real.cosh x) x := (Real.hasDerivAt_sinh x).neg
  have h2 : HasDerivAt (fun y => Real.cosh y ^ 2) (2 * Real.cosh x ^ 1 * Real.sinh x) x := by
    have h := (Real.hasDerivAt_cosh x).mul (Real.hasDerivAt_cosh x)
    have e : (fun y => Real.cosh y ^ 2) = fun y => Real.cosh y * Real.cosh y := by
      funext y
      ring
    rw [e]
    have e2 : 2 * Real.cosh x ^ 1 * Real.sinh x
        = Real.sinh x * Real.cosh x + Real.cosh x * Real.sinh x := by
      ring
    rw [e2]
    exact h
  exact h1.div h2 (pow_ne_zero 2 (Real.cosh_pos x).ne')

theorem cosh_ge (x : ℝ) : (x + 1) / 2 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have h1 := Real.add_one_le_exp x
  have h2 := Real.exp_pos (-x)
  linarith

theorem tendsto_cosh : Tendsto Real.cosh atTop atTop := by
  refine tendsto_atTop_mono cosh_ge ?_
  exact (tendsto_atTop_add_const_right atTop 1 tendsto_id).atTop_div_const (by norm_num)

end SechSoliton

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_cosh.inv (fun x => (Real.cosh_pos x).ne')
  · intro x
    rw [SechSoliton.deriv_sech, (SechSoliton.hasDerivAt_deriv_sech x).deriv]
    have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hs : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := Real.cosh_sq x
    have hs' : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by linarith
    simp only [OMA.S_mo_311890.Q]
    field_simp
    ring_nf
    rw [hs']
    ring
  · rw [SechSoliton.deriv_sech]
    simp
  · intro x
    exact inv_pos.mpr (Real.cosh_pos x)
  · exact tendsto_inv_atTop_zero.comp SechSoliton.tendsto_cosh
