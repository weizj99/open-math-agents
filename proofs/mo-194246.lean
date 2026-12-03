import OMAStatements.S_mo_194246

-- Problem: The geometry of the holomorph of a Lie group
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_194246.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo194246
open OMA.S_mo_194246
open scoped ContDiff

theorem smooth_div (c : ℝ) :
    ContDiffOn ℝ ∞ (fun p : Plane => c / p.2 ^ 2) carrier := by
  apply ContDiffOn.div contDiffOn_const
  · exact (contDiff_snd.pow 2).contDiffOn
  · intro p hp
    exact pow_ne_zero 2 hp

/-- The left-invariant metric `(2 dx^2 + 2 dx dy + 2 dy^2) / y^2`. -/
noncomputable def g0 : Metric where
  xx := fun p => 2 / p.2 ^ 2
  xy := fun p => 1 / p.2 ^ 2
  yy := fun p => 2 / p.2 ^ 2
  smoothXX := smooth_div 2
  smoothXY := smooth_div 1
  smoothYY := smooth_div 2
  positive := by
    intro p hp u hu
    have hy : 0 < p.2 ^ 2 := by
      have : p.2 ≠ 0 := hp
      positivity
    have key : 0 < u.1 ^ 2 + u.2 ^ 2 + (u.1 + u.2) ^ 2 := by
      have h : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hu (Prod.ext hc.1 hc.2)
      rcases h with h | h
      · have := pow_pos (abs_pos.mpr h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg u.2, sq_nonneg (u.1 + u.2)]
      · have := pow_pos (abs_pos.mpr h) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg u.1, sq_nonneg (u.1 + u.2)]
    have e : 2 / p.2 ^ 2 * u.1 ^ 2 + 2 * (1 / p.2 ^ 2) * u.1 * u.2 + 2 / p.2 ^ 2 * u.2 ^ 2
        = (u.1 ^ 2 + u.2 ^ 2 + (u.1 + u.2) ^ 2) / p.2 ^ 2 := by
      field_simp
      ring
    show 0 < 2 / p.2 ^ 2 * u.1 ^ 2 + 2 * (1 / p.2 ^ 2) * u.1 * u.2 + 2 / p.2 ^ 2 * u.2 ^ 2
    rw [e]
    exact div_pos key hy

theorem g0_leftInvariant : g0.LeftInvariant := by
  intro p hp q hq u v
  have hp' : p.2 ≠ 0 := hp
  have hq' : q.2 ≠ 0 := hq
  simp only [Metric.pair, g0, compose, push]
  field_simp

end Mo194246

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194246.main) := by
  intro hmain
  obtain ⟨h, k, f, -, -, -, -, -, -, -, -, hrep⟩ := hmain Mo194246.g0 Mo194246.g0_leftInvariant
  have h1 := hrep ((0 : ℝ), (1 : ℝ)) (by simp [OMA.S_mo_194246.carrier]) (1, 0) (0, 1)
  simp [OMA.S_mo_194246.Metric.pair, Mo194246.g0] at h1
