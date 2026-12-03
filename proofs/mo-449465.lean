import OMAStatements.S_mo_449465

-- Problem: Does homotopy equivalence between deformations of cochain complexes imply gauge equivalence?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_449465.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace GaugeDeformation

open Matrix OMA.S_mo_449465

theorem isUnit_two : IsUnit ((2 : ℚ) • (1 : Mat)) := by
  refine ⟨⟨(2 : ℚ) • (1 : Mat), (1 / 2 : ℚ) • (1 : Mat), ?_, ?_⟩, rfl⟩ <;>
    · rw [smul_mul_smul_comm, mul_one]
      norm_num

theorem no_gauge : ¬ ∃ a b : ℚ, OMA.S_mo_449465.gauge b * mulT = ((2 : ℚ) • mulT) * OMA.S_mo_449465.gauge a := by
  rintro ⟨a, b, h⟩
  have h10 := congrFun (congrFun h 1) 0
  simp [OMA.S_mo_449465.gauge, OMA.S_mo_449465.mulT, Matrix.mul_apply, Fin.sum_univ_two] at h10

end GaugeDeformation

theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  intro d e
  refine ⟨⟨1, (2 : ℚ) • (1 : OMA.S_mo_449465.Mat), isUnit_one,
    GaugeDeformation.isUnit_two, ?_, ?_, ?_⟩, GaugeDeformation.no_gauge⟩
  · rw [one_mul, mul_one]
  · rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  · simp only [d, e]
    rw [smul_mul_assoc, one_mul, mul_one]
