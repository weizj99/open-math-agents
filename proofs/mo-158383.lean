import OMAStatements.S_mo_158383

-- Problem: Trace Theorem for $p=\infty$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_158383.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS158383
open Set MeasureTheory
open scoped NNReal

/-- A continuous function is bounded on the closure of an open set by its essential
supremum over that open set. -/
theorem enorm_le_essSup_of_mem_closure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure E) [μ.IsOpenPosMeasure]
    (Ω : Set E) (hΩ : IsOpen Ω) (v : E → ℝ) (hv : Continuous v) (x : E) (hx : x ∈ closure Ω) :
    ‖v x‖ₑ ≤ essSup (fun y => ‖v y‖ₑ) (μ.restrict Ω) := by
  by_contra h
  have h' := not_le.mp h
  have hU : IsOpen {y : E | essSup (fun y => ‖v y‖ₑ) (μ.restrict Ω) < ‖v y‖ₑ} :=
    isOpen_lt continuous_const hv.enorm
  have hne : ({y : E | essSup (fun y => ‖v y‖ₑ) (μ.restrict Ω) < ‖v y‖ₑ} ∩ Ω).Nonempty :=
    mem_closure_iff.mp hx _ hU h'
  have hpos := (hU.inter hΩ).measure_pos μ hne
  have hz : (μ.restrict Ω) {y : E | essSup (fun y => ‖v y‖ₑ) (μ.restrict Ω) < ‖v y‖ₑ} = 0 :=
    meas_essSup_lt
  rw [Measure.restrict_apply' hΩ.measurableSet] at hz
  exact hpos.ne' hz

end LTS158383

theorem OMA.solution : type_of% @OMA.S_mo_158383.main := by
  intro Ω hΩ _ _ u v K hv huv
  have h1 : MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict Ω)
      = MeasureTheory.eLpNorm v ⊤ (MeasureTheory.volume.restrict Ω) := MeasureTheory.eLpNorm_congr_ae huv
  rw [h1]
  refine le_trans ?_ le_self_add
  rw [MeasureTheory.eLpNorm_exponent_top, MeasureTheory.eLpNorm_exponent_top]
  unfold MeasureTheory.eLpNormEssSup
  refine essSup_le_of_ae_le _ ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_frontier ?_
  intro x hx
  exact LTS158383.enorm_le_essSup_of_mem_closure MeasureTheory.volume Ω hΩ v hv.continuous x
    (frontier_subset_closure hx)
