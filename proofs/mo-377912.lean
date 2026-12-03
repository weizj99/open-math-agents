import OMAStatements.S_mo_377912

-- Problem: Radon-Nikodým-like theorem for Radon measures
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_377912.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory

namespace Mo377912

theorem key {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] (p n : Measure E) [IsFiniteMeasure p] [IsFiniteMeasure n]
    (hp : p ≪ μ) (hn : n ≪ μ) :
    ∃ f : E → ℝ, LocallyIntegrable f μ ∧
      ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
        (∫ x, g x ∂p) - (∫ x, g x ∂n) = ∫ x, f x * g x ∂μ := by
  refine ⟨fun x => (p.rnDeriv μ x).toReal - (n.rnDeriv μ x).toReal, ?_, ?_⟩
  · exact (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).locallyIntegrable
  · intro g hg hc
    have gp : Integrable g p := hg.integrable_of_hasCompactSupport hc
    have gn : Integrable g n := hg.integrable_of_hasCompactSupport hc
    have ip : Integrable (fun x => (p.rnDeriv μ x).toReal • g x) μ :=
      (integrable_rnDeriv_smul_iff hp).mpr gp
    have inn : Integrable (fun x => (n.rnDeriv μ x).toReal • g x) μ :=
      (integrable_rnDeriv_smul_iff hn).mpr gn
    rw [← integral_rnDeriv_smul hp, ← integral_rnDeriv_smul hn, ← integral_sub ip inn]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    ring

end Mo377912

theorem OMA.solution : type_of% @OMA.S_mo_377912.main := by
  intro E _ _ _ μ _ _ ν _ hp hn
  exact Mo377912.key μ _ _ hp hn
