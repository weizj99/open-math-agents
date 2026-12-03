import OMAStatements.S_mo_89047

-- Problem: Random variables: multivariate second-order Taylor approximation (delta method)
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_89047.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo89047

open MeasureTheory

lemma cov_expand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Integrable X μ) (hY : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) (a b : ℝ) :
    ∫ ω, (X ω - a) * (Y ω - b) ∂μ =
      (∫ ω, X ω * Y ω ∂μ) - b * (∫ ω, X ω ∂μ) - a * (∫ ω, Y ω ∂μ) + a * b := by
  have e : (fun ω => (X ω - a) * (Y ω - b)) =
      fun ω => X ω * Y ω - b * X ω - a * Y ω + a * b := by
    funext ω; ring
  have i1 : Integrable (fun ω => b * X ω) μ := hX.const_mul b
  have i2 : Integrable (fun ω => a * Y ω) μ := hY.const_mul a
  have i3 : Integrable (fun ω => X ω * Y ω - b * X ω) μ := hXY.sub i1
  have i4 : Integrable (fun ω => X ω * Y ω - b * X ω - a * Y ω) μ := i3.sub i2
  have i5 : Integrable (fun _ : Ω => a * b) μ := integrable_const _
  rw [e, integral_add i4 i5, integral_sub i3 i2, integral_sub hXY i1,
    integral_const_mul, integral_const_mul, integral_const]
  simp

end Mo89047

theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  rw [Mo89047.cov_expand μ X Y hX hY hXY]
  ring
