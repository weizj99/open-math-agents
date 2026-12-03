import OMAStatements.S_mo_407804

-- Problem: Is it possible to define a Bochner integral for a $S'(\mathbb R^d)$-valued function?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_407804.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hae
  have key : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      (j (∫ ω, f ω ∂μ)) φ = ∫ ω, Φ ω φ ∂μ := by
    intro φ
    have h1 := ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j).integral_comp_comm hf
    have h2 : ∫ ω, Φ ω φ ∂μ = ∫ ω, (j (f ω)) φ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hae] with ω hω
      rw [hω]
    rw [h2]
    exact h1.symm
  refine ⟨j (∫ ω, f ω ∂μ), key, ?_⟩
  intro T hT
  apply ContinuousLinearMap.ext
  intro φ
  exact (hT φ).trans (key φ).symm
