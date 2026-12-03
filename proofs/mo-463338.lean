import OMAStatements.S_mo_463338

-- Problem: Sampling uniformly from the convex cone
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_463338.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  have hsub : {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} ⊆
      (Submodule.span ℝ (Set.range v) : Set (Fin d → ℝ)) := by
    rintro x ⟨-, c, -, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hne : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ n := by
      simpa [Set.finrank] using finrank_range_le_card (R := ℝ) v
    rw [htop, finrank_top] at h1
    simp at h1
    omega
  have hvol : MeasureTheory.volume {x : Fin d → ℝ | ‖x‖ ≤ 1 ∧
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i} = 0 :=
    MeasureTheory.measure_mono_null hsub
      (MeasureTheory.Measure.addHaar_submodule _ _ hne)
  refine ⟨?_, hvol⟩
  exact (isOpen_interior.measure_eq_zero_iff MeasureTheory.volume).mp
    (MeasureTheory.measure_mono_null interior_subset hvol)
