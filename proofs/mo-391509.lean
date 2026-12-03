import OMAStatements.S_mo_391509

-- Problem: Embedding CW-complexes into infinite-dimensional topological vector spaces
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_391509.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Aux391509

theorem part1 (X : Type*) [TopologicalSpace X] [T2Space X] [CompletelyRegularSpace X] :
    ∃ f : X → (C(X, ℝ) → ℝ), Topology.IsEmbedding f := by
  have key : ∀ (x : X) (K : Set X), IsClosed K → x ∉ K →
      ∃ G : C(X, ℝ), G x = 0 ∧ ∀ y ∈ K, G y = 1 := by
    intro x K hK hx
    obtain ⟨g, hg, hg0, hg1⟩ := CompletelyRegularSpace.completely_regular x K hK hx
    refine ⟨⟨fun y => (g y : ℝ), continuous_subtype_val.comp hg⟩, ?_, ?_⟩
    · simp [hg0]
    · intro y hy
      have := hg1 hy
      simp [this]
  refine ⟨fun x g => g x, ⟨?_, ?_⟩⟩
  · rw [Topology.isInducing_iff_nhds]
    intro x
    apply le_antisymm
    · have hc : Continuous (fun (x : X) (g : C(X, ℝ)) => g x) :=
        continuous_pi fun g => g.continuous
      exact hc.continuousAt.tendsto.le_comap
    · intro U hU
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
      obtain ⟨G, hG0, hG1⟩ := key x Vᶜ hVo.isClosed_compl (by simpa using hxV)
      rw [Filter.mem_comap]
      refine ⟨{φ | φ G < 1}, ?_, ?_⟩
      · have ho : IsOpen {φ : C(X, ℝ) → ℝ | φ G < 1} :=
          isOpen_lt (continuous_apply G) continuous_const
        exact ho.mem_nhds (by simp [hG0])
      · intro y hy
        by_contra hyU
        have hyV : y ∈ Vᶜ := fun h => hyU (hVU h)
        have h1 := hG1 y hyV
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
        linarith
  · intro x y hxy
    by_contra hne
    obtain ⟨G, hG0, hG1⟩ := key x {y} isClosed_singleton (by simpa using hne)
    have h := congrFun hxy G
    simp only at h
    rw [hG0, hG1 y rfl] at h
    exact zero_ne_one h

end Aux391509

theorem OMA.solution : type_of% @OMA.S_mo_391509.main := by
  intro X _ _ _ _ hns
  exact ⟨Aux391509.part1 X, fun n ⟨g, hg⟩ => hns hg.isInducing.secondCountableTopology⟩
