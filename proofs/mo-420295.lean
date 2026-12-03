import OMAStatements.S_mo_420295

-- Problem: Are there (co-)homological obstructions to the extendability of a homomorphism?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_420295.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  have := hs.epi_g
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ) (by decide) h
    obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective s.X₂ k).2 x₂
    refine ⟨ψ, ?_⟩
    apply (Ext.mk₀_bijective s.X₁ k).1
    rw [← hx₂, Ext.mk₀_comp_mk₀]
  · rintro ⟨ψ, rfl⟩
    rw [← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc hs.extClass (Ext.mk₀ s.f) (Ext.mk₀ ψ) (a₁₂ := 1) (a₂₃ := 0) (a := 1)
        (by decide) (by decide) (by decide),
      hs.extClass_comp, Ext.zero_comp]
  · intro ψ₀ h₀ ψ h
    have hk : s.f ≫ (ψ - ψ₀) = 0 := by rw [Preadditive.comp_sub, h, h₀, sub_self]
    refine ⟨hs.exact.desc (ψ - ψ₀) hk, ?_, ?_⟩
    · show ψ = ψ₀ + s.g ≫ hs.exact.desc (ψ - ψ₀) hk
      rw [ShortComplex.Exact.g_desc]; abel
    · intro θ hθ
      rw [← cancel_epi s.g, ShortComplex.Exact.g_desc, hθ]; abel
