import OMAStatements.S_mo_510060

-- Problem: The geometric meaning of the maximal compact subgroup of the group of isometries
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_510060.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Pointwise

namespace Mo510060

/-- For a proper action, the setwise stabilizer of a nonempty compact set is compact. -/
theorem stab_compact {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] [ProperSMul G X]
    (C : Set X) (hC : IsCompact C) (x : X) (hx : x ∈ C) :
    IsCompact ((MulAction.stabilizer G C : Subgroup G) : Set G) := by
  have hT : IsCompact (Prod.fst ''
      ((fun gx : G × X => (gx.1 • gx.2, gx.2)) ⁻¹' (C ×ˢ ({x} : Set X)))) :=
    ((ProperSMul.isProperMap_smul_pair (G := G) (X := X)).isCompact_preimage
      (hC.prod isCompact_singleton)).image continuous_fst
  have hcl : IsClosed ((MulAction.stabilizer G C : Subgroup G) : Set G) := by
    have hCc : IsClosed C := hC.isClosed
    have hEq : ((MulAction.stabilizer G C : Subgroup G) : Set G) =
        ⋂ c ∈ C, ({g : G | g • c ∈ C} ∩ {g : G | g⁻¹ • c ∈ C}) := by
      ext g
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro hg c hc
        refine ⟨?_, ?_⟩
        · rw [← hg]; exact Set.smul_mem_smul_set hc
        · have h1 : c ∈ g • C := by rw [hg]; exact hc
          exact Set.mem_smul_set_iff_inv_smul_mem.mp h1
      · intro h
        apply Set.Subset.antisymm
        · rintro _ ⟨c, hc, rfl⟩
          exact (h c hc).1
        · intro c hc
          exact Set.mem_smul_set_iff_inv_smul_mem.mpr (h c hc).2
    rw [hEq]
    refine isClosed_biInter fun c _ => IsClosed.inter ?_ ?_
    · exact hCc.preimage (continuous_id.smul continuous_const)
    · exact hCc.preimage (continuous_inv.smul continuous_const)
  refine hT.of_isClosed_subset hcl ?_
  intro g hg
  refine ⟨(g, x), ?_, rfl⟩
  have hg' : g • C = C := hg
  have h2 : g • x ∈ C := by
    rw [← hg']; exact Set.smul_mem_smul_set hx
  exact ⟨h2, rfl⟩

end Mo510060

theorem OMA.solution : type_of% @OMA.S_mo_510060.main := by
  intro G X _ _ _ _ _ _ _ _ _ _ K hK hmax x
  have hC : IsCompact ((fun g : G => g • x) '' (K : Set G)) :=
    hK.image (continuous_id.smul continuous_const)
  have hx : x ∈ (fun g : G => g • x) '' (K : Set G) := ⟨1, K.one_mem, one_smul _ _⟩
  refine ⟨_, hC, hx, rfl, ?_⟩
  have hKL : K ≤ MulAction.stabilizer G ((fun g : G => g • x) '' (K : Set G)) := by
    intro g hg
    rw [MulAction.mem_stabilizer_iff]
    ext y
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨g * k, K.mul_mem hg hk, mul_smul _ _ _⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨g⁻¹ • k • x, ⟨g⁻¹ * k, K.mul_mem (K.inv_mem hg) hk, mul_smul _ _ _⟩,
        smul_inv_smul g (k • x)⟩
  have hL := hmax _ hKL (Mo510060.stab_compact _ hC x hx)
  intro g
  have h : g ∈ MulAction.stabilizer G ((fun g : G => g • x) '' (K : Set G)) ↔
      g • ((fun g : G => g • x) '' (K : Set G)) = (fun g : G => g • x) '' (K : Set G) :=
    MulAction.mem_stabilizer_iff
  rw [hL] at h
  exact h
