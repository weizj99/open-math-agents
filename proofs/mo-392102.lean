import OMAStatements.S_mo_392102

-- Problem: Simultaneous embeddings of ring of integers into product of rings
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_392102.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS392102

open Module OMA.S_mo_392102
open scoped TensorProduct Matrix

theorem eval_one {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (s : S) (i : Fin d) :
    evaluateAll b σ ((1 : R) ⊗ₜ[ℤ] s) i = σ i s := by
  have h : ((LinearMap.proj i : (Fin d → R) →ₗ[R] R).restrictScalars ℤ) ∘ₗ
      ((evaluateAll b σ).restrictScalars ℤ) ∘ₗ (TensorProduct.mk ℤ R S 1) =
      (σ i).toAddMonoidHom.toIntLinearMap := by
    apply b.ext
    intro j
    show evaluateAll b σ ((1 : R) ⊗ₜ[ℤ] b j) i = σ i (b j)
    rw [evaluateAll, ← Basis.baseChange_apply, Basis.constr_basis]
  exact LinearMap.congr_fun h s

theorem eval_eq {S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    (b : Basis (Fin d) ℤ S) (σ : Fin d → S →+* R) (z : R ⊗[ℤ] S) :
    evaluateAll b σ z = (embeddingMatrix b σ) *ᵥ ((b.baseChange R).equivFun z) := by
  ext i
  simp [evaluateAll, embeddingMatrix, Basis.constr_apply_fintype, Matrix.mulVec, dotProduct,
    mul_comm]

end LTS392102

open Module OMA.S_mo_392102 in
open scoped TensorProduct Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_392102.main := by
  intro S R _ _ d b σ A
  refine ⟨?_, ?_⟩
  · intro r s i
    have hrs : r ⊗ₜ[ℤ] s = r • ((1 : R) ⊗ₜ[ℤ] s) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hrs, map_smul, Pi.smul_apply, LTS392102.eval_one, smul_eq_mul, mul_comm]
  · intro hinj y
    have hrange : y ∈ Set.range (evaluateAll b σ) ↔ ∃ x : Fin d → R, A *ᵥ x = y := by
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨_, (LTS392102.eval_eq b σ z).symm⟩
      · rintro ⟨x, rfl⟩
        refine ⟨(b.baseChange R).equivFun.symm x, ?_⟩
        rw [LTS392102.eval_eq, LinearEquiv.apply_symm_apply]
    rw [hrange]
    constructor
    · rintro ⟨x, rfl⟩ i
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact ⟨x i, by simp⟩
    · intro h
      choose x hx using h
      refine ⟨x, ?_⟩
      have h2 : A.adjugate *ᵥ y = A.det • x := by
        ext i
        simp [hx i]
      have h3 : A.det • (A *ᵥ x) = A.det • y := by
        rw [← Matrix.mulVec_smul, ← h2, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      funext i
      have h4 := congrFun h3 i
      simp only [Pi.smul_apply, smul_eq_mul] at h4
      exact hinj h4
