import OMAStatements.S_mo_454176

-- Problem: Deformations of invertible sheaves admitting global sections
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_454176.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo454176
open scoped TensorProduct

/-- A local Artinian ring has a nonzero element killed by the maximal ideal. -/
theorem exists_socle (A : Type*) [CommRing A] [IsLocalRing A] [IsArtinianRing A] :
    ∃ σ : A, σ ≠ 0 ∧ ∀ a ∈ IsLocalRing.maximalIdeal A, a * σ = 0 := by
  classical
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal A) := by
    have h := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
  have hex : ∃ n, (IsLocalRing.maximalIdeal A) ^ n = ⊥ := by
    obtain ⟨n, hn⟩ := hnil
    exact ⟨n, by rw [hn, Ideal.zero_eq_bot]⟩
  have hspec := Nat.find_spec hex
  have hmin := fun m => Nat.find_min hex (m := m)
  generalize Nat.find hex = n0 at hspec hmin
  cases n0 with
  | zero =>
    exfalso
    rw [pow_zero, Ideal.one_eq_top] at hspec
    exact top_ne_bot hspec
  | succ k =>
    have hk : (IsLocalRing.maximalIdeal A) ^ k ≠ ⊥ := hmin k (Nat.lt_succ_self k)
    obtain ⟨σ, hσmem, hσ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    refine ⟨σ, hσ, fun a ha => ?_⟩
    have hmem : a * σ ∈ (IsLocalRing.maximalIdeal A) ^ (k + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha hσmem
    rw [hspec] at hmem
    exact (Submodule.mem_bot A).1 hmem

theorem lid_nat {A : Type*} [CommRing A] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (d : M →ₗ[A] N) (x : A ⊗[A] M) :
    d (TensorProduct.lid A M x) = TensorProduct.lid A N (d.lTensor A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp
  | add x y hx hy => simp [hx, hy]

theorem comm_sq {A : Type*} [CommRing A] {K M N : Type*} [AddCommGroup K] [AddCommGroup M]
    [AddCommGroup N] [Module A K] [Module A M] [Module A N] (j : K →ₗ[A] A) (d : M →ₗ[A] N)
    (t : K ⊗[A] M) :
    d.lTensor A (j.rTensor M t) = j.rTensor N (d.lTensor K t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => simp
  | add x y hx hy => simp [hx, hy]

end Mo454176

theorem OMA.solution : type_of% @OMA.S_mo_454176.main := by
  intro A _ _ _ M N _ _ _ _ _ d ⟨s, hs, hds⟩
  obtain ⟨σ, hσ, hmσ⟩ := Mo454176.exists_socle A
  let g : A →ₗ[A] IsLocalRing.ResidueField A := Algebra.linearMap A (IsLocalRing.ResidueField A)
  have hg : Function.Surjective g := IsLocalRing.residue_surjective
  have hg0 : ∀ a : A, g a = 0 → a ∈ IsLocalRing.maximalIdeal A := fun a ha =>
    (IsLocalRing.residue_eq_zero_iff a).1 ha
  let h : A →ₗ[A] A := LinearMap.toSpanSingleton A A σ
  have hker : LinearMap.ker g ≤ LinearMap.ker h := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    simpa [h, LinearMap.toSpanSingleton_apply] using hmσ a (hg0 a ha)
  let j : IsLocalRing.ResidueField A →ₗ[A] A :=
    (LinearMap.ker g).liftQ h hker ∘ₗ (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have hj : ∀ a, j (g a) = a * σ := by
    intro a
    have e : (g.quotKerEquivOfSurjective hg).symm (g a) = Submodule.Quotient.mk a := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [j, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Submodule.liftQ_apply]
    simp [h, LinearMap.toSpanSingleton_apply]
  have hjinj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := hg x
    rw [hj] at hx
    by_contra hne
    have ha : IsUnit a := by
      by_contra hu
      exact hne ((IsLocalRing.residue_eq_zero_iff a).2 ((IsLocalRing.mem_maximalIdeal a).2 hu))
    exact hσ (ha.mul_right_eq_zero.mp hx)
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := M) j hjinj
  refine ⟨TensorProduct.lid A M (j.rTensor M s), ?_, ?_⟩
  · intro h0
    apply hs
    apply hinj
    apply (TensorProduct.lid A M).injective
    rw [h0, map_zero, map_zero]
  · rw [Mo454176.lid_nat, Mo454176.comm_sq, hds, map_zero, map_zero]
