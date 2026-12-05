import OMAStatements.S_mo_75529

-- Problem: mo-75529
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_75529.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open scoped TensorProduct

namespace MO75529

noncomputable def fractionToLocal (R T : Type*) [CommRing R] [IsDomain R]
    [CommRing T] [Algebra R T] [Module.Flat R T] (p : PrimeSpectrum T)
    (hp : p.asIdeal ∈ minimalPrimes T) : FractionRing R →ₐ[R] Localization.AtPrime p.asIdeal := by
  let A := Localization.AtPrime p.asIdeal
  apply IsLocalization.liftAlgHom (M := nonZeroDivisors R) (f := Algebra.ofId R A)
  intro r
  have hr : IsSMulRegular T (r : R) := Module.Flat.isSMulRegular_of_nonZeroDivisors r.property
  have hreg : algebraMap R T r ∈ nonZeroDivisors T := by
    refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ hr.right_eq_zero_of_smul ?_
    simpa only [Algebra.smul_def] using hx
  have hout : algebraMap R T r ∉ p.asIdeal :=
    fun h ↦ notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h hp hreg
  change IsUnit (algebraMap R A r)
  rw [IsScalarTower.algebraMap_apply R T A]
  exact IsLocalization.map_units A (⟨algebraMap R T r, hout⟩ : p.asIdeal.primeCompl)

theorem lengthDecomposition (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [IsLocalRing A] [Ring.KrullDimLE 0 A] [IsArtinianRing B] :
    Module.length A B = ∑ᶠ q : PrimeSpectrum B,
      let U := Localization.AtPrime q.asIdeal
      Module.length U U * OMA.S_mo_75529.residueDegree A U := by
  classical
  let := Fintype.ofFinite (PrimeSpectrum B)
  rw [finsum_eq_sum_of_fintype]
  trans ∑ q : PrimeSpectrum B, Module.length A (Localization.AtPrime q.asIdeal)
  · exact ((PrimeSpectrum.toPiLocalizationEquiv B).restrictScalars A).toLinearEquiv.length_eq.trans
      (Module.length_pi_of_fintype A _)
  · apply Finset.sum_congr rfl
    intro q _
    let U := Localization.AtPrime q.asIdeal
    have : IsLocalHom (algebraMap A U) :=
      (IsLocalRing.isLocalHom_iff_comap_closedPoint _).mpr (Subsingleton.elim _ _)
    change Module.length A U = Module.length U U * Module.length A (IsLocalRing.ResidueField U)
    rw [IsLocalRing.length_restrictScalars A U U,
      Module.length_eq_of_surjective (M := IsLocalRing.ResidueField U)
        (IsLocalRing.residue_surjective (R := A))]

end MO75529

theorem OMA.solution : type_of% @OMA.S_mo_75529.main := by
  classical
  intro R S T _ _ _ _ _ _ _ _ _ _ p hp
  let A := Localization.AtPrime p.asIdeal
  let K := FractionRing R
  let L := K ⊗[R] S
  let B := A ⊗[R] S
  let e := MO75529.fractionToLocal R T p hp
  let : Algebra K A := e.toRingHom.toAlgebra
  have : IsScalarTower R K A := IsScalarTower.of_algHom e
  let c := Algebra.TensorProduct.cancelBaseChange R K A A S
  constructor
  · exact ⟨e, ⟨(Algebra.TensorProduct.cancelBaseChange R T A A S).trans c.symm⟩⟩
  · have : Ring.KrullDimLE 0 A := .of_isLocalization _ hp _
    have : IsArtinianRing A := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
    have : Module.Finite A B := Module.Finite.equiv c.toLinearEquiv
    have : IsArtinianRing B := IsArtinianRing.of_finite A B
    have : Module.Free K L := by apply Module.Free.of_divisionRing
    have : Module.Free A (A ⊗[K] L) :=
      Module.Free.of_basis ((Module.Free.chooseBasis K L).baseChange A)
    calc
      (Module.finrank K L : ℕ∞) * Module.length A A = Module.length A (A ⊗[K] L) := by
        rw [Module.length_of_free_of_finite A (A ⊗[K] L),
          Module.finrank_baseChange (R := A) (S := K) (M' := L)]
      _ = Module.length A B := c.toLinearEquiv.length_eq
      _ = _ := MO75529.lengthDecomposition A B
