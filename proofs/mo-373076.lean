import OMAStatements.S_mo_373076

-- Problem: Semicontinuity of length for coherent sheaves
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_373076.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS373076

/-- The stalk at the generic point is a field, hence of finite length. -/
lemma len_bot :
    Module.length (Localization.AtPrime (⊥ : Ideal ℤ)) (Localization.AtPrime (⊥ : Ideal ℤ)) ≠ ⊤ := by
  rw [Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  have hf : IsField (Localization.AtPrime (⊥ : Ideal ℤ)) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
      Ideal.map_bot]
  refine ⟨inferInstance, ?_⟩
  let _ := hf.toField
  infer_instance

/-- The stalk at a nonzero prime is a domain that is not a field, hence of infinite length. -/
lemma len_top (I : Ideal ℤ) [I.IsPrime] (p : ℤ) (hp : p ∈ I) (hp0 : p ≠ 0) :
    Module.length (Localization.AtPrime I) (Localization.AtPrime I) = ⊤ := by
  by_contra hne
  change Module.length (Localization.AtPrime I) (Localization.AtPrime I) ≠ ⊤ at hne
  rw [Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian] at hne
  haveI : IsArtinianRing (Localization.AtPrime I) := hne.2
  have hf := IsArtinianRing.isField_of_isDomain (Localization.AtPrime I)
  have hinj : Function.Injective (algebraMap ℤ (Localization.AtPrime I)) :=
    IsLocalization.injective _ I.primeCompl_le_nonZeroDivisors
  have hne0 : algebraMap ℤ (Localization.AtPrime I) p ≠ 0 := by
    intro h0
    exact hp0 (hinj (by rw [h0, map_zero]))
  obtain ⟨b, hb⟩ := hf.mul_inv_cancel hne0
  have hu : IsUnit (algebraMap ℤ (Localization.AtPrime I) p) := IsUnit.of_mul_eq_one b hb
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime I) I p).mp hu) hp

end LTS373076

theorem OMA.solution : type_of% @OMA.S_mo_373076.main := by
  intro h
  have h0 := h ⟨⊥, Ideal.isPrime_bot⟩ ⊤ (lt_top_iff_ne_top.mpr LTS373076.len_bot)
  obtain ⟨t, hts, hopen, hmem⟩ := mem_nhds_iff.mp h0
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff t).mp hopen
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ) ∉ PrimeSpectrum.zeroLocus s := by
    rw [← hs]
    exact fun hc => hc hmem
  rw [PrimeSpectrum.mem_zeroLocus] at hbot
  obtain ⟨n, hns, hn⟩ := Set.not_subset.mp hbot
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  obtain ⟨q, hq1, hq⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqp : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hq0).mpr (Nat.prime_iff_prime_int.mp hq)
  have hP : (⟨Ideal.span {(q : ℤ)}, hqp⟩ : PrimeSpectrum ℤ) ∈ t := by
    by_contra hc
    have hz : (⟨Ideal.span {(q : ℤ)}, hqp⟩ : PrimeSpectrum ℤ) ∈ PrimeSpectrum.zeroLocus s := by
      rw [← hs]
      exact hc
    have h1 := (PrimeSpectrum.mem_zeroLocus _ _).mp hz hns
    have h2 : (q : ℤ) ∣ n := Ideal.mem_span_singleton.mp h1
    have h3 : q ∣ n.natAbs := Int.natCast_dvd.mp h2
    have h4 := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) h3
    omega
  have h4 : OMA.S_mo_373076.stalkLength ⟨Ideal.span {(q : ℤ)}, hqp⟩ < ⊤ := hts hP
  have := hqp
  exact (ne_of_lt h4)
    (LTS373076.len_top (Ideal.span {(q : ℤ)}) q (Ideal.mem_span_singleton_self _) hq0)
