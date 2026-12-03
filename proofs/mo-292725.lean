import OMAStatements.S_mo_292725

-- Problem: Lifting irreducibility of polynomials over an integral domain to the quotient field
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_292725.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial

namespace ReversePolynomial

/-- If the reversed polynomial is a unit and the constant coefficient is nonzero,
the polynomial is a unit. -/
lemma isUnit_of_isUnit_reverse {D : Type} [CommRing D] [IsDomain D] (s : D[X])
    (hs : s.coeff 0 ≠ 0) (hu : IsUnit s.reverse) : IsUnit s := by
  have hd : s.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  have hs0 : s.natDegree = 0 := by
    have h1 := reverse_natDegree s
    rw [natTrailingDegree_eq_zero.mpr (Or.inr hs)] at h1
    omega
  obtain ⟨c, hc⟩ : ∃ c, s = C c := ⟨_, eq_C_of_natDegree_eq_zero hs0⟩
  subst hc
  simpa using hu

/-- Over a domain, a polynomial with nonzero constant coefficient whose reverse is
irreducible is irreducible. -/
lemma irreducible_of_reverse {D : Type} [CommRing D] [IsDomain D] {q : D[X]}
    (h0 : q.coeff 0 ≠ 0) (h : Irreducible q.reverse) : Irreducible q := by
  refine ⟨fun hu => h.not_isUnit ?_, fun s t hst => ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c, q = C c :=
      ⟨_, eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)⟩
    subst hc
    simpa using hu
  · have hst0 : s.coeff 0 * t.coeff 0 ≠ 0 := by
      rw [← mul_coeff_zero, ← hst]; exact h0
    have h2 : q.reverse = s.reverse * t.reverse := by
      rw [hst, reverse_mul_of_domain]
    exact (h.isUnit_or_isUnit h2).imp
      (isUnit_of_isUnit_reverse s (left_ne_zero_of_mul hst0))
      (isUnit_of_isUnit_reverse t (right_ne_zero_of_mul hst0))

lemma reverse_reverse_of {D : Type} [CommRing D] {q : D[X]} (h0 : q.coeff 0 ≠ 0) :
    q.reverse.reverse = q := by
  have hN : q.reverse.natDegree = q.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]
  ext n
  rw [coeff_reverse, coeff_reverse, hN, revAt_invol]

lemma reverse_map_of_injective {D E : Type} [CommRing D] [CommRing E] (φ : D →+* E)
    (hφ : Function.Injective φ) (q : D[X]) : (q.map φ).reverse = q.reverse.map φ := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hφ, reflect_map]

lemma irreducible_comp_shift_iff {D : Type} [CommRing D] (t : D) (q : D[X]) :
    Irreducible (q.comp (X + C t)) ↔ Irreducible q := by
  have h : q.comp (X + C t) = algEquivAevalXAddC t q := by
    rw [algEquivAevalXAddC_apply, comp_eq_aeval]
  rw [h]
  exact MulEquiv.irreducible_iff _

theorem irreducible_map_of_isUnit_eval {R K : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] (f : R[X]) (a : R)
    (hf : Irreducible f) (hu : IsUnit (f.eval a)) :
    Irreducible (f.map (algebraMap R K)) := by
  obtain ⟨g, hg⟩ : ∃ g : R[X], g = f.comp (X + C a) := ⟨_, rfl⟩
  have hgirr : Irreducible g := by
    rw [hg]; exact (irreducible_comp_shift_iff a f).mpr hf
  have hgc : g.coeff 0 = f.eval a := by
    rw [hg, coeff_zero_eq_eval_zero, eval_comp]; simp
  have hg0 : g.coeff 0 ≠ 0 := by rw [hgc]; exact hu.ne_zero
  have hrev : Irreducible g.reverse := by
    refine irreducible_of_reverse ?_ ?_
    · rw [coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hgirr.ne_zero
    · rw [reverse_reverse_of hg0]; exact hgirr
  obtain ⟨u, hu'⟩ := hu
  have hgu : g.coeff 0 = u := by rw [hgc, hu']
  have hpmonic : (C (↑u⁻¹ : R) * g.reverse).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff, trailingCoeff,
      natTrailingDegree_eq_zero.mpr (Or.inr hg0), hgu]
    simp
  have hCu : IsUnit (C (↑u⁻¹ : R)) := isUnit_C.mpr (Units.isUnit _)
  have hpirr : Irreducible (C (↑u⁻¹ : R) * g.reverse) := (irreducible_isUnit_mul hCu).mpr hrev
  have hpK := (hpmonic.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hpirr
  rw [Polynomial.map_mul, map_C] at hpK
  have hrevK : Irreducible (g.reverse.map (algebraMap R K)) :=
    (irreducible_isUnit_mul (isUnit_C.mpr ((Units.isUnit _).map _))).mp hpK
  have inj := IsFractionRing.injective R K
  rw [← reverse_map_of_injective _ inj] at hrevK
  have hgK : Irreducible (g.map (algebraMap R K)) := by
    refine irreducible_of_reverse ?_ hrevK
    rw [coeff_map]
    exact (map_ne_zero_iff _ inj).mpr hg0
  have hshift : g.map (algebraMap R K)
      = (f.map (algebraMap R K)).comp (X + C (algebraMap R K a)) := by
    rw [hg, map_comp]; simp
  rw [hshift] at hgK
  exact (irreducible_comp_shift_iff _ _).mp hgK

end ReversePolynomial

theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf hu
  exact ReversePolynomial.irreducible_map_of_isUnit_eval f a hf hu
