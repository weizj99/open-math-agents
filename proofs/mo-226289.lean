import OMAStatements.S_mo_226289

-- Problem: symmetric systems of polynomial equations
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_226289.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo226289

open OMA.S_mo_226289

/-- A ring homomorphism commutes with the elementary symmetric functions of a multiset. -/
lemma map_ms_esymm {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (s : Multiset R) (m : ℕ) : f (s.esymm m) = (s.map f).esymm m := by
  simp [Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, map_multiset_prod,
    Multiset.map_map]

/-- Specializing `X` to the coordinate `x (σ 0)` turns `complementCoeffs x j` into the
elementary symmetric value `e_{j+1}` of the other coordinates. -/
lemma cc_eval {n : ℕ} (x : Fin (n + 1) → ℂ) (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    Polynomial.eval (x (σ 0)) (complementCoeffs x j) =
      ((Finset.univ : Finset (Fin n)).val.map (fun i => x (σ i.succ))).esymm (j.val + 1) := by
  unfold complementCoeffs
  simp only []
  rw [← Polynomial.coe_evalRingHom, ← Polynomial.coeff_map,
    Polynomial.map_divByMonic _ (Polynomial.monic_X_add_C _)]
  have h1 : (∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (Polynomial.C (x i)) :
      Polynomial (Polynomial ℂ))).map (Polynomial.evalRingHom (x (σ 0))) =
      (Polynomial.X + Polynomial.C (x (σ 0))) *
        ∏ i : Fin n, (Polynomial.X + Polynomial.C (x (σ i.succ))) := by
    rw [Polynomial.map_prod, ← Equiv.prod_comp σ, Fin.prod_univ_succ]
    simp
  have h2 : (Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℂ) :
      Polynomial (Polynomial ℂ)).map (Polynomial.evalRingHom (x (σ 0))) =
      Polynomial.X + Polynomial.C (x (σ 0)) := by
    simp
  rw [h1, h2, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C _)]
  have h3 := Multiset.prod_X_add_C_coeff' (Finset.univ : Finset (Fin n)).val
    (fun i => x (σ i.succ)) (k := n - (j.val + 1)) (by simp)
  have h4 : n - (n - (j.val + 1)) = j.val + 1 := by have := j.isLt; omega
  simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin, h4] at h3
  rw [← h3]
  rfl

/-- If `p = q(e_1, …, e_n)` then the permutation value of `p` is the value of
`eval (complementCoeffs x) q` at the distinguished coordinate. -/
lemma key {n : ℕ} (q : MvPolynomial (Fin n) (Polynomial ℂ)) (x : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    Polynomial.eval (x (σ 0))
      (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ)))
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i.val + 1))
          q)) =
    Polynomial.eval (x (σ 0)) (MvPolynomial.eval (complementCoeffs x) q) := by
  have h : ((Polynomial.evalRingHom (x (σ 0))).comp
      ((MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) :
        MvPolynomial (Fin n) (Polynomial ℂ) →ₐ[Polynomial ℂ] Polynomial ℂ).toRingHom.comp
       (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i.val + 1)) :
        MvPolynomial (Fin n) (Polynomial ℂ) →ₐ[Polynomial ℂ]
          MvPolynomial (Fin n) (Polynomial ℂ)).toRingHom)) =
      (Polynomial.evalRingHom (x (σ 0))).comp (MvPolynomial.eval (complementCoeffs x)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.coe_evalRingHom, cc_eval,
        MvPolynomial.aeval_esymm_eq_multiset_esymm]
      rw [← Polynomial.coe_evalRingHom, map_ms_esymm, Multiset.map_map]
      simp [Function.comp_def]
  exact congrArg (fun f => f q) h

end Mo226289

theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  intro n p hp
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := Polynomial ℂ) (n := n) (by simp)
    ⟨p, hp⟩
  have hq' : MvPolynomial.aeval
      (fun i : Fin n => MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i.val + 1)) q = p := by
    have := congrArg Subtype.val hq
    simpa [MvPolynomial.esymmAlgHom_apply] using this
  refine ⟨q, fun x => ?_⟩
  have H : ∀ σ : Equiv.Perm (Fin (n + 1)),
      Polynomial.eval (x (σ 0))
        (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) =
      Polynomial.eval (x (σ 0)) (MvPolynomial.eval (OMA.S_mo_226289.complementCoeffs x) q) := by
    intro σ
    rw [← hq']
    exact Mo226289.key q x σ
  constructor
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C (K := ℂ) (s := id) Function.injective_id hab
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
      rw [Polynomial.dvd_iff_isRoot]
      have h1 := h (Equiv.swap 0 k)
      rw [H] at h1
      simpa using h1
  · intro h σ
    rw [H]
    have h1 : (Polynomial.X - Polynomial.C (x (σ 0))) ∣
        MvPolynomial.eval (OMA.S_mo_226289.complementCoeffs x) q :=
      (Finset.dvd_prod_of_mem (fun z : ℂ => (Polynomial.X - Polynomial.C z : Polynomial ℂ))
        (Finset.mem_image_of_mem x (Finset.mem_univ (σ 0)))).trans h
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at h1
    exact h1
