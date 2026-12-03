import OMAStatements.S_arxiv_2109_04938

-- Problem: An Ennola duality for subgroups of groups of Lie type
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2109_04938.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Craven28

open OMA.S_arxiv_2109_04938

/-- The automorphism attached to `-1` sends the chosen primitive root `ζ` to `ζ ^ n`
(which is `ζ⁻¹` because `ζ ^ (n+1) = 1`). -/
theorem residueAut_neg_one_zeta (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] :
    residueAut n K (-1) (IsCyclotomicExtension.zeta n.succ ℚ K)
      = (IsCyclotomicExtension.zeta n.succ ℚ K) ^ n := by
  have hζ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  have h1 := hζ.autToPow_spec ℚ (residueAut n K (-1))
  have h2 : hζ.autToPow ℚ (residueAut n K (-1)) = (-1 : (ZMod n.succ)ˣ) := by
    have := (IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n))).apply_symm_apply (-1)
    exact this
  rw [h2] at h1
  have h3 : (((-1 : (ZMod n.succ)ˣ) : ZMod n.succ)).val = n := by
    rw [Units.val_neg, Units.val_one]
    exact ZMod.val_neg_one n
  rw [h3] at h1
  exact h1.symm

theorem conj_eq_pow (n : ℕ) (z : ℂ) (hz : z ^ (n + 1) = 1) :
    (starRingEnd ℂ) z = z ^ n := by
  have hnorm : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) (Nat.succ_ne_zero n)).mp (by rw [← norm_pow, hz, norm_one])
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hnorm
    simp at hnorm
  have h1 : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have h2 : z ^ n * z = 1 := by rw [← pow_succ]; exact hz
  exact mul_right_cancel₀ hz0 (h1.trans h2.symm)

/-- Any embedding intertwines the `-1` automorphism with complex conjugation. -/
theorem key (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] (e : K →ₐ[ℚ] ℂ) (x : K) :
    e (residueAut n K (-1) x) = (starRingEnd ℂ) (e x) := by
  have hζ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
  let f : K →ₐ[ℚ] ℂ := e.comp (residueAut n K (-1) : K ≃ₐ[ℚ] K).toAlgHom
  let g : K →ₐ[ℚ] ℂ := (Complex.conjAe.toAlgHom.restrictScalars ℚ).comp e
  have hfg : f = g := by
    apply (hζ.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    show e (residueAut n K (-1) (IsCyclotomicExtension.zeta n.succ ℚ K))
      = (starRingEnd ℂ) (e (IsCyclotomicExtension.zeta n.succ ℚ K))
    rw [residueAut_neg_one_zeta, map_pow]
    symm
    apply conj_eq_pow
    rw [← map_pow, hζ.pow_eq_one, map_one]
  exact congrArg (fun h : K →ₐ[ℚ] ℂ => h x) hfg

end Craven28

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  have hinj : Function.Injective e := e.toRingHom.injective
  refine ⟨?_, ?_⟩
  · constructor
    · intro h g
      apply hinj
      rw [Craven28.key, hχ g]
      exact Complex.conj_eq_iff_im.mpr (h g)
    · intro h g
      have h1 := h g
      have h2 := congrArg e h1
      rw [Craven28.key, hχ g] at h2
      exact Complex.conj_eq_iff_im.mp h2
  · constructor
    · intro h u hu g
      have : (-u : (ZMod n.succ)ˣ) = -1 * u := by simp
      rw [this, map_mul]
      show OMA.S_arxiv_2109_04938.residueAut n K (-1)
        (OMA.S_arxiv_2109_04938.residueAut n K u (χ g)) = χ g
      rw [hu g, h g]
    · intro h
      have h1 : (1 : (ZMod n.succ)ˣ) ∈ OMA.S_arxiv_2109_04938.definingResidues n χ := by
        intro g
        rw [map_one]
        rfl
      exact h 1 h1
