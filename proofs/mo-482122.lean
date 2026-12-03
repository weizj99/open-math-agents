import OMAStatements.S_mo_482122

-- Problem: Laplace spectrum on $U(n)$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_482122.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Mo482122

open Matrix

lemma star_mul_self_of_norm (z : ℂ) (h : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h]
  simp

lemma mul_star_self_of_norm (z : ℂ) (h : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]
  exact star_mul_self_of_norm z h

lemma smul_mem {n : ℕ} (w : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c * star c = 1)
    (hw : w ∈ Matrix.unitaryGroup (Fin n) ℂ) : c • w ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hw ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw, hc, one_smul]

lemma norm_det {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖U.det‖ = 1 := by
  rw [Matrix.mem_unitaryGroup_iff] at hU
  have h := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one] at h
  have h2 := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg U.det]

end Mo482122

theorem OMA.solution : type_of% @OMA.S_mo_482122.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w z hw hz
    refine Mo482122.smul_mem w (star z) ?_ hw.1
    rw [star_star]
    exact Mo482122.star_mul_self_of_norm z hz
  · intro w w' z z'
    unfold OMA.S_mo_482122.ψ
    rw [star_mul', Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · intro U hU
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (U.det)⁻¹ (show 0 < n by omega)
    have hd : ‖U.det‖ = 1 := Mo482122.norm_det U hU
    have hd0 : U.det ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hd
      exact zero_ne_one hd
    have hzn : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_inv, hd, inv_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp h1
    refine ⟨z • U, z, ⟨Mo482122.smul_mem U z (Mo482122.mul_star_self_of_norm z hzn) hU, ?_⟩,
      hzn, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, hz]
      exact inv_mul_cancel₀ hd0
    · show star z • z • U = U
      rw [smul_smul, Mo482122.star_mul_self_of_norm z hzn, one_smul]
  · intro w z hw hz
    constructor
    · intro h
      have hw' : w = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        rw [← h]
        show w = z • star z • w
        rw [smul_smul, Mo482122.mul_star_self_of_norm z hz, one_smul]
      refine ⟨?_, hw'⟩
      have h2 := hw.2
      rw [hw', Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h2
      exact h2
    · rintro ⟨-, rfl⟩
      show star z • z • (1 : Matrix (Fin n) (Fin n) ℂ) = 1
      rw [smul_smul, Mo482122.star_mul_self_of_norm z hz, one_smul]
