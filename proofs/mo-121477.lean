import OMAStatements.S_mo_121477

-- Problem: Find minimum-area ellipse enclosing a set of ellipses, all centered at the origin
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_121477.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo121477

open Matrix MeasureTheory
open scoped Matrix

/-- The quadratic form of `1 - Aᵀ H A`. -/
theorem key (H A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((1 - Aᵀ * H * A) *ᵥ x) = x ⬝ᵥ x - (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) := by
  rw [sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

theorem part1 (H A : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsHermitian) :
    (A.mulVec '' OMA.S_mo_121477.ellipse 1 ⊆ OMA.S_mo_121477.ellipse H) ↔
      (1 - Aᵀ * H * A).PosSemidef := by
  constructor
  · intro h
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · have h1 : Hᵀ = H := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact hH
      change (1 - Aᵀ * H * A)ᴴ = 1 - Aᵀ * H * A
      rw [conjTranspose_eq_transpose_of_trivial]
      simp [Matrix.transpose_sub, Matrix.transpose_mul, h1, Matrix.mul_assoc]
    · intro x
      rw [star_trivial, key]
      have hn : 0 ≤ x ⬝ᵥ x := by
        rw [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
      rcases hn.eq_or_lt with h0 | hpos
      · have hx : x = 0 := dotProduct_self_eq_zero.mp h0.symm
        simp [hx]
      · have hs : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hpos
        have hss : Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x) = x ⬝ᵥ x := Real.mul_self_sqrt hn
        have hy : ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) ∈ OMA.S_mo_121477.ellipse 1 := by
          change ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
            ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x)) ≤ 1
          rw [one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          apply le_of_eq
          field_simp
          linarith
        have h2 := h ⟨_, hy, rfl⟩
        change (A *ᵥ ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x)) ⬝ᵥ
          (H *ᵥ (A *ᵥ ((Real.sqrt (x ⬝ᵥ x))⁻¹ • x))) ≤ 1 at h2
        rw [mulVec_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul] at h2
        have h3 : (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) =
            (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x)) *
              ((Real.sqrt (x ⬝ᵥ x))⁻¹ * ((Real.sqrt (x ⬝ᵥ x))⁻¹ *
                ((A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x))))) := by
          field_simp
        have h4 : (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ x := by
          rw [h3]
          calc _ ≤ (Real.sqrt (x ⬝ᵥ x) * Real.sqrt (x ⬝ᵥ x)) * 1 :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = x ⬝ᵥ x := by rw [mul_one, hss]
        linarith
  · rintro h _ ⟨x, hx, rfl⟩
    have h1 := h.dotProduct_mulVec_nonneg x
    rw [star_trivial, key] at h1
    change x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ≤ 1 at hx
    rw [one_mulVec] at hx
    change (A *ᵥ x) ⬝ᵥ (H *ᵥ (A *ᵥ x)) ≤ 1
    linarith

/-- Explicit Cholesky factorization of a positive definite 2 x 2 matrix. -/
theorem chol (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ, H = Bᵀ * B := by
  have hsym : H 1 0 = H 0 1 := by
    have h1 : Hᵀ = H := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hH.isHermitian
    have := congrFun (congrFun h1 0) 1
    simpa using this
  have hdet : 0 < H 0 0 * H 1 1 - H 0 1 * H 0 1 := by
    have := hH.det_pos
    rwa [Matrix.det_fin_two, hsym] at this
  have ha0 : 0 ≤ H 0 0 := by
    have := hH.posSemidef.dotProduct_mulVec_nonneg ![1, 0]
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using this
  have ha : 0 < H 0 0 := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h] at hdet
      nlinarith [mul_self_nonneg (H 0 1)]
    · exact h
  have hd : 0 < (H 0 0 * H 1 1 - H 0 1 * H 0 1) / H 0 0 := div_pos hdet ha
  have hsa : Real.sqrt (H 0 0) * Real.sqrt (H 0 0) = H 0 0 := Real.mul_self_sqrt ha.le
  have hsd := Real.mul_self_sqrt hd.le
  have hsa0 : Real.sqrt (H 0 0) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have e01 : H 0 1 = Real.sqrt (H 0 0) * (H 0 1 / Real.sqrt (H 0 0)) := by
    field_simp
  have e11 : H 1 1 = (H 0 1 / Real.sqrt (H 0 0)) * (H 0 1 / Real.sqrt (H 0 0)) +
      Real.sqrt ((H 0 0 * H 1 1 - H 0 1 * H 0 1) / H 0 0) *
        Real.sqrt ((H 0 0 * H 1 1 - H 0 1 * H 0 1) / H 0 0) := by
    rw [hsd, div_mul_div_comm, hsa]
    field_simp
    ring
  refine ⟨!![Real.sqrt (H 0 0), H 0 1 / Real.sqrt (H 0 0); 0,
    Real.sqrt ((H 0 0 * H 1 1 - H 0 1 * H 0 1) / H 0 0)], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    simp
    linarith
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    simp
    linarith
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    simp
    linarith
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    simp
    linarith

theorem part2 (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.PosDef) :
    volume (OMA.S_mo_121477.ellipse H) =
      ENNReal.ofReal ((Real.sqrt H.det)⁻¹) * volume (OMA.S_mo_121477.ellipse 1) := by
  obtain ⟨B, hB⟩ := chol H hH
  have hdet : H.det = B.det ^ 2 := by
    rw [hB, det_mul, det_transpose, sq]
  have hB0 : B.det ≠ 0 := by
    intro h0
    have := hH.det_pos
    rw [hdet, h0] at this
    simp at this
  have hset : OMA.S_mo_121477.ellipse H =
      (Matrix.toLin' B) ⁻¹' OMA.S_mo_121477.ellipse 1 := by
    ext x
    change x ⬝ᵥ (H *ᵥ x) ≤ 1 ↔
      (Matrix.toLin' B x) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Matrix.toLin' B x)) ≤ 1
    rw [Matrix.toLin'_apply, one_mulVec, hB, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
  rw [hset, Measure.addHaar_preimage_linearMap volume
    (by rw [LinearMap.det_toLin']; exact hB0), LinearMap.det_toLin', hdet,
    Real.sqrt_sq_eq_abs, abs_inv]

end Mo121477

theorem OMA.solution : type_of% @OMA.S_mo_121477.main := by
  intro H hH
  exact ⟨fun A => Mo121477.part1 H A hH.isHermitian, Mo121477.part2 H hH⟩
