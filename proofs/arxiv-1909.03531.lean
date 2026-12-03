import OMAStatements.S_arxiv_1909_03531

-- Problem: (GL_k x S_n)-modules and nabla of hook-indexed Schur functions
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_1909_03531.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace HookDeriv

open Polynomial Matrix

/-- The derivative of a determinant of polynomials is the sum over the columns of the
determinant with that column differentiated. -/
theorem derivative_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R[X]) :
    derivative M.det =
      ∑ j, (M.updateCol j (fun i => derivative (M i j))).det := by
  simp only [Matrix.det_apply', map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_intCast, zero_mul, zero_add,
    Polynomial.derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
  · rw [Matrix.updateCol_self]

open OMA.S_arxiv_1909_03531 in
/-- The determinant obtained from column `j` after differentiation and evaluation. -/
theorem column_term (n : ℕ) (a : ℕ) (x θ : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℚ)
    (j : Fin n) :
    ((hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X)
        (fun i => Polynomial.C (θ i)) a).updateCol j
        (fun i => derivative (hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X)
          (fun i => Polynomial.C (θ i)) a i j))).det.eval 0 =
      if j.val = a + 1 then
        ((a + 1 : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) * (hookMatrix x θ (a + 1)).det
      else 0 := by
  have hev : ∀ p : (MvPolynomial (Fin n ⊕ Fin n) ℚ)[X],
      p.eval 0 = Polynomial.evalRingHom 0 p := fun p => rfl
  rw [hev, RingHom.map_det]
  have hN : (Polynomial.evalRingHom (0 : MvPolynomial (Fin n ⊕ Fin n) ℚ)).mapMatrix
      ((hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X)
        (fun i => Polynomial.C (θ i)) a).updateCol j
        (fun i => derivative (hookMatrix (fun i => Polynomial.C (x i) + Polynomial.X)
          (fun i => Polynomial.C (θ i)) a i j))) =
      (hookMatrix x θ a).updateCol j
        (((exponent a j.val : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℚ) •
          (fun i => if j.val = 0 then 0 else x i ^ (exponent a j.val - 1))) := by
    ext i k
    by_cases hk : k = j
    · subst hk
      by_cases h0 : k.val = 0
      · simp [hookMatrix, h0]
      · simp [hookMatrix, h0, Polynomial.derivative_pow]
    · by_cases h0 : k.val = 0
      · simp [hookMatrix, h0, hk, Matrix.updateCol_ne]
      · simp [hookMatrix, h0, hk, Matrix.updateCol_ne]
  rw [hN, Matrix.det_updateCol_smul]
  by_cases h0 : j.val = 0
  · have hne : j.val ≠ a + 1 := by omega
    rw [if_neg hne, Matrix.det_eq_zero_of_column_eq_zero j, mul_zero]
    intro i
    simp [h0]
  by_cases he : exponent a j.val = 0
  · have hne : j.val ≠ a + 1 := by
      intro h
      rw [h] at he
      simp [exponent] at he
    rw [if_neg hne, he]
    simp
  by_cases hj : j.val = a + 1
  · rw [if_pos hj]
    have hexp : exponent a j.val = a + 1 := by simp [exponent, hj]
    rw [hexp]
    congr 1
    congr 1
    ext i k
    by_cases hk : k = j
    · subst hk
      simp [hookMatrix, exponent, hj]
    · have hkv : k.val ≠ a + 1 := fun h => hk (Fin.ext (h.trans hj.symm))
      rw [Matrix.updateCol_ne hk]
      by_cases hk0 : k.val = 0
      · simp [hookMatrix, hk0]
      · have : exponent a k.val = exponent (a + 1) k.val := by
          unfold exponent
          split_ifs <;> omega
        simp [hookMatrix, hk0, this]
  · rw [if_neg hj]
    have hjn := j.isLt
    have hk : (⟨j.val - 1, by omega⟩ : Fin n) ≠ j := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have hexp : exponent a (j.val - 1) = exponent a j.val - 1 ∧ j.val - 1 ≠ 0 := by
      unfold exponent at he ⊢
      split_ifs at he ⊢ <;> omega
    have hcol : (fun i => if j.val = 0 then 0 else x i ^ (exponent a j.val - 1)) =
        fun i => hookMatrix x θ a i ⟨j.val - 1, by omega⟩ := by
      funext i
      simp [hookMatrix, h0, hexp.1, hexp.2]
    rw [hcol, Matrix.det_updateCol_eq_zero hk, mul_zero]

end HookDeriv

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main := by
  intro n a x θ M
  rw [HookDeriv.derivative_det, Polynomial.eval_finsetSum]
  simp only [M, HookDeriv.column_term]
  by_cases h : a.val + 1 < n
  · rw [if_pos h, Finset.sum_eq_single (⟨a.val + 1, h⟩ : Fin n)]
    · simp
    · intro b _ hb
      have : b.val ≠ a.val + 1 := fun hh => hb (Fin.ext hh)
      rw [if_neg this]
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : b.val ≠ a.val + 1 := by
      have := b.isLt
      omega
    rw [if_neg this]
