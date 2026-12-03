import OMAStatements.S_mo_268475

-- Problem: About the representation theory of $SL_2$ in positive characteristic
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_268475.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi

-- phi = the middle coefficient (of e0 e1). In characteristic 2 the polarisation
-- q(x+y) - q(x) - q(y) = beta * (x0 y1 + x1 y0) is an alternating form, which
-- SL_2 preserves, so beta is invariant.

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun φ : (Fin 3 → k) →ₗ[k] k => φ (fun _ => (1 : k))) h
    simp at h'
  · intro g f f' h
    have h2 : (2 : k) = 0 := CharP.ofNat_eq_zero k 2
    have hdet := g.det_coe
    rw [Matrix.det_fin_two] at hdet
    have e1 := h ![1, 0]
    have e2 := h ![0, 1]
    have e3 := h ![1, 1]
    simp only [OMA.S_mo_268475.quad, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, zero_add, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at e1 e2 e3
    show f' 1 = f 1
    linear_combination e3 - e1 - e2
      + (f 0 * (g : Matrix (Fin 2) (Fin 2) k) 0 0 * (g : Matrix (Fin 2) (Fin 2) k) 1 0
        + f 2 * (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 1
        + f 1 * (g : Matrix (Fin 2) (Fin 2) k) 0 1 * (g : Matrix (Fin 2) (Fin 2) k) 1 0) * h2
      + f 1 * hdet
