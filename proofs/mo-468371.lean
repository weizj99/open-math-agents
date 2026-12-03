import OMAStatements.S_mo_468371

-- Problem: Simply connectedness of leaves of a foliation on an complex manifold
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_468371.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
The two fields do not commute: `[U, V] = (e^{2y} + 1) ∂/∂x`.  Test function `f = x`
at the origin: `U (V f) = e^{2y} = 1` while `V (U f) = -1`.
-/

namespace VectorFieldBracket

open OMA.S_mo_468371

theorem dx_fst (p : ℂ × ℂ) : dx (fun q : ℂ × ℂ => q.1) p = 1 := by
  simp [dx]

theorem dy_fst (p : ℂ × ℂ) : dy (fun q : ℂ × ℂ => q.1) p = 0 := by
  simp [dy]

theorem V_fst : V (fun q : ℂ × ℂ => q.1) = fun q => q.1 * Complex.exp q.2 := by
  funext p
  simp [V, dx_fst, dy_fst]

theorem U_fst : U (fun q : ℂ × ℂ => q.1) = fun q => Complex.exp q.2 := by
  funext p
  simp [U, dx_fst]

theorem UV_fst_origin : U (V (fun q : ℂ × ℂ => q.1)) (0, 0) = 1 := by
  rw [V_fst]
  simp [U, dx]

theorem VU_fst_origin : V (U (fun q : ℂ × ℂ => q.1)) (0, 0) = -1 := by
  rw [U_fst]
  simp [V, dx, dy]

end VectorFieldBracket

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468371.main) := by
  intro h
  have key := congrFun (h.1 (fun q : ℂ × ℂ => q.1) differentiable_fst) (0, 0)
  rw [VectorFieldBracket.UV_fst_origin, VectorFieldBracket.VU_fst_origin] at key
  norm_num at key
