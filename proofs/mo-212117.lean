import OMAStatements.S_mo_212117

-- Problem: Writing the quotient of solutions of linear ODEs as the solution of a nonlinear ODE
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_212117.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hY'
  obtain ⟨u, hu⟩ := hY'
  have hinv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (Y t) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have h1 : HasDerivAt (fun s => Ring.inverse (Y s))
      (-((↑u⁻¹ : R) * (B t * Y t) * ↑u⁻¹)) t := by
    have h := hinv.comp_hasDerivAt t hY
    simp at h
    exact h
  have h2 := hX.mul h1
  have key : (↑u⁻¹ : R) * (B t * Y t) * ↑u⁻¹ = ↑u⁻¹ * B t := by
    rw [← hu]
    simp [mul_assoc]
  rw [key] at h2
  have hval : A t * (X t * Ring.inverse (Y t)) - X t * Ring.inverse (Y t) * B t
      = A t * X t * Ring.inverse (Y t) + X t * -((↑u⁻¹ : R) * B t) := by
    rw [← hu, Ring.inverse_unit]
    simp [mul_assoc, sub_eq_add_neg]
  rw [hval]
  exact h2
