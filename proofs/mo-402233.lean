import OMAStatements.S_mo_402233

-- Problem: Is there a closed form of $ \displaystyle \sum_{k=0}^{\infty}{\frac{\phi^{xk}}{k!_F}}$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_402233.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

namespace GoldenFib

open OMA.S_mo_402233

theorem phi_sq : φ ^ 2 = φ + 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold φ
  linear_combination h / 4

theorem phi_pow (m : ℕ) : φ ^ (m + 1) = (Nat.fib (m + 1) : ℝ) * φ + (Nat.fib m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hf : (Nat.fib (m + 1 + 1) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [hf]
    linear_combination φ * ih + (Nat.fib (m + 1) : ℝ) * phi_sq

end GoldenFib

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h 1 le_rfl
    have e1 : OMA.S_mo_402233.F 1 = 1 := by simp [OMA.S_mo_402233.F]
    have e0 : OMA.S_mo_402233.F (1 - 1) = 1 := by simp [OMA.S_mo_402233.F]
    rw [e1, e0] at h1
    linarith
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h := GoldenFib.phi_pow (m + 1)
    simp only [OMA.S_mo_402233.F, Nat.add_sub_cancel]
    exact h
