import OMAStatements.S_mo_351081

-- Problem: Pointwise vs. local homotopy equivalences of continuous and smooth complexes of real vector bundles
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_351081.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO351081

/-- The multiplier in degree `n`: it vanishes exactly at `1 / (|n| + 1)`. -/
noncomputable def F (n : ℤ) (x : ℝ) : ℝ := x - 1 / ((n.natAbs : ℝ) + 1)

theorem F_smooth (n : ℤ) : ContDiff ℝ ⊤ (F n) := by
  unfold F
  exact contDiff_id.sub contDiff_const

theorem F_zero_ne (n : ℤ) : F n 0 ≠ 0 := by
  unfold F
  have h : (0 : ℝ) < 1 / ((n.natAbs : ℝ) + 1) := by positivity
  linarith

theorem F_root (m : ℕ) : F (m : ℤ) (1 / ((m : ℝ) + 1)) = 0 := by
  unfold F
  simp

end MO351081

theorem OMA.solution : type_of% @OMA.S_mo_351081.main := by
  refine ⟨MO351081.F, MO351081.F_smooth, ?_, ?_⟩
  · refine ⟨fun n => (MO351081.F n 0)⁻¹, fun n => ⟨?_, ?_⟩⟩
    · exact inv_mul_cancel₀ (MO351081.F_zero_ne n)
    · exact mul_inv_cancel₀ (MO351081.F_zero_ne n)
  · intro U hU h0 hE
    obtain ⟨g, -, hg⟩ := hE
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hx : (1 / ((m : ℝ) + 1)) ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact hm
    have h1 := (hg (m : ℤ) _ hx).1
    rw [MO351081.F_root m, mul_zero] at h1
    exact zero_ne_one h1
