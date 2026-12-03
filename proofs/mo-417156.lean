import OMAStatements.S_mo_417156

-- Problem: Distance and initial velocity of the shortest path along a smooth curve in a manifold
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_417156.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS417156

theorem aux (x q : ℝ → ℝ) (t dx dq : ℝ)
    (hx : HasDerivAt x dx t) (hq : HasDerivAt q dq t) (h : 0 < q t) :
    HasDerivAt (fun s => x s / Real.sqrt (q s))
      ((dx * Real.sqrt (q t) - x t * (dq / (2 * Real.sqrt (q t)))) / (Real.sqrt (q t)) ^ 2) t :=
  hx.div (hq.sqrt h.ne') (Real.sqrt_pos.mpr h).ne'

theorem dq (x y : ℝ → ℝ) (t dx dy : ℝ)
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => (x s) ^ 2 + (y s) ^ 2) (2 * x t * dx + 2 * y t * dy) t := by
  have h1 : HasDerivAt (fun s => (x s) ^ 2) (2 * x t * dx) t := by
    have := hx.mul hx
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun s => by simp [pow_two]
  have h2 : HasDerivAt (fun s => (y s) ^ 2) (2 * y t * dy) t := by
    have := hy.mul hy
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun s => by simp [pow_two]
  exact h1.add h2

end LTS417156

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy h r dr
  have hq := LTS417156.dq x y t dx dy hx hy
  refine ⟨LTS417156.aux x (fun s => (x s) ^ 2 + (y s) ^ 2) t dx _ hx hq h,
    LTS417156.aux y (fun s => (x s) ^ 2 + (y s) ^ 2) t dy _ hy hq h, ?_⟩
  show (x t / Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) ^ 2
    + (y t / Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) ^ 2 = 1
  rw [div_pow, div_pow, Real.sq_sqrt h.le, ← add_div, div_self h.ne']
