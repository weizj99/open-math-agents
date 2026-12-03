import OMAStatements.S_mo_345156

-- Problem: What does one call a Morse function whose nondegenerate condition is relaxed?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_345156.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_345156 in
theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hd1 : ∀ x y : ℝ, HasDerivAt (fun t => f (t,y)) (4*x*(x^2+y^2)) x := by
    intro x y
    have e : (fun t => f (t,y)) = fun t : ℝ => (t*t+y*y)*(t*t+y*y) := by
      funext t; simp only [f]; ring
    rw [e]
    have a := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).add_const (y*y)
    exact (a.mul a).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hd2 : ∀ x y : ℝ, HasDerivAt (fun t => f (x,t)) (4*y*(x^2+y^2)) y := by
    intro x y
    have e : (fun t => f (x,t)) = fun t : ℝ => (x*x+t*t)*(x*x+t*t) := by
      funext t; simp only [f]; ring
    rw [e]
    have a := ((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_add (x*x)
    exact (a.mul a).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hz : ∀ x y : ℝ, x^2 + y^2 = 0 → x = 0 ∧ y = 0 := by
    intro x y h
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have h3 : deriv (fun x : ℝ => 4 * x^3) 0 = 0 := by
    rw [((hasDerivAt_pow 3 (0:ℝ)).const_mul (4:ℝ)).deriv]; simp
  refine ⟨?_, fun x y => ⟨hd1 x y, hd2 x y⟩, fun x y => ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩,
    fun x y => ⟨?_, ?_⟩, ?_, ?_⟩
  · have : f = fun p : ℝ × ℝ => (p.1^2+p.2^2)^2 := rfl
    rw [this]; fun_prop
  · show 0 ≤ (x^2+y^2)^2
    positivity
  · intro h
    exact hz x y (pow_eq_zero_iff two_ne_zero |>.mp h)
  · rintro ⟨rfl, rfl⟩; simp [f]
  · intro h
    show (x^2+y^2)^2 ≤ 1
    exact pow_le_one₀ (by positivity) h
  · intro h
    show (x^2+y^2)^2 = 1
    rw [h]; norm_num
  · rintro ⟨h1, h2⟩
    have e : 4*(x^2+y^2)^2 = x*(4*x*(x^2+y^2)) + y*(4*y*(x^2+y^2)) := by ring
    rw [h1, h2] at e
    have : (x^2+y^2)^2 = 0 := by linarith
    exact hz x y (pow_eq_zero_iff two_ne_zero |>.mp this)
  · rintro ⟨rfl, rfl⟩; simp
  · have e : (fun x => deriv (fun t => f (t,0)) x) = fun x : ℝ => 4 * x^3 := by
      funext x; rw [(hd1 x 0).deriv]; ring
    rw [e]; exact h3
  · have e : (fun y => deriv (fun t => f (0,t)) y) = fun y : ℝ => 4 * y^3 := by
      funext y; rw [(hd2 0 y).deriv]; ring
    rw [e]; exact h3
