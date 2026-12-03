import OMAStatements.S_mo_355256

-- Problem: First Dirichlet eigenvalue below second Neumann eigenvalue?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_355256.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo355256

theorem hk (k x : ℝ) : HasDerivAt (fun x : ℝ => k * x) k x := by
  have h := (hasDerivAt_id x).const_mul k
  rw [mul_one] at h
  exact h

theorem du (k : ℝ) :
    deriv (fun x : ℝ => Real.sin (k * x)) = fun x => k * Real.cos (k * x) := by
  funext x
  rw [(hk k x).sin.deriv]
  ring

theorem dv (k : ℝ) :
    deriv (fun x : ℝ => Real.cos (k * x)) = fun x => -(k * Real.sin (k * x)) := by
  funext x
  rw [(hk k x).cos.deriv]
  ring

theorem ddu (k x : ℝ) :
    deriv (deriv (fun x : ℝ => Real.sin (k * x))) x = -(k ^ 2) * Real.sin (k * x) := by
  rw [du, ((hk k x).cos.const_mul k).deriv]
  ring

theorem ddv (k x : ℝ) :
    deriv (deriv (fun x : ℝ => Real.cos (k * x))) x = -(k ^ 2) * Real.cos (k * x) := by
  rw [dv]
  have h : HasDerivAt (fun x : ℝ => -(k * Real.sin (k * x)))
      (-(k * (Real.cos (k * x) * k))) x := ((hk k x).sin.const_mul k).neg
  rw [h.deriv]
  ring

end Mo355256

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL
  have hLne : L ≠ 0 := hL.ne'
  have e1 : Real.pi / L * L = Real.pi := div_mul_cancel₀ _ hLne
  have e2 : Real.pi / L * (L / 2) = Real.pi / 2 := by field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Real.sin (Real.pi / L * 0) = 0
    rw [mul_zero, Real.sin_zero]
  · show Real.sin (Real.pi / L * L) = 0
    rw [e1, Real.sin_pi]
  · show Real.sin (Real.pi / L * (L / 2)) = 1
    rw [e2, Real.sin_pi_div_two]
  · show deriv (fun x : ℝ => Real.cos (Real.pi / L * x)) 0 = 0
    rw [Mo355256.dv]
    show -(Real.pi / L * Real.sin (Real.pi / L * 0)) = 0
    rw [mul_zero, Real.sin_zero, mul_zero, neg_zero]
  · show deriv (fun x : ℝ => Real.cos (Real.pi / L * x)) L = 0
    rw [Mo355256.dv]
    show -(Real.pi / L * Real.sin (Real.pi / L * L)) = 0
    rw [e1, Real.sin_pi, mul_zero, neg_zero]
  · show Real.cos (Real.pi / L * 0) = 1
    rw [mul_zero, Real.cos_zero]
  · intro x
    exact Mo355256.ddu _ x
  · intro x
    exact Mo355256.ddv _ x
