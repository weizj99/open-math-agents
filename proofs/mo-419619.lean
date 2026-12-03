import OMAStatements.S_mo_419619

-- Problem: On the convergence of the spectral decomposition of a harmonic function
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_419619.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo419619

open Real OMA.S_mo_419619

lemma hasDeriv1 (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => √(2 / π) * sin (m * s)) (√(2 / π) * (cos (m * t) * m)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (m : ℝ) * s) m t := by
    simpa using (hasDerivAt_id t).const_mul (m : ℝ)
  exact (h1.sin).const_mul _

lemma hasDeriv2 (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => √(2 / π) * (cos (m * s) * m))
      (√(2 / π) * (-sin (m * t) * m * m)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (m : ℝ) * s) m t := by
    simpa using (hasDerivAt_id t).const_mul (m : ℝ)
  exact ((h1.cos).mul_const (m : ℝ)).const_mul _

lemma deriv1 (m : ℕ) (y : ℝ) :
    (fun t => deriv (fun s => mode m s y) t) = fun t => √(2 / π) * (cos (m * t) * m) := by
  funext t
  exact (hasDeriv1 m t).deriv

lemma lap_eq (m : ℕ) (x y : ℝ) :
    -lap (mode m) x y = (m : ℝ) ^ 2 * mode m x y := by
  unfold lap
  have h2 : deriv (deriv (mode m x)) y = 0 := by
    have h : deriv (mode m x) = fun _ => 0 := by
      funext z
      unfold mode
      simp
    rw [h]
    simp
  rw [h2, deriv1 m y, (hasDeriv2 m x).deriv]
  unfold mode
  ring

lemma int_sin_sq (m : ℕ) (hm : 0 < m) : ∫ x in (0 : ℝ)..π, sin (m * x) ^ 2 = π / 2 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := π) (fun u => sin u ^ 2) hm'
  rw [h, integral_sin_sq, mul_zero, sin_zero, Real.sin_nat_mul_pi, smul_eq_mul]
  field_simp
  ring

lemma norm_eq (m : ℕ) (hm : 0 < m) :
    (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..1, (mode m x y) ^ 2) = 1 := by
  have h : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (mode m x y) ^ 2) = (2 / π) * sin (m * x) ^ 2 := by
    intro x
    unfold mode
    rw [intervalIntegral.integral_const, mul_pow, Real.sq_sqrt (by positivity)]
    simp
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, int_sin_sq m hm]
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp

lemma pairing_eq (m : ℕ) : pairing (mode m) = -(√(2 / π) * m) := by
  unfold pairing
  have h : ∀ y : ℝ, deriv (fun x => mode m x y) 0 = √(2 / π) * m := by
    intro y
    have := (hasDeriv1 m 0).deriv
    simp only [mul_zero, cos_zero, one_mul] at this
    exact this
  simp_rw [h]
  rw [intervalIntegral.integral_const]
  simp

end Mo419619

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_419619.main := by
  refine ⟨fun m hm => ⟨fun x y => rfl, fun y => ⟨?_, ?_⟩,
    fun x y => Mo419619.lap_eq m x y, Mo419619.norm_eq m hm⟩, ?_⟩
  · simp [OMA.S_mo_419619.mode]
  · simp [OMA.S_mo_419619.mode, Real.sin_nat_mul_pi]
  · rintro ⟨C, hC⟩
    have hc : 0 < √(2 / π) := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt (C / √(2 / π))
    have h := hC (n + 1) (Nat.succ_pos n)
    rw [Mo419619.pairing_eq, abs_neg, abs_of_nonneg (by positivity)] at h
    have h2 : C / √(2 / π) < ((n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    rw [div_lt_iff₀ hc] at h2
    linarith
