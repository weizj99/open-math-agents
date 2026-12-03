import OMAStatements.S_mo_485209

-- Problem: Solution to delay differential equation with periodic modulation?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_485209.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_485209 Set

namespace Mo485209

theorem phase_hasDerivAt (Ω t : ℝ) :
    HasDerivAt (phase Ω) (Complex.I * (Real.cos (Ω * t) : ℂ)) t := by
  have hc : Continuous (fun s : ℝ => Complex.I * (Real.cos (Ω * s) : ℂ)) := by fun_prop
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem phase_continuous (Ω : ℝ) : Continuous (phase Ω) :=
  continuous_iff_continuousAt.2 fun t => (phase_hasDerivAt Ω t).continuousAt

theorem forcing_continuous (k : ℝ) : Continuous (forcing k) := by
  unfold forcing
  fun_prop

/-- The integrand of the quadrature defining the next step. -/
noncomputable def integrand (Ω Γ d k : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  Complex.exp (phase Ω s) * (forcing k s - (Γ : ℂ) * step Ω Γ d k n (s - d))

theorem step_succ (Ω Γ d k : ℝ) (n : ℕ) (t : ℝ) :
    step Ω Γ d k (n + 1) t =
      Complex.exp (-phase Ω t) * ∫ s in (0:ℝ)..max t 0, integrand Ω Γ d k n s := rfl

theorem integrand_continuous (Ω Γ d k : ℝ) (n : ℕ) (h : Continuous (step Ω Γ d k n)) :
    Continuous (integrand Ω Γ d k n) := by
  have h1 := phase_continuous Ω
  have h2 := forcing_continuous k
  unfold integrand
  fun_prop

theorem primitive_hasDerivAt (Ω Γ d k : ℝ) (n : ℕ) (h : Continuous (step Ω Γ d k n)) (u : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ s in (0:ℝ)..u, integrand Ω Γ d k n s)
      (integrand Ω Γ d k n u) u :=
  ((integrand_continuous Ω Γ d k n h).integral_hasStrictDerivAt 0 u).hasDerivAt

theorem step_continuous (Ω Γ d k : ℝ) : ∀ n, Continuous (step Ω Γ d k n)
  | 0 => by
    show Continuous (fun _ : ℝ => (0:ℂ))
    exact continuous_const
  | n + 1 => by
    have ih := step_continuous Ω Γ d k n
    have hF : Continuous (fun u : ℝ => ∫ s in (0:ℝ)..u, integrand Ω Γ d k n s) :=
      continuous_iff_continuousAt.2 fun u => (primitive_hasDerivAt Ω Γ d k n ih u).continuousAt
    have hfun : step Ω Γ d k (n+1) = fun t =>
        Complex.exp (-phase Ω t) * ∫ s in (0:ℝ)..max t 0, integrand Ω Γ d k n s := rfl
    rw [hfun]
    have hp := phase_continuous Ω
    exact (Complex.continuous_exp.comp hp.neg).mul
      (hF.comp (continuous_id.max continuous_const))

theorem step_nonpos (Ω Γ d k : ℝ) (n : ℕ) (t : ℝ) (ht : t ≤ 0) : step Ω Γ d k n t = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [step_succ, max_eq_right ht, intervalIntegral.integral_same, mul_zero]

theorem step_stable (Ω Γ d k : ℝ) (hd : 0 < d) :
    ∀ (n : ℕ) (s : ℝ), s ≤ n * d → step Ω Γ d k (n + 1) s = step Ω Γ d k n s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hs0 : s ≤ 0 := by simpa using hs
    rw [step_nonpos Ω Γ d k _ s hs0, step_nonpos Ω Γ d k _ s hs0]
  | succ n ih =>
    intro s hs
    rw [step_succ, step_succ]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    have hx2 : x ≤ max s 0 := by
      rw [uIcc_of_le (le_max_right s 0)] at hx
      exact hx.2
    have hnd : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) * d := by positivity
    have hx3 : x ≤ ((n + 1 : ℕ) : ℝ) * d := hx2.trans (max_le hs hnd)
    have hx4 : x - d ≤ (n : ℝ) * d := by
      push_cast at hx3
      linarith
    show integrand Ω Γ d k (n + 1) x = integrand Ω Γ d k n x
    unfold integrand
    rw [ih (x - d) hx4]

theorem step_stable_le (Ω Γ d k : ℝ) (hd : 0 < d) (n m : ℕ) (hnm : n ≤ m) (s : ℝ)
    (hs : s ≤ n * d) : step Ω Γ d k m s = step Ω Γ d k n s := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]
    apply step_stable Ω Γ d k hd
    have : (n : ℝ) * d ≤ (m : ℝ) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hd.le
    linarith

theorem le_ceil_mul (d : ℝ) (hd : 0 < d) (s : ℝ) : s ≤ (⌈s / d⌉₊ : ℝ) * d :=
  (div_le_iff₀ hd).1 (Nat.le_ceil (s / d))

theorem solution_eq_step (Ω Γ d k : ℝ) (hd : 0 < d) (M : ℕ) (s : ℝ) (hs : s ≤ M * d) :
    solution Ω Γ d k s = step Ω Γ d k M s := by
  unfold solution
  have h1 := le_ceil_mul d hd s
  rcases le_total M (⌈s / d⌉₊ + 1) with h | h
  · exact step_stable_le Ω Γ d k hd M _ h s hs
  · refine (step_stable_le Ω Γ d k hd _ M h s ?_).symm
    push_cast
    linarith

theorem step_hasDerivWithinAt (Ω Γ d k : ℝ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (step Ω Γ d k (n + 1))
      (-(Complex.I * (Real.cos (Ω * t) : ℂ)) * step Ω Γ d k (n + 1) t +
        (forcing k t - (Γ : ℂ) * step Ω Γ d k n (t - d))) (Ici 0) t := by
  have hE : HasDerivAt (fun t : ℝ => Complex.exp (-phase Ω t))
      (Complex.exp (-phase Ω t) * (-(Complex.I * (Real.cos (Ω * t) : ℂ)))) t :=
    (phase_hasDerivAt Ω t).neg.cexp
  have hI := primitive_hasDerivAt Ω Γ d k n (step_continuous Ω Γ d k n) t
  have h1 : Complex.exp (-phase Ω t) * Complex.exp (phase Ω t) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hG : HasDerivAt
      (fun t : ℝ => Complex.exp (-phase Ω t) * ∫ s in (0:ℝ)..t, integrand Ω Γ d k n s)
      (-(Complex.I * (Real.cos (Ω * t) : ℂ)) * step Ω Γ d k (n + 1) t +
        (forcing k t - (Γ : ℂ) * step Ω Γ d k n (t - d))) t := by
    refine (hE.mul hI).congr_deriv ?_
    rw [step_succ, max_eq_left ht]
    unfold integrand
    linear_combination (forcing k t - (Γ : ℂ) * step Ω Γ d k n (t - d)) * h1
  refine hG.hasDerivWithinAt.congr ?_ ?_
  · intro x hx
    rw [step_succ, max_eq_left hx]
  · rw [step_succ, max_eq_left ht]

theorem solution_solves (Ω Γ d k : ℝ) (hd : 0 < d) : Solves Ω Γ d k (solution Ω Γ d k) := by
  constructor
  · rw [solution_eq_step Ω Γ d k hd 0 0 (by simp)]
    rfl
  · intro t ht
    have ht0 : (0:ℝ) ≤ t := ht
    have hN := le_ceil_mul d hd t
    have hstep := step_hasDerivWithinAt Ω Γ d k (⌈t / d⌉₊ + 1) t ht0
    have hsol : ∀ s : ℝ, s ≤ ((⌈t / d⌉₊ + 1 + 1 : ℕ) : ℝ) * d →
        solution Ω Γ d k s = step Ω Γ d k (⌈t / d⌉₊ + 1 + 1) s :=
      fun s hs => solution_eq_step Ω Γ d k hd _ s hs
    have htM : t < ((⌈t / d⌉₊ + 1 + 1 : ℕ) : ℝ) * d := by
      push_cast
      linarith
    have hev : solution Ω Γ d k =ᶠ[nhdsWithin t (Ici 0)] step Ω Γ d k (⌈t / d⌉₊ + 1 + 1) := by
      have hmem : Iio (((⌈t / d⌉₊ + 1 + 1 : ℕ) : ℝ) * d) ∈ nhdsWithin t (Ici 0) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htM)
      filter_upwards [hmem] with s hs
      exact hsol s (le_of_lt hs)
    refine (hstep.congr_of_eventuallyEq hev (hsol t htM.le)).congr_deriv ?_
    rw [hsol t htM.le]
    have hite : (if d ≤ t then solution Ω Γ d k (t - d) else 0) =
        step Ω Γ d k (⌈t / d⌉₊ + 1) (t - d) := by
      split_ifs with hdt
      · apply solution_eq_step Ω Γ d k hd
        push_cast
        linarith
      · rw [step_nonpos]
        linarith
    rw [hite]
    ring

theorem unique_upto (Ω Γ d k : ℝ) (hd : 0 < d) (f : ℝ → ℂ) (hf : Solves Ω Γ d k f) :
    ∀ (n : ℕ), ∀ t ∈ Icc (0:ℝ) (n * d), f t = solution Ω Γ d k t := by
  have hS := solution_solves Ω Γ d k hd
  intro n
  induction n with
  | zero =>
    intro t ht
    have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
    rw [ht0, hf.1, hS.1]
  | succ n ih =>
    have hder : ∀ x ∈ Icc (0:ℝ) (((n + 1 : ℕ) : ℝ) * d),
        HasDerivWithinAt
          (fun y : ℝ => Complex.exp (phase Ω y) * (f y - solution Ω Γ d k y)) 0 (Ici 0) x := by
      intro x hx
      have hx0 : x ∈ Ici (0:ℝ) := hx.1
      have hite : (if d ≤ x then f (x - d) else 0) =
          (if d ≤ x then solution Ω Γ d k (x - d) else 0) := by
        split_ifs with hdx
        · apply ih
          have := hx.2
          push_cast at this
          constructor <;> linarith
        · rfl
      have hsub : HasDerivWithinAt (fun y : ℝ => f y - solution Ω Γ d k y)
          (-(Complex.I * (Real.cos (Ω * x) : ℂ)) * (f x - solution Ω Γ d k x)) (Ici 0) x := by
        refine ((hf.2 x hx0).sub (hS.2 x hx0)).congr_deriv ?_
        rw [hite]
        ring
      have hE : HasDerivWithinAt (fun y : ℝ => Complex.exp (phase Ω y))
          (Complex.exp (phase Ω x) * (Complex.I * (Real.cos (Ω * x) : ℂ))) (Ici 0) x :=
        (phase_hasDerivAt Ω x).cexp.hasDerivWithinAt
      refine (hE.mul hsub).congr_deriv ?_
      ring
    have hcont : ContinuousOn
        (fun y : ℝ => Complex.exp (phase Ω y) * (f y - solution Ω Γ d k y))
        (Icc (0:ℝ) (((n + 1 : ℕ) : ℝ) * d)) :=
      fun x hx => (hder x hx).continuousWithinAt.mono Icc_subset_Ici_self
    have hconst := constant_of_has_deriv_right_zero hcont
      (fun x hx => (hder x (Ico_subset_Icc_self hx)).mono (Ici_subset_Ici.2 hx.1))
    intro t ht
    have h0 := hconst t ht
    simp only [hf.1, hS.1, sub_self, mul_zero] at h0
    have h1 : f t - solution Ω Γ d k t = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (Complex.exp_ne_zero _)
      · exact h
    exact sub_eq_zero.1 h1

end Mo485209

theorem OMA.solution : type_of% @OMA.S_mo_485209.main := by
  intro Ω Γ d k hd
  refine ⟨Mo485209.solution_solves Ω Γ d k hd, ?_⟩
  intro f hf t ht
  have ht0 : (0:ℝ) ≤ t := ht
  exact Mo485209.unique_upto Ω Γ d k hd f hf ⌈t / d⌉₊ t ⟨ht0, Mo485209.le_ceil_mul d hd t⟩
