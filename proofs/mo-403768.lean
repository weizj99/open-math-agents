import OMAStatements.S_mo_403768

-- Problem: Geometric characterisation of polynomials between normed spaces
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_403768.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo403768

open OMA.S_mo_403768

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The `j`-th derivative of the polynomial curve `s ↦ ∑ k ≤ n, s ^ k • c k`. -/
noncomputable def P (n : ℕ) (c : ℕ → Y) (j : ℕ) (s : ℝ) : Y :=
  ∑ k ∈ Finset.range (n + 1), ((k.descFactorial j : ℝ) * s ^ (k - j)) • c k

lemma P_hasDerivAt (n : ℕ) (c : ℕ → Y) (j : ℕ) (s : ℝ) :
    HasDerivAt (P n c j) (P n c (j + 1) s) s := by
  unfold P
  apply HasDerivAt.fun_sum
  intro k _
  have h1 : HasDerivAt (fun s : ℝ => (k.descFactorial j : ℝ) * s ^ (k - j))
      ((k.descFactorial j : ℝ) * (((k - j : ℕ) : ℝ) * s ^ (k - j - 1))) s :=
    (hasDerivAt_pow (k - j) s).const_mul _
  have h2 := h1.smul_const (c k)
  convert h2 using 2
  rw [Nat.descFactorial_succ, Nat.sub_sub]
  push_cast
  ring

lemma iteratedDeriv_P (n : ℕ) (c : ℕ → Y) (j : ℕ) :
    iteratedDeriv j (P n c 0) = P n c j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext s
    exact (P_hasDerivAt n c j s).deriv

lemma P_continuous (n : ℕ) (c : ℕ → Y) (j : ℕ) : Continuous (P n c j) := by
  unfold P
  fun_prop

lemma P_zero_apply (n : ℕ) (c : ℕ → Y) (s : ℝ) :
    P n c 0 s = ∑ k ∈ Finset.range (n + 1), s ^ k • c k := by
  simp [P]

lemma P_at_zero (n : ℕ) (c : ℕ → Y) (j : ℕ) (hj : j ≤ n) :
    P n c j 0 = (j.factorial : ℝ) • c j := by
  unfold P
  rw [Finset.sum_eq_single j]
  · simp [Nat.descFactorial_self]
  · intro k _ hkj
    rcases lt_or_gt_of_ne hkj with h | h
    · simp [Nat.descFactorial_of_lt h]
    · have : k - j ≠ 0 := by omega
      simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Coefficients of `t • (r - l)`. -/
def dcoef (cl cr : ℕ → Y) : ℕ → Y
  | 0 => 0
  | j + 1 => cr j - cl j

lemma seg_poly : ∀ (n : ℕ) (b : Set.Icc (0 : ℝ) 1 → Y), b ∈ segmentCurves Y n →
    ∃ c : ℕ → Y, (∀ k, n < k → c k = 0) ∧
      ∀ t : Set.Icc (0 : ℝ) 1, b t = ∑ k ∈ Finset.range (n + 1), (t.val) ^ k • c k := by
  intro n
  induction n with
  | zero =>
    intro b hb
    obtain ⟨v, rfl⟩ := hb
    refine ⟨fun k => if k = 0 then v else 0, ?_, ?_⟩
    · intro k hk
      have : k ≠ 0 := by omega
      simp [this]
    · intro t
      simp
  | succ n ih =>
    intro b hb
    obtain ⟨l, hl, r, hr, rfl⟩ := hb
    obtain ⟨cl, hcl0, hcl⟩ := ih l hl
    obtain ⟨cr, hcr0, hcr⟩ := ih r hr
    refine ⟨fun k => cl k + dcoef cl cr k, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => omega
      | succ j =>
        simp [dcoef, hcl0 (j + 1) (by omega), hcl0 j (by omega), hcr0 j (by omega)]
    · intro t
      have e1 : ∑ k ∈ Finset.range (n + 1 + 1), (t.val) ^ k • cl k
          = ∑ k ∈ Finset.range (n + 1), (t.val) ^ k • cl k := by
        rw [Finset.sum_range_succ, hcl0 (n + 1) (by omega), smul_zero, add_zero]
      have e2 : ∑ k ∈ Finset.range (n + 1 + 1), (t.val) ^ k • dcoef cl cr k
          = t.val • (∑ k ∈ Finset.range (n + 1), (t.val) ^ k • cr k
              - ∑ k ∈ Finset.range (n + 1), (t.val) ^ k • cl k) := by
        rw [Finset.sum_range_succ']
        simp [dcoef, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub, pow_succ', mul_smul]
      simp only [hcl t, hcr t, smul_add, Finset.sum_add_distrib]
      rw [e1, e2]
      module

end Mo403768

open Mo403768 in
theorem OMA.solution : type_of% @OMA.S_mo_403768.main := by
  intro X Y _ _ _ _ n f hf hseg
  refine ⟨0, fun i => ((i.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ i f 0, ?_⟩
  intro y
  have hb : (fun t : Set.Icc (0 : ℝ) 1 => (1 - t.val) • (0 : X) + t.val • y)
      ∈ OMA.S_mo_403768.segmentCurves X 1 :=
    ⟨fun _ => 0, ⟨0, rfl⟩, fun _ => y, ⟨y, rfl⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := seg_poly n _ (hseg _ hb)
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, f (s • y) = P n c 0 s := by
    intro s hs
    have := hc ⟨s, hs⟩
    rw [P_zero_apply]
    simpa using this
  have hgc : ContDiff ℝ (n : WithTop ℕ∞) (fun s : ℝ => f (s • y)) :=
    hf.comp (contDiff_id.smul contDiff_const)
  have key : ∀ j ≤ n, iteratedDeriv j (fun s : ℝ => f (s • y)) 0 = P n c j 0 := by
    intro j hj
    have hcont1 : Continuous (iteratedDeriv j (fun s : ℝ => f (s • y))) :=
      hgc.continuous_iteratedDeriv j (by exact_mod_cast hj)
    have hcont2 : Continuous (P n c j) := P_continuous n c j
    have heq : Set.EqOn (iteratedDeriv j (fun s : ℝ => f (s • y))) (P n c j) (Set.Ioo 0 1) := by
      intro s hs
      have h : (fun s : ℝ => f (s • y)) =ᶠ[nhds s] P n c 0 := by
        filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu using hg u hu
      rw [h.iteratedDeriv_eq j, iteratedDeriv_P]
    have h2 := heq.closure hcont1 hcont2
    apply h2
    rw [closure_Ioo (by norm_num)]
    simp
  have hD : ∀ j ≤ n, iteratedDeriv j (fun s : ℝ => f (s • y)) 0
      = iteratedFDeriv ℝ j f 0 (fun _ => y) := by
    intro j hj
    have hcomp : (fun s : ℝ => f (s • y)) = f ∘ (ContinuousLinearMap.toSpanSingleton ℝ y) := by
      funext s
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
      (ContinuousLinearMap.toSpanSingleton ℝ y).iteratedFDeriv_comp_right hf 0
        (by exact_mod_cast hj)]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [show f y = f ((1 : ℝ) • y) by rw [one_smul], hg 1 (by simp), P_zero_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  have h3 : iteratedFDeriv ℝ k f 0 (fun _ => y) = (k.factorial : ℝ) • c k := by
    rw [← hD k hk', key k hk', P_at_zero n c k hk']
  have hne : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  simp only [sub_zero, smul_apply, one_pow, one_smul]
  rw [h3, smul_smul, inv_mul_cancel₀ hne, one_smul]
