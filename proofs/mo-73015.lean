import OMAStatements.S_mo_73015

-- Problem: Taylor approximation of a function of a random variable
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_73015.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo73015

open MeasureTheory OMA.S_mo_73015

lemma taylor_eq (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (m x : ℝ) (hx : m ≠ x) :
    taylorWithinEval g 2 (Set.uIcc m x) m x = quadraticTaylor g m x := by
  have hu : UniqueDiffOn ℝ (Set.uIcc m x) := uniqueDiffOn_uIcc hx
  have hm : m ∈ Set.uIcc m x := Set.left_mem_uIcc
  have h1 : iteratedDerivWithin 1 g (Set.uIcc m x) m = deriv g m := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.of_le le_top).contDiffAt hm, iteratedDeriv_one]
  have h2 : iteratedDerivWithin 2 g (Set.uIcc m x) m = iteratedDeriv 2 g m :=
    iteratedDerivWithin_eq_iteratedDeriv hu (hg.of_le le_top).contDiffAt hm
  rw [taylor_within_apply]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, h1, h2,
    iteratedDerivWithin_zero, quadraticTaylor, smul_eq_mul]
  norm_num [Nat.factorial]
  ring

lemma pointwise (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (m x M : ℝ)
    (h : ∀ t ∈ Set.uIcc m x, |iteratedDeriv 3 g t| ≤ M) :
    |g x - quadraticTaylor g m x| ≤ M / 6 * |x - m| ^ 3 := by
  by_cases hx : m = x
  · subst hx
    simp [quadraticTaylor]
  · obtain ⟨ξ, hξ, e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hx
      (hg.contDiffOn.of_le le_top)
    rw [taylor_eq g hg m x hx] at e
    have hξ' : ξ ∈ Set.uIcc m x := Set.Ioo_subset_Icc_self hξ
    have hb := h ξ hξ'
    have h6 : (((2 + 1 : ℕ).factorial : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    have h3 : (2 + 1 : ℕ) = 3 := rfl
    rw [h6, h3] at e
    rw [e, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hp : 0 ≤ |x - m| ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right hb hp
    linarith

theorem main' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : MemLp X 3 μ) (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (M m : ℝ)
    (hM : ∀ᵐ ω ∂μ, ∀ t ∈ Set.uIcc m (X ω), |iteratedDeriv 3 g t| ≤ M) :
    |(∫ ω, g (X ω) ∂μ) - (∫ ω, quadraticTaylor g m (X ω) ∂μ)| ≤
      M / 6 * ∫ ω, |X ω - m| ^ 3 ∂μ := by
  have hXm : AEStronglyMeasurable X μ := hX.1
  have hY3 : MemLp (fun ω => X ω - m) 3 μ := hX.sub (memLp_const m)
  have hY2 : MemLp (fun ω => X ω - m) 2 μ := hY3.mono_exponent (by norm_num)
  have hY1 : MemLp (fun ω => X ω - m) 1 μ := hY3.mono_exponent (by norm_num)
  have hI3 : Integrable (fun ω => |X ω - m| ^ 3) μ := by
    have h3' : MemLp (fun ω => X ω - m) ((3 : ℕ) : ENNReal) μ := by exact_mod_cast hY3
    have := h3'.integrable_norm_pow (by norm_num)
    simpa [Real.norm_eq_abs] using this
  have hI2 : Integrable (fun ω => (X ω - m) ^ 2) μ := by
    have h2' : MemLp (fun ω => X ω - m) ((2 : ℕ) : ENNReal) μ := by exact_mod_cast hY2
    have := h2'.integrable_norm_pow (by norm_num)
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hI1 : Integrable (fun ω => X ω - m) μ := memLp_one_iff_integrable.mp hY1
  have hT : Integrable (fun ω => quadraticTaylor g m (X ω)) μ := by
    unfold quadraticTaylor
    exact ((integrable_const _).add (hI1.const_mul _)).add (hI2.const_mul _)
  have hB : Integrable (fun ω => M / 6 * |X ω - m| ^ 3) μ := hI3.const_mul _
  have hpt : ∀ᵐ ω ∂μ, |g (X ω) - quadraticTaylor g m (X ω)| ≤ M / 6 * |X ω - m| ^ 3 := by
    filter_upwards [hM] with ω hω
    exact pointwise g hg m (X ω) M hω
  have hgm : AEStronglyMeasurable (fun ω => g (X ω)) μ :=
    hg.continuous.comp_aestronglyMeasurable hXm
  have hgX : Integrable (fun ω => g (X ω)) μ := by
    refine Integrable.mono' (hT.norm.add hB) hgm ?_
    filter_upwards [hpt] with ω hω
    have h1 := abs_sub_abs_le_abs_sub (g (X ω)) (quadraticTaylor g m (X ω))
    simp only [Real.norm_eq_abs, Pi.add_apply]
    linarith
  rw [← integral_sub hgX hT, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hB ?_
  filter_upwards [hpt] with ω hω
  simpa [Real.norm_eq_abs] using hω

end Mo73015

theorem OMA.solution : type_of% @OMA.S_mo_73015.main := by
  intro Ω _ μ _ X hX g hg M hM
  exact Mo73015.main' μ X hX g hg M _ hM
