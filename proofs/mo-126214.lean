import OMAStatements.S_mo_126214

-- Problem: Non-clean fiber products
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_126214.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo126214Sol
open Filter Topology

theorem key (n : ℕ) (U : Set (Fin n → ℝ)) (p : Fin n → ℝ)
    (f g : (Fin n → ℝ) → ℝ) (a b : ℝ → (Fin n → ℝ))
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U)
    (hfg : ∀ x ∈ U, f x * g x = 0) (ha0 : a 0 = p) (hb0 : b 0 = p)
    (ha : ContinuousAt a 0) (hb : DifferentiableAt ℝ b 0)
    (hfa : ∀ᶠ t in 𝓝 (0 : ℝ), f (a t) = t) (hgb : ∀ᶠ t in 𝓝 (0 : ℝ), g (b t) = t) :
    False := by
  -- the derivative of g at p is nonzero
  have hgd : DifferentiableAt ℝ g p :=
    (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have hne : fderiv ℝ g p ≠ 0 := by
    intro h0
    have h1 : HasFDerivAt g (fderiv ℝ g p) (b 0) := by rw [hb0]; exact hgd.hasFDerivAt
    have h2 : HasDerivAt (g ∘ b) ((fderiv ℝ g p) (deriv b 0)) 0 :=
      h1.comp_hasDerivAt 0 hb.hasDerivAt
    have h3 : HasDerivAt (g ∘ b) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (hgb.mono fun t ht => by simpa using ht)
    have h4 := h2.unique h3
    rw [h0] at h4
    simp at h4
  -- the derivative of g is continuous on U, hence nonzero near p
  have hcont : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU (le_refl 1)
  have hev : ∀ᶠ x in 𝓝 p, fderiv ℝ g x ≠ 0 :=
    (hcont.continuousAt (hU.mem_nhds hp)).eventually_ne hne
  -- so f vanishes near p
  have hf0 : ∀ᶠ x in 𝓝 p, f x = 0 := by
    filter_upwards [hev, hU.mem_nhds hp] with x hx hxU
    by_contra hfx
    apply hx
    have hfc : ContinuousAt f x := hf.continuousOn.continuousAt (hU.mem_nhds hxU)
    have hg0 : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hfc.eventually_ne hfx, hU.mem_nhds hxU] with y hy hyU
      rcases mul_eq_zero.mp (hfg y hyU) with h | h
      · exact absurd h hy
      · exact h
    rw [hg0.fderiv_eq]
    exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  -- pull back along a
  have ha' : Tendsto a (𝓝 0) (𝓝 p) := by rw [← ha0]; exact ha
  have ht0 : ∀ᶠ t in 𝓝 (0 : ℝ), t = 0 := by
    filter_upwards [ha'.eventually hf0, hfa] with t h1 h2
    rw [← h2, h1]
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp ht0
  have h5 : ε / 2 = 0 := h (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  linarith

end Mo126214Sol

theorem OMA.solution : type_of% @OMA.S_mo_126214.main := by
  rintro ⟨n, U, p, f, g, a, b, hU, hp, hf, hg, hfg, ha0, hb0, ha, hb, hfa, hgb⟩
  exact Mo126214Sol.key n U p f g a b hU hp hf hg hfg ha0 hb0 ha hb hfa hgb
