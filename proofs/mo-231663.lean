import OMAStatements.S_mo_231663

-- Problem: Bound of solution of pde with a distance function
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_231663.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open Metric Set Filter Topology InnerProductSpace

namespace Mo231663

/-- One variable: at a local minimum the second derivative is nonnegative. -/
lemma second_deriv_nonneg {h : ℝ → ℝ} (hc : ContinuousAt h 0) (hmin : IsLocalMin h 0) :
    0 ≤ deriv (deriv h) 0 := by
  by_contra hneg
  rw [not_le] at hneg
  have hd : deriv h 0 = 0 := hmin.deriv_eq_zero
  have hmax : IsLocalMax h 0 := isLocalMax_of_deriv_deriv_neg hneg hd hc
  have heq : h =ᶠ[𝓝 0] fun _ => h 0 := by
    filter_upwards [hmin, hmax] with t h1 h2
    exact le_antisymm h2 h1
  have h1 : deriv h =ᶠ[𝓝 0] deriv (fun _ : ℝ => h 0) := heq.deriv
  have h2 : deriv (deriv h) 0 = deriv (deriv (fun _ : ℝ => h 0)) 0 := h1.deriv_eq
  simp at h2
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma line_tendsto (p e : E) : Tendsto (fun t : ℝ => p + t • e) (𝓝 0) (𝓝 p) := by
  have h : Continuous (fun t : ℝ => p + t • e) := by fun_prop
  simpa using h.tendsto 0

lemma line_hasDerivAt (p e : E) (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • e) e t := by
  simpa using ((hasDerivAt_id t).smul_const e).const_add p

lemma line_diff {V : E → ℝ} {p : E} (hV : ContDiffAt ℝ 2 V p) (e : E) :
    ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun t : ℝ => V (p + t • e)) (fderiv ℝ V (p + t • e) e) t := by
  have hev : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ V y := by
    filter_upwards [hV.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  filter_upwards [(line_tendsto p e).eventually hev] with t ht
  exact ht.hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt p e t)

lemma line_deriv_eq {V : E → ℝ} {p : E} (hV : ContDiffAt ℝ 2 V p) (e : E) :
    deriv (fun t : ℝ => V (p + t • e)) =ᶠ[𝓝 0] fun t => fderiv ℝ V (p + t • e) e := by
  filter_upwards [line_diff hV e] with t ht
  exact ht.deriv

lemma line_fderiv_hasDerivAt {V : E → ℝ} {p : E} (hV : ContDiffAt ℝ 2 V p) (e : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ V (p + t • e) e) (fderiv ℝ (fderiv ℝ V) p e e) 0 := by
  have hF : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) p) p :=
    ((hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hF' : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) p) (p + (0 : ℝ) • e) := by
    simpa using hF
  have h2 := hF'.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt p e 0)
  have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) e)
  simpa using h3

/-- The second derivative along a line is the Hessian evaluated on the direction. -/
lemma line_second_deriv {V : E → ℝ} {p : E} (hV : ContDiffAt ℝ 2 V p) (e : E) :
    deriv (deriv (fun t : ℝ => V (p + t • e))) 0 = iteratedFDeriv ℝ 2 V p ![e, e] := by
  rw [(line_deriv_eq hV e).deriv_eq, iteratedFDeriv_two_apply]
  simpa using (line_fderiv_hasDerivAt hV e).deriv

lemma line_deriv_diff {V : E → ℝ} {p : E} (hV : ContDiffAt ℝ 2 V p) (e : E) :
    DifferentiableAt ℝ (deriv (fun t : ℝ => V (p + t • e))) 0 :=
  (line_fderiv_hasDerivAt hV e).differentiableAt.congr_of_eventuallyEq (line_deriv_eq hV e)

/-- At a local minimum of a `C^2` function every pure second derivative is nonnegative. -/
lemma hess_nonneg {V : E → ℝ} {p : E} (hV : ContDiffAt ℝ 2 V p) (hmin : IsLocalMin V p) (e : E) :
    0 ≤ deriv (deriv (fun t : ℝ => V (p + t • e))) 0 := by
  apply second_deriv_nonneg
  · have h1 : ContinuousAt V (p + (0 : ℝ) • e) := by simpa using hV.continuousAt
    have h2 : ContinuousAt (fun t : ℝ => p + t • e) 0 := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => p + t • e) (g := V) h1 h2
  · have h := (line_tendsto p e).eventually hmin
    filter_upwards [h] with t ht
    simpa using ht

lemma sq_line (p z e : E) (he : ‖e‖ = 1) :
    (fun t : ℝ => ‖p + t • e - z‖ ^ 2) =
      fun t : ℝ => ‖p - z‖ ^ 2 + t * (2 * inner ℝ (p - z) e) + t ^ 2 := by
  funext t
  have h : p + t • e - z = (p - z) + t • e := by abel
  rw [h, norm_add_sq_real, norm_smul, inner_smul_right, he]
  simp
  ring

lemma poly_hasDerivAt (A B t : ℝ) :
    HasDerivAt (fun t : ℝ => A + t * B + t ^ 2) (B + 2 * t) t := by
  have h := (((hasDerivAt_id t).mul_const B).const_add A).add (hasDerivAt_pow 2 t)
  have h' : HasDerivAt (fun t : ℝ => A + t * B + t ^ 2) _ t := h
  convert h' using 1
  simp

lemma poly_deriv (A B : ℝ) :
    deriv (fun t : ℝ => A + t * B + t ^ 2) = fun t : ℝ => B + 2 * t := by
  funext t
  exact (poly_hasDerivAt A B t).deriv

lemma lin_hasDerivAt (B t : ℝ) : HasDerivAt (fun t : ℝ => B + 2 * t) 2 t := by
  have h := ((hasDerivAt_id t).const_mul 2).const_add B
  simpa using h

/-- Along a line, the second derivative of `u + c |x - z|^2` is that of `u` plus `2 c`. -/
lemma sum_second_deriv {u : E → ℝ} {p : E} (hu : ContDiffAt ℝ 2 u p) (z e : E) (c : ℝ)
    (he : ‖e‖ = 1) :
    deriv (deriv (fun t : ℝ => u (p + t • e) + c * ‖p + t • e - z‖ ^ 2)) 0 =
      deriv (deriv (fun t : ℝ => u (p + t • e))) 0 + c * 2 := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ‖p - z‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * inner ℝ (p - z) e := ⟨_, rfl⟩
  have hs : (fun t : ℝ => u (p + t • e) + c * ‖p + t • e - z‖ ^ 2) =
      fun t : ℝ => u (p + t • e) + c * (A + t * B + t ^ 2) := by
    funext t
    have h := congrFun (sq_line p z e he) t
    beta_reduce at h
    rw [h, hA, hB]
  rw [hs]
  have h1 : deriv (fun t : ℝ => u (p + t • e) + c * (A + t * B + t ^ 2)) =ᶠ[𝓝 0]
      fun t => deriv (fun t : ℝ => u (p + t • e)) t + c * (B + 2 * t) := by
    filter_upwards [line_diff hu e] with t ht
    have h := (ht.add ((poly_hasDerivAt A B t).const_mul c)).deriv
    rw [ht.deriv]
    exact h
  rw [h1.deriv_eq]
  exact ((line_deriv_diff hu e).hasDerivAt.add ((lin_hasDerivAt B 0).const_mul c)).deriv

lemma contDiff_sq (z : E) : ContDiff ℝ 2 (fun x : E => ‖x - z‖ ^ 2) :=
  (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)

lemma dir_ineq {u : E → ℝ} {p z e : E} {c : ℝ} (hu : ContDiffAt ℝ 2 u p)
    (hmin : IsLocalMin (fun x => u x + c * ‖x - z‖ ^ 2) p) (he : ‖e‖ = 1) :
    0 ≤ iteratedFDeriv ℝ 2 u p ![e, e] + 2 * c := by
  have hq : ContDiffAt ℝ 2 (fun x : E => ‖x - z‖ ^ 2) p := (contDiff_sq z).contDiffAt
  have hV : ContDiffAt ℝ 2 (fun x => u x + c * ‖x - z‖ ^ 2) p := hu.add (contDiffAt_const.mul hq)
  have h0 := hess_nonneg hV hmin e
  rw [sum_second_deriv hu z e c he, line_second_deriv hu e] at h0
  linarith

/-- Key local fact: if `u + c |x - z|^2` has a local minimum at `p`, then
`Δ u (p) + 2 n c ≥ 0`. -/
lemma laplacian_at_min {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {p z : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hmin : IsLocalMin (fun x => u x + c * ‖x - z‖ ^ 2) p) :
    0 ≤ Laplacian.laplacian u p + n * (2 * c) := by
  have hsum : ∀ i : Fin n, 0 ≤ iteratedFDeriv ℝ 2 u p
      ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i] + 2 * c :=
    fun i => dir_ineq hu hmin ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i)
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin n) ℝ)]
  have h := Finset.sum_nonneg (fun i _ => hsum i) (s := Finset.univ)
  rw [Finset.sum_add_distrib] at h
  simpa using h

lemma min_principle {X : Type*} [MetricSpace X] [ProperSpace X] {U : Set X} {v : X → ℝ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hv : ContinuousOn v (closure U))
    (hfr : ∀ x ∈ frontier U, 0 ≤ v x) (hno : ∀ p ∈ U, ¬ IsLocalMin v p) :
    ∀ x ∈ closure U, 0 ≤ v x := by
  intro x hx
  obtain ⟨p, hp, hpmin⟩ := hb.isCompact_closure.exists_isMinOn ⟨x, hx⟩ hv
  have hpx : v p ≤ v x := isMinOn_iff.mp hpmin x hx
  by_cases hpU : p ∈ U
  · exfalso
    apply hno p hpU
    filter_upwards [hU.mem_nhds hpU] with y hy
    exact isMinOn_iff.mp hpmin y (subset_closure hy)
  · have hpf : p ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hp, hpU⟩
    linarith [hfr p hpf]

/-- Elementary geometry of the touching balls. -/
lemma touching {a b e : E} {d r : ℝ} (ha : ‖a‖ = d) (hb : ‖b‖ = r) (he : ‖e‖ = r)
    (h1 : d + r ≤ ‖a - e‖) (h2 : r + r ≤ ‖b - e‖) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    ‖a - b‖ ^ 2 ≤ (r - d) ^ 2 := by
  have e1 : ‖a - e‖ ^ 2 = d ^ 2 - 2 * inner ℝ a e + r ^ 2 := by
    rw [norm_sub_sq_real, ha, he]
  have e2 : ‖b - e‖ ^ 2 = r ^ 2 - 2 * inner ℝ b e + r ^ 2 := by
    rw [norm_sub_sq_real, hb, he]
  have e3 : ‖b + e‖ ^ 2 = r ^ 2 + 2 * inner ℝ b e + r ^ 2 := by
    rw [norm_add_sq_real, hb, he]
  have s1 : (d + r) ^ 2 ≤ ‖a - e‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have s2 : (r + r) ^ 2 ≤ ‖b - e‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have hbe : ‖b + e‖ ^ 2 ≤ 0 := by nlinarith
  have hbe0 : b + e = 0 := by
    have : ‖b + e‖ = 0 := by nlinarith [norm_nonneg (b + e)]
    exact norm_eq_zero.mp this
  have hee : e = -b := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hbe0
  have hab : inner ℝ a b = - inner ℝ a e := by
    rw [hee, inner_neg_right, neg_neg]
  rw [norm_sub_sq_real, ha, hb, hab]
  nlinarith

end Mo231663

open Mo231663 in
theorem OMA.solution : type_of% @OMA.S_mo_231663.main := by
  intro n hn Ω K r hK hr hΩ hbdd hball u hcont hC2 hbd hlap
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCD : ∀ p ∈ Ω, ContDiffAt ℝ 2 u p := fun p hp => hC2.contDiffAt (hΩ.mem_nhds hp)
  -- Step 1: u is nonnegative on the closure
  have hpos : ∀ x ∈ closure Ω, 0 ≤ u x := by
    apply min_principle hΩ hbdd hcont (fun x hx => (hbd x hx).ge)
    intro p hp hmin
    have hmin' : IsLocalMin (fun x => u x + (0 : ℝ) * ‖x - p‖ ^ 2) p := by
      filter_upwards [hmin] with y hy
      simpa using hy
    have h := laplacian_at_min (hCD p hp) hmin'
    rw [hlap p hp] at h
    simp at h
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = K / (4 * n) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  have hnc : (n : ℝ) * (2 * c) = K / 2 := by
    rw [hc]
    field_simp
    ring
  -- Step 2: the paraboloid barrier on any ball inside Ω
  have hbar : ∀ (z : EuclideanSpace ℝ (Fin n)) (ρ : ℝ), 0 < ρ → ball z ρ ⊆ Ω →
      ∀ x ∈ ball z ρ, c * (ρ ^ 2 - ‖x - z‖ ^ 2) ≤ u x := by
    intro z ρ hρ hsub x hx
    have key := min_principle (U := ball z ρ) (v := fun x => u x + c * ‖x - z‖ ^ 2 - c * ρ ^ 2)
      isOpen_ball isBounded_ball ?_ ?_ ?_ x (subset_closure hx)
    · have key' : 0 ≤ u x + c * ‖x - z‖ ^ 2 - c * ρ ^ 2 := key
      linarith
    · exact ((hcont.mono (closure_mono hsub)).add (by fun_prop)).sub continuousOn_const
    · intro y hy
      have hy1 : y ∈ closure Ω := closure_mono hsub hy.1
      have hy2 : y ∉ ball z ρ := by
        rw [isOpen_ball.frontier_eq] at hy
        exact hy.2
      have hy3 : ρ ≤ ‖y - z‖ := by
        simpa [mem_ball, dist_eq_norm] using hy2
      have hy4 := hpos y hy1
      have hy5 : ρ ^ 2 ≤ ‖y - z‖ ^ 2 := pow_le_pow_left₀ hρ.le hy3 2
      show 0 ≤ u y + c * ‖y - z‖ ^ 2 - c * ρ ^ 2
      nlinarith
    · intro p hp hmin
      have hmin' : IsLocalMin (fun x => u x + c * ‖x - z‖ ^ 2) p := by
        filter_upwards [hmin] with y hy
        linarith
      have h := laplacian_at_min (hCD p (hsub hp)) hmin'
      rw [hlap p (hsub hp), hnc] at h
      linarith
  -- Step 3: geometry
  refine ⟨c * r, by positivity, ?_⟩
  intro x hx
  have hux : 0 ≤ u x := hpos x (subset_closure hx)
  rcases (frontier Ω).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, infDist_empty]
    simpa using hux
  obtain ⟨y, hy, hyd⟩ := isClosed_frontier.exists_infDist_eq_dist hne x
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = infDist x (frontier Ω) := ⟨_, rfl⟩
  rw [← hd] at hyd ⊢
  have hynot : y ∉ Ω := by
    rw [hΩ.frontier_eq] at hy
    exact hy.2
  have hdpos : 0 < d := by
    rw [hyd]
    exact dist_pos.mpr (fun h => hynot (h ▸ hx))
  have hsubx : ball x d ⊆ Ω := by
    have hsub : ball x d ⊆ Ω ∪ (closure Ω)ᶜ := by
      intro w hw
      by_cases hwc : w ∈ closure Ω
      · by_cases hwΩ : w ∈ Ω
        · exact Or.inl hwΩ
        · exfalso
          have hwf : w ∈ frontier Ω := by
            rw [hΩ.frontier_eq]
            exact ⟨hwc, hwΩ⟩
          have hle := infDist_le_dist_of_mem (x := x) hwf
          rw [mem_ball, dist_comm] at hw
          linarith
      · exact Or.inr hwc
    exact (convex_ball x d).isPreconnected.subset_left_of_subset_union hΩ
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub
      ⟨x, mem_ball_self hdpos, hx⟩
  rcases le_total r d with hrd | hdr
  · have h := hbar x d hdpos hsubx x (mem_ball_self hdpos)
    simp only [sub_self, norm_zero] at h
    nlinarith
  · obtain ⟨⟨z, hzy, hzsub⟩, ⟨z', hzy', hzsub'⟩⟩ := hball y hy
    have hdis1 : Disjoint (ball x d) (ball z' r) :=
      Set.disjoint_of_subset hsubx hzsub' disjoint_compl_right
    have hdis2 : Disjoint (ball z r) (ball z' r) :=
      Set.disjoint_of_subset hzsub hzsub' disjoint_compl_right
    have h1 := (disjoint_ball_ball_iff hdpos hr).mp hdis1
    have h2 := (disjoint_ball_ball_iff hr hr).mp hdis2
    rw [dist_eq_norm] at h1 h2 hzy hzy' hyd
    have g1 : x - z' = (x - y) - (z' - y) := by abel
    have g2 : z - z' = (z - y) - (z' - y) := by abel
    have g3 : x - z = (x - y) - (z - y) := by abel
    rw [g1] at h1
    rw [g2] at h2
    have ht := touching hyd.symm hzy hzy' h1 h2 hdpos.le hr.le
    rw [← g3] at ht
    have hxin : x ∈ ball z r := by
      rw [mem_ball, dist_eq_norm]
      by_contra hcon
      rw [not_lt] at hcon
      have := pow_le_pow_left₀ hr.le hcon 2
      nlinarith
    have h := hbar z r hr hzsub x hxin
    have h5 : c * (r * d) ≤ c * (r ^ 2 - ‖x - z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hcpos.le
    nlinarith
