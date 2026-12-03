import OMAStatements.S_mo_181698

-- Problem: Integral involving exponential and Marcum-Q function
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_181698.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory Filter Topology Finset

namespace Mo181698

/-- Truncated exponential series `∑_{j ≤ n} u^j / j!`. -/
noncomputable def P (n : ℕ) (u : ℝ) : ℝ := ∑ j ∈ range (n + 1), u ^ j / (j.factorial : ℝ)

lemma P_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ P n u :=
  Finset.sum_nonneg fun j _ => by positivity

lemma P_le_exp (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : P n u ≤ Real.exp u :=
  Real.sum_le_exp_of_nonneg hu (n + 1)

lemma hasDerivAt_E (n : ℕ) (u : ℝ) :
    HasDerivAt (fun u => Real.exp (-u) * P n u)
      (-(Real.exp (-u) * (u ^ n / (n.factorial : ℝ)))) u := by
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
    have := (hasDerivAt_id u).neg.exp
    simpa using this
  induction n with
  | zero =>
    have h1 : (fun u : ℝ => Real.exp (-u) * P 0 u) = fun u => Real.exp (-u) := by
      funext y; simp [P]
    rw [h1]; simpa using hexp
  | succ n ih =>
    have h1 : (fun u : ℝ => Real.exp (-u) * P (n + 1) u) =
        fun u => Real.exp (-u) * P n u
          + Real.exp (-u) * (u ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
      funext y; simp only [P]; rw [Finset.sum_range_succ _ (n + 1)]; ring
    rw [h1]
    have h2 := ih.add (hexp.mul ((hasDerivAt_pow (n + 1) u).div_const ((n + 1).factorial : ℝ)))
    refine h2.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    rw [Nat.factorial_succ]; push_cast; field_simp; ring

lemma tendsto_E (n : ℕ) : Tendsto (fun u => Real.exp (-u) * P n u) atTop (𝓝 0) := by
  have h : (fun u : ℝ => Real.exp (-u) * P n u)
      = fun u => ∑ j ∈ range (n + 1), (u ^ j * Real.exp (-u)) / (j.factorial : ℝ) := by
    funext u; simp only [P, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  have := tendsto_finsetSum (range (n + 1)) (fun j _ =>
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j.factorial : ℝ))
  simpa using this

/-- The incomplete Gamma integral at integer argument. -/
lemma J (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    IntegrableOn (fun t : ℝ => t ^ (2 * n + 1) * Real.exp (-(t ^ 2 / 2))) (Set.Ioi β) ∧
    ∫ t in Set.Ioi β, t ^ (2 * n + 1) * Real.exp (-(t ^ 2 / 2)) =
      2 ^ n * (n.factorial : ℝ) * (Real.exp (-(β ^ 2 / 2)) * P n (β ^ 2 / 2)) := by
  set G : ℝ → ℝ := fun t => -(2 ^ n * (n.factorial : ℝ)) *
    (Real.exp (-(t ^ 2 / 2)) * P n (t ^ 2 / 2)) with hG
  have hd : ∀ t ∈ Set.Ici β,
      HasDerivAt G (t ^ (2 * n + 1) * Real.exp (-(t ^ 2 / 2))) t := by
    intro t _
    have h0 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      refine this.congr_deriv ?_
      norm_num
    have h1 := (hasDerivAt_E n (t ^ 2 / 2)).comp t h0
    have h2 : HasDerivAt G _ t := h1.const_mul (-(2 ^ n * (n.factorial : ℝ)))
    refine h2.congr_deriv ?_
    rw [div_pow, ← pow_mul]; field_simp; ring
  have hpos : ∀ t ∈ Set.Ioi β, 0 ≤ t ^ (2 * n + 1) * Real.exp (-(t ^ 2 / 2)) := by
    intro t ht
    have : 0 < t := lt_of_le_of_lt hβ ht
    positivity
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h3 : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    have h4 := ((tendsto_E n).comp h3).const_mul (-(2 ^ n * (n.factorial : ℝ)))
    rw [mul_zero] at h4
    exact h4
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim, hG]
  ring

/-- Series for the Marcum Q-function. -/
lemma Q_eq (α β : ℝ) (hβ : 0 ≤ β) :
    HasSum (fun n : ℕ => Real.exp (-(α ^ 2 + β ^ 2) / 2) *
        ((α ^ 2 / 2) ^ n / (n.factorial : ℝ) * P n (β ^ 2 / 2)))
      (∫ t in Set.Ioi β, t * Real.exp (-(t ^ 2 + α ^ 2) / 2) *
        ∑' n : ℕ, (α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) := by
  set C : ℕ → ℝ := fun n => Real.exp (-(α ^ 2 / 2)) * ((α ^ 2 / 4) ^ n / (n.factorial : ℝ) ^ 2)
    with hC
  set φ : ℕ → ℝ → ℝ := fun n t => t * Real.exp (-(t ^ 2 + α ^ 2) / 2) *
    ((α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) with hφ
  have hφ' : ∀ n t, φ n t = C n * (t ^ (2 * n + 1) * Real.exp (-(t ^ 2 / 2))) := by
    intro n t
    have e1 : (α * t / 2) ^ (2 * n) = (α ^ 2 / 4) ^ n * t ^ (2 * n) := by
      rw [pow_mul, pow_mul, ← mul_pow]; congr 1; ring
    have e2 : Real.exp (-(t ^ 2 + α ^ 2) / 2)
        = Real.exp (-(t ^ 2 / 2)) * Real.exp (-(α ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [hφ, hC]
    rw [e1, e2]; ring
  have hint : ∀ n, Integrable (φ n) (volume.restrict (Set.Ioi β)) := by
    intro n
    have h := ((J n β hβ).1).const_mul (C n)
    have e : φ n = fun t => C n * (t ^ (2 * n + 1) * Real.exp (-(t ^ 2 / 2))) :=
      funext (hφ' n)
    rw [e]; exact h
  have hval : ∀ n, ∫ t in Set.Ioi β, φ n t = Real.exp (-(α ^ 2 + β ^ 2) / 2) *
        ((α ^ 2 / 2) ^ n / (n.factorial : ℝ) * P n (β ^ 2 / 2)) := by
    intro n
    have e : φ n = fun t => C n * (t ^ (2 * n + 1) * Real.exp (-(t ^ 2 / 2))) :=
      funext (hφ' n)
    rw [e, integral_const_mul, (J n β hβ).2]
    have h4 : (α ^ 2 / 2) ^ n = (α ^ 2 / 4) ^ n * 2 ^ n := by
      rw [← mul_pow]; congr 1; ring
    have e2 : Real.exp (-(α ^ 2 + β ^ 2) / 2)
        = Real.exp (-(α ^ 2 / 2)) * Real.exp (-(β ^ 2 / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4, e2]; simp only [hC]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hnorm : ∀ n, ∫ t in Set.Ioi β, ‖φ n t‖ = ∫ t in Set.Ioi β, φ n t := by
    intro n
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := lt_of_le_of_lt hβ ht
    refine Real.norm_of_nonneg ?_
    rw [hφ' n t]; simp only [hC]; positivity
  have hsum : Summable fun n => ∫ t in Set.Ioi β, ‖φ n t‖ := by
    simp only [hnorm, hval]
    have hb : Summable fun n : ℕ => Real.exp (-(α ^ 2 + β ^ 2) / 2) *
        ((α ^ 2 / 2) ^ n / (n.factorial : ℝ) * Real.exp (β ^ 2 / 2)) :=
      ((Real.summable_pow_div_factorial (α ^ 2 / 2)).mul_right _).mul_left _
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hb
    · have := P_nonneg n (u := β ^ 2 / 2) (by positivity)
      positivity
    · have := P_le_exp n (u := β ^ 2 / 2) (by positivity)
      gcongr
  have key := hasSum_integral_of_summable_integral_norm hint hsum
  simp only [hval] at key
  have e : ∀ t : ℝ, ∑' n, φ n t = t * Real.exp (-(t ^ 2 + α ^ 2) / 2) *
      ∑' n : ℕ, (α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2 := fun t => by
    simp only [hφ]; rw [tsum_mul_left]
  simp only [e] at key
  exact key

lemma Q_nonneg_le_one (α β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ (∫ t in Set.Ioi β, t * Real.exp (-(t ^ 2 + α ^ 2) / 2) *
        ∑' n : ℕ, (α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) ∧
    (∫ t in Set.Ioi β, t * Real.exp (-(t ^ 2 + α ^ 2) / 2) *
        ∑' n : ℕ, (α * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) ≤ 1 := by
  have h := Q_eq α β hβ
  constructor
  · rw [← h.tsum_eq]
    refine tsum_nonneg fun n => ?_
    have := P_nonneg n (u := β ^ 2 / 2) (by positivity)
    positivity
  · have hexp : HasSum (fun n : ℕ => (α ^ 2 / 2) ^ n / (n.factorial : ℝ))
        (Real.exp (α ^ 2 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (α ^ 2 / 2)
    have hb := (hexp.mul_right (Real.exp (β ^ 2 / 2))).mul_left
      (Real.exp (-(α ^ 2 + β ^ 2) / 2))
    have e : Real.exp (-(α ^ 2 + β ^ 2) / 2) *
        (Real.exp (α ^ 2 / 2) * Real.exp (β ^ 2 / 2)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : -(α ^ 2 + β ^ 2) / 2 + (α ^ 2 / 2 + β ^ 2 / 2) = 0 := by ring
      rw [this, Real.exp_zero]
    rw [e] at hb
    refine hasSum_le (fun n => ?_) h hb
    have := P_le_exp n (u := β ^ 2 / 2) (by positivity)
    gcongr

/-- Reindexing the triangular sum over `ℕ × ℕ`. -/
lemma double (C u v S : ℝ) (hC : 0 ≤ C) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : HasSum (fun n : ℕ => C * (u ^ n / (n.factorial : ℝ) * P n v)) S) :
    HasSum (fun p : ℕ × ℕ => C * (u ^ (p.1 + p.2) / ((p.1 + p.2).factorial : ℝ) *
      (v ^ p.2 / (p.2.factorial : ℝ)))) S := by
  set g : ℕ × ℕ → ℝ := fun p => C * (u ^ (p.1 + p.2) / ((p.1 + p.2).factorial : ℝ) *
      (v ^ p.2 / (p.2.factorial : ℝ))) with hg
  have hfib : ∀ n : ℕ, HasSum (fun c : antidiagonal n => g c.1)
      (C * (u ^ n / (n.factorial : ℝ) * P n v)) := by
    intro n
    have h1 := hasSum_fintype (fun c : antidiagonal n => g c.1)
    have h2 : ∑ c : antidiagonal n, g c.1 = C * (u ^ n / (n.factorial : ℝ) * P n v) := by
      rw [Finset.sum_coe_sort (antidiagonal n) g]
      have h3 : ∀ p ∈ antidiagonal n, g p
          = C * (u ^ n / (n.factorial : ℝ)) * (v ^ p.2 / (p.2.factorial : ℝ)) := by
        intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        simp only [hg]; rw [hp]; ring
      rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
      have h4 : ∑ p ∈ antidiagonal n, v ^ p.2 / (p.2.factorial : ℝ) = P n v := by
        rw [← Finset.Nat.sum_antidiagonal_swap]
        exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i _ => v ^ i / (i.factorial : ℝ)) n
      rw [h4]; ring
    rw [h2] at h1; exact h1
  have hsm : Summable (g ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) := by
    rw [summable_sigma_of_nonneg]
    · refine ⟨fun n => (hfib n).summable, ?_⟩
      have : (fun n : ℕ => ∑' c : antidiagonal n, (g ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨n, c⟩)
          = fun n : ℕ => C * (u ^ n / (n.factorial : ℝ) * P n v) :=
        funext fun n => (hfib n).tsum_eq
      rw [this]; exact h.summable
    · intro x; simp only [hg, Function.comp]; positivity
  have h5 := hsm.hasSum.sigma hfib
  have h6 := h5.unique h
  have h7 := hsm.hasSum
  rw [h6] at h7
  exact (Equiv.hasSum_iff Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).1 h7

lemma main_aux (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    HasSum
      (fun p : ℕ × ℕ =>
        b ^ (2 * p.1 + 2 * p.2) * c ^ (2 * p.2)
            * Real.Gamma (1 / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ)) /
          ((2 : ℝ) ^ (p.1 + 2 * p.2 + 1) * (p.2.factorial : ℝ)
            * Real.Gamma ((p.2 : ℝ) + (p.1 : ℝ) + 1)
            * (a + (b ^ 2 + c ^ 2) / 2) ^ ((1 : ℝ) / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ))))
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2) *
        ∫ t in Set.Ioi (c * x), t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) *
          ∑' n : ℕ, (b * x * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2) := by
  set s : ℝ := a + (b ^ 2 + c ^ 2) / 2 with hs
  have hspos : 0 < s := by positivity
  set F : ℝ → ℝ := fun x => Real.exp (-a * x ^ 2) *
        ∫ t in Set.Ioi (c * x), t * Real.exp (-(t ^ 2 + (b * x) ^ 2) / 2) *
          ∑' n : ℕ, (b * x * t / 2) ^ (2 * n) / (n.factorial : ℝ) ^ 2 with hF
  set f : ℕ × ℕ → ℝ → ℝ := fun p x => Real.exp (-a * x ^ 2) *
    (Real.exp (-((b * x) ^ 2 + (c * x) ^ 2) / 2) *
      (((b * x) ^ 2 / 2) ^ (p.1 + p.2) / ((p.1 + p.2).factorial : ℝ) *
        (((c * x) ^ 2 / 2) ^ p.2 / (p.2.factorial : ℝ)))) with hf
  set T : ℕ × ℕ → ℝ := fun p =>
        b ^ (2 * p.1 + 2 * p.2) * c ^ (2 * p.2)
            * Real.Gamma (1 / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ)) /
          ((2 : ℝ) ^ (p.1 + 2 * p.2 + 1) * (p.2.factorial : ℝ)
            * Real.Gamma ((p.2 : ℝ) + (p.1 : ℝ) + 1)
            * s ^ ((1 : ℝ) / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ))) with hT
  set K : ℕ × ℕ → ℝ := fun p => b ^ (2 * p.1 + 2 * p.2) * c ^ (2 * p.2) /
    ((2 : ℝ) ^ (p.1 + 2 * p.2) * (p.2.factorial : ℝ) * ((p.1 + p.2).factorial : ℝ)) with hK
  -- pointwise series
  have hpt : ∀ x : ℝ, 0 < x → HasSum (fun p => f p x) (F x) := by
    intro x hx
    have h1 := Q_eq (b * x) (c * x) (by positivity)
    have h2 := double _ _ _ _ (by positivity) (by positivity) (by positivity) h1
    exact h2.mul_left (Real.exp (-a * x ^ 2))
  have hFle : ∀ x : ℝ, 0 < x → F x ≤ Real.exp (-a * x ^ 2) := by
    intro x hx
    have h := (Q_nonneg_le_one (b * x) (c * x) (by positivity)).2
    simp only [hF]
    calc _ ≤ Real.exp (-a * x ^ 2) * 1 := by gcongr
      _ = _ := mul_one _
  have hfnn : ∀ p x, 0 ≤ f p x := by
    intro p x; simp only [hf]; positivity
  -- closed form of each term
  have hfK : ∀ p, ∀ x ∈ Set.Ioi (0 : ℝ),
      K p * (x ^ ((2 * p.1 + 4 * p.2 : ℕ) : ℝ) * Real.exp (-s * x ^ 2)) = f p x := by
    intro p x hx
    have e : Real.exp (-s * x ^ 2)
        = Real.exp (-a * x ^ 2) * Real.exp (-((b * x) ^ 2 + (c * x) ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; rw [hs]; ring
    rw [Real.rpow_natCast, e]
    simp only [hf, hK]
    have q1 : ((b * x) ^ 2 / 2) ^ (p.1 + p.2) = (b * x) ^ (2 * (p.1 + p.2)) / 2 ^ (p.1 + p.2) := by
      rw [div_pow, ← pow_mul]
    have q2 : ((c * x) ^ 2 / 2) ^ p.2 = (c * x) ^ (2 * p.2) / 2 ^ p.2 := by
      rw [div_pow, ← pow_mul]
    have q3 : (2 : ℝ) ^ (p.1 + 2 * p.2) = 2 ^ (p.1 + p.2) * 2 ^ p.2 := by
      rw [← pow_add]; congr 1; ring
    rw [q1, q2, q3]
    have h1 : ((p.1 + p.2).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (p.2.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hfint : ∀ p, IntegrableOn (f p) (Set.Ioi 0) := by
    intro p
    have h := ((integrable_rpow_mul_exp_neg_mul_sq hspos
      (s := ((2 * p.1 + 4 * p.2 : ℕ) : ℝ)) (by
        have : (0 : ℝ) ≤ ((2 * p.1 + 4 * p.2 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith)).const_mul (K p)).integrableOn (s := Set.Ioi 0)
    exact h.congr_fun (hfK p) measurableSet_Ioi
  have hfval : ∀ p, ∫ x in Set.Ioi (0 : ℝ), f p x = T p := by
    intro p
    rw [← setIntegral_congr_fun measurableSet_Ioi (hfK p), integral_const_mul]
    have hm : (-1 : ℝ) < ((2 * p.1 + 4 * p.2 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((2 * p.1 + 4 * p.2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (by norm_num) hm hspos
    have h' : ∫ x in Set.Ioi (0 : ℝ),
        x ^ ((2 * p.1 + 4 * p.2 : ℕ) : ℝ) * Real.exp (-s * x ^ 2)
        = ∫ x in Set.Ioi (0 : ℝ),
        x ^ ((2 * p.1 + 4 * p.2 : ℕ) : ℝ) * Real.exp (-s * x ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [Real.rpow_two]
    rw [h', h]
    have e1 : (((2 * p.1 + 4 * p.2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ) := by
      push_cast; ring
    have e2 : -(((2 * p.1 + 4 * p.2 : ℕ) : ℝ) + 1) / 2
        = -(1 / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ)) := by
      push_cast; ring
    have e3 : Real.Gamma ((p.2 : ℝ) + (p.1 : ℝ) + 1) = ((p.1 + p.2).factorial : ℝ) := by
      have := Real.Gamma_nat_eq_factorial (p.1 + p.2)
      rw [← this]; congr 1; push_cast; ring
    rw [e1, e2, Real.rpow_neg hspos.le]
    simp only [hT, hK]
    rw [e3]
    have h1 : ((p.1 + p.2).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (p.2.factorial : ℝ) ≠ 0 := by positivity
    have h3 : s ^ ((1 : ℝ) / 2 + (p.1 : ℝ) + 2 * (p.2 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hspos _).ne'
    field_simp
    ring
  have hTnn : 0 ≤ T := by
    intro p
    rw [← hfval p]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ => hfnn p x
  have hTsum : Summable T := by
    refine summable_of_sum_le (c := ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x ^ 2)) hTnn ?_
    intro u
    have h1 : ∑ p ∈ u, T p = ∫ x in Set.Ioi (0 : ℝ), ∑ p ∈ u, f p x := by
      rw [integral_finsetSum u fun p _ => hfint p]
      exact Finset.sum_congr rfl fun p _ => (hfval p).symm
    rw [h1]
    refine setIntegral_mono_on (integrable_finsetSum u fun p _ => hfint p)
      (integrable_exp_neg_mul_sq ha).integrableOn measurableSet_Ioi fun x hx => ?_
    exact (sum_le_hasSum u (fun p _ => hfnn p x) (hpt x hx)).trans (hFle x hx)
  have hnorm : ∀ p, ∫ x in Set.Ioi (0 : ℝ), ‖f p x‖ = T p := by
    intro p
    rw [← hfval p]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => Real.norm_of_nonneg (hfnn p x)
  have key := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Set.Ioi 0))
    (F := f) hfint (by simp only [hnorm]; exact hTsum)
  simp only [hfval] at key
  have hfin : ∫ x in Set.Ioi (0 : ℝ), ∑' p, f p x = ∫ x in Set.Ioi (0 : ℝ), F x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => (hpt x hx).tsum_eq
  rw [hfin] at key
  exact key

end Mo181698

theorem OMA.solution : type_of% @OMA.S_mo_181698.main := by
  intro a b c ha hb hc
  exact Mo181698.main_aux a b c ha hb hc
