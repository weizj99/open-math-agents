import OMAStatements.S_mo_467688

-- Problem: Finding closed form roots for pseudo-trinomial
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_467688.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo467688

open Set OMA.S_mo_467688

lemma u_le_one {c k x : ℝ} (hc : 0 ≤ c) (hk : 0 < k) (hx : 0 ≤ x) :
    (1 + c * x) ^ (-k) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_nonneg hc hx]) (by linarith)

lemma D_pos {d g c k x : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c) (hk : 0 < k)
    (hx : 0 ≤ x) : 0 < d + g * gain c k x := by
  have h := u_le_one hc hk hx
  unfold gain
  nlinarith [mul_nonneg hg (sub_nonneg.2 h)]

lemma hasDerivAt_score {a d g c k x : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 ≤ c)
    (hk : 0 < k) (hx : 0 ≤ x) :
    HasDerivAt (score a d g c k)
      (-(residual a d g c k x) / (d + g * gain c k x) ^ 2) x := by
  have hb : 1 + c * x ≠ 0 := by nlinarith [mul_nonneg hc hx]
  have hD := D_pos hd hg hc hk hx
  have h1 : HasDerivAt (fun x : ℝ => 1 + c * x) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).const_add 1
  have hu : HasDerivAt (fun x : ℝ => (1 + c * x) ^ (-k))
      (c * (-k) * (1 + c * x) ^ (-k - 1)) x := h1.rpow_const (Or.inl hb)
  have hgain : HasDerivAt (fun y : ℝ => gain c k y)
      (-(c * (-k) * (1 + c * x) ^ (-k - 1))) x := hu.const_sub 1
  have hnum : HasDerivAt (fun y : ℝ => a * gain c k y)
      (a * -(c * (-k) * (1 + c * x) ^ (-k - 1))) x := hgain.const_mul a
  have hden : HasDerivAt (fun y : ℝ => d + g * gain c k y)
      (g * -(c * (-k) * (1 + c * x) ^ (-k - 1))) x := (hgain.const_mul g).const_add d
  have hdiv : HasDerivAt (fun y : ℝ => a * gain c k y / (d + g * gain c k y))
      ((a * -(c * (-k) * (1 + c * x) ^ (-k - 1)) * (d + g * gain c k x)
        - a * gain c k x * (g * -(c * (-k) * (1 + c * x) ^ (-k - 1))))
        / (d + g * gain c k x) ^ 2) x := hnum.div hden hD.ne'
  have h2 : HasDerivAt (fun y : ℝ => a * gain c k y / (d + g * gain c k y) - y)
      ((a * -(c * (-k) * (1 + c * x) ^ (-k - 1)) * (d + g * gain c k x)
        - a * gain c k x * (g * -(c * (-k) * (1 + c * x) ^ (-k - 1))))
        / (d + g * gain c k x) ^ 2 - 1) x := hdiv.sub (hasDerivAt_id x)
  have h3 : HasDerivAt (score a d g c k)
      ((a * -(c * (-k) * (1 + c * x) ^ (-k - 1)) * (d + g * gain c k x)
        - a * gain c k x * (g * -(c * (-k) * (1 + c * x) ^ (-k - 1))))
        / (d + g * gain c k x) ^ 2 - 1) x := h2
  refine h3.congr_deriv ?_
  unfold OMA.S_mo_467688.residual
  field_simp
  ring

lemma res_lt {a d g c k x y : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 ≤ g) (hc : 0 < c)
    (hk : 0 < k) (hx : 0 ≤ x) (hxy : x < y) :
    residual a d g c k x < residual a d g c k y := by
  have hbx : 0 < 1 + c * x := by nlinarith [mul_nonneg hc.le hx]
  have hlt : 1 + c * x < 1 + c * y := by nlinarith
  have h1 : (1 + c * y) ^ (-k) ≤ (1 + c * x) ^ (-k) :=
    Real.rpow_le_rpow_of_nonpos hbx hlt.le (by linarith)
  have h2 : (1 + c * y) ^ (-k - 1) < (1 + c * x) ^ (-k - 1) :=
    Real.rpow_lt_rpow_of_neg hbx hlt (by linarith)
  have hDx := D_pos hd hg hc.le hk hx
  have hD : d + g * gain c k x ≤ d + g * gain c k y := by
    unfold gain
    nlinarith [mul_le_mul_of_nonneg_left h1 hg]
  have hsq : (d + g * gain c k x) ^ 2 ≤ (d + g * gain c k y) ^ 2 :=
    pow_le_pow_left₀ hDx.le hD 2
  have hK : 0 < a * d * c * k := by positivity
  unfold OMA.S_mo_467688.residual
  nlinarith [mul_lt_mul_of_pos_left h2 hK]

lemma res_zero (a d g c k : ℝ) : residual a d g c k 0 = d ^ 2 - a * d * c * k := by
  simp [OMA.S_mo_467688.residual, gain]

lemma res_cont {a d g c k x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    ContinuousAt (residual a d g c k) x := by
  have hne : 1 + c * x ≠ 0 := by nlinarith [mul_nonneg hc hx]
  have hb : ContinuousAt (fun x : ℝ => 1 + c * x) x := by fun_prop
  have h1 : ContinuousAt (fun x : ℝ => (1 + c * x) ^ (-k)) x :=
    hb.rpow_const (Or.inl hne)
  have h2 : ContinuousAt (fun x : ℝ => (1 + c * x) ^ (-k - 1)) x :=
    hb.rpow_const (Or.inl hne)
  have h3 : ContinuousAt (fun x : ℝ => (d + g * (1 - (1 + c * x) ^ (-k))) ^ 2
      - a * d * c * k * (1 + c * x) ^ (-k - 1)) x :=
    ((continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub h1))).pow 2).sub
      (continuousAt_const.mul h2)
  exact h3

lemma tpow {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (b ^ (-(1 / 4 : ℝ))) ^ n = b ^ (-(n : ℝ) / 4) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
  congr 1
  ring

end Mo467688

open Set OMA.S_mo_467688 Mo467688 in
theorem OMA.solution : type_of% @OMA.S_mo_467688.main := by
  intro a d g c k ha hd hg hc hk
  rcases hc.eq_or_lt with rfl | hc
  · have hgain : ∀ x, gain 0 k x = 0 := by intro x; simp [gain]
    have hscore : ∀ x, score a d g 0 k x = -x := by intro x; simp [score, hgain]
    have hres : ∀ x, residual a d g 0 k x = d ^ 2 := by intro x; simp [OMA.S_mo_467688.residual, hgain]
    have hd2 : d ^ 2 ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hres]
      constructor
      · intro h
        have h' := h (x / 2) (by linarith)
        rw [hscore, hscore] at h'
        linarith
      · intro h
        exact absurd h hd2
    · constructor
      · rintro ⟨x, ⟨_, hx⟩, _⟩
        rw [hres] at hx
        exact absurd hx hd2
      · intro h
        rw [mul_zero, zero_mul] at h
        linarith
    · intro h
      exact absurd h (lt_irrefl _)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      constructor
      · intro hmax
        have hloc : IsLocalMax (score a d g c k) x :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => hmax y hy)
        have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_score (a := a) hd hg hc.le hk hx.le)
        have hD := D_pos (g := g) (c := c) (k := k) hd hg hc.le hk hx.le
        rw [div_eq_zero_iff] at h0
        rcases h0 with h0 | h0
        · linarith
        · exact absurd h0 (by positivity)
      · intro hres y hy
        rcases lt_trichotomy y x with h | h | h
        · obtain ⟨z, hz, hzeq⟩ := exists_hasDerivAt_eq_slope (score a d g c k)
            (fun z => -(residual a d g c k z) / (d + g * gain c k z) ^ 2) h
            (fun z hz => (hasDerivAt_score (a := a) hd hg hc.le hk
              (by linarith [hz.1] : (0 : ℝ) ≤ z)).continuousAt.continuousWithinAt)
            (fun z hz => hasDerivAt_score hd hg hc.le hk (by linarith [hz.1]))
          have hz0 : (0 : ℝ) ≤ z := by linarith [hz.1]
          have hzneg : residual a d g c k z < 0 := by
            have := res_lt ha hd hg hc hk hz0 hz.2
            linarith
          have hpos : 0 < -(residual a d g c k z) / (d + g * gain c k z) ^ 2 :=
            div_pos (by linarith) (pow_pos (D_pos hd hg hc.le hk hz0) 2)
          have hzeq' : -(residual a d g c k z) / (d + g * gain c k z) ^ 2
              = (score a d g c k x - score a d g c k y) / (x - y) := hzeq
          rw [hzeq'] at hpos
          have := (div_pos_iff_of_pos_right (sub_pos.2 h)).1 hpos
          linarith
        · rw [h]
        · obtain ⟨z, hz, hzeq⟩ := exists_hasDerivAt_eq_slope (score a d g c k)
            (fun z => -(residual a d g c k z) / (d + g * gain c k z) ^ 2) h
            (fun z hz => (hasDerivAt_score (a := a) hd hg hc.le hk
              (by linarith [hz.1] : (0 : ℝ) ≤ z)).continuousAt.continuousWithinAt)
            (fun z hz => hasDerivAt_score hd hg hc.le hk (by linarith [hz.1]))
          have hz0 : (0 : ℝ) ≤ z := by linarith [hz.1]
          have hzpos : 0 < residual a d g c k z := by
            have := res_lt ha hd hg hc hk hx.le hz.1
            linarith
          have hneg : -(residual a d g c k z) / (d + g * gain c k z) ^ 2 < 0 :=
            div_neg_of_neg_of_pos (by linarith) (pow_pos (D_pos hd hg hc.le hk hz0) 2)
          have hzeq' : -(residual a d g c k z) / (d + g * gain c k z) ^ 2
              = (score a d g c k y - score a d g c k x) / (y - x) := hzeq
          rw [hzeq'] at hneg
          have hmul := mul_neg_of_neg_of_pos hneg (sub_pos.2 h)
          rw [div_mul_cancel₀ _ (sub_pos.2 h).ne'] at hmul
          linarith
    · constructor
      · rintro ⟨x, ⟨hx, hx0⟩, _⟩
        by_contra hcon
        rw [not_lt] at hcon
        have h0 : 0 ≤ residual a d g c k 0 := by
          rw [res_zero]
          nlinarith [mul_le_mul_of_nonneg_left hcon hd.le]
        have := res_lt ha hd hg hc hk (le_refl 0) hx
        linarith
      · intro h
        have hX : 0 < a * k / d := by positivity
        have hb1 : 1 ≤ 1 + c * (a * k / d) := by nlinarith [mul_pos hc hX]
        have hbpos : 0 < 1 + c * (a * k / d) := by linarith
        have hbX : d * (1 + c * (a * k / d)) = d + a * c * k := by
          field_simp
        have hw : (1 + c * (a * k / d)) ^ (-k - 1) ≤ (1 + c * (a * k / d))⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
        have hinv : a * d * c * k * (1 + c * (a * k / d))⁻¹ < d ^ 2 := by
          rw [← div_eq_mul_inv, div_lt_iff₀ hbpos]
          nlinarith [mul_pos hd hd, mul_pos (mul_pos ha hc) hk]
        have hK : 0 < a * d * c * k := by positivity
        have hgn : 0 ≤ g * gain c k (a * k / d) := by
          have := u_le_one hc.le hk hX.le
          unfold gain
          exact mul_nonneg hg (sub_nonneg.2 this)
        have hresX : 0 < residual a d g c k (a * k / d) := by
          unfold OMA.S_mo_467688.residual
          nlinarith [mul_le_mul_of_nonneg_left hw hK.le]
        have hres0 : residual a d g c k 0 < 0 := by
          rw [res_zero]
          nlinarith [mul_lt_mul_of_pos_left h hd]
        have hcont : ContinuousOn (residual a d g c k) (Icc 0 (a * k / d)) :=
          fun z hz => (res_cont hc.le hz.1).continuousWithinAt
        obtain ⟨x, hxI, hx0⟩ := intermediate_value_Icc hX.le hcont
          (show (0 : ℝ) ∈ Icc (residual a d g c k 0) (residual a d g c k (a * k / d)) from
            ⟨hres0.le, hresX.le⟩)
        have hxpos : 0 < x := by
          rcases hxI.1.eq_or_lt with h' | h'
          · rw [← h'] at hx0
            linarith
          · exact h'
        refine ⟨x, ⟨hxpos, hx0⟩, ?_⟩
        rintro y ⟨hy, hy0⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · have := res_lt ha hd hg hc hk hy.le h'
          linarith
        · have := res_lt ha hd hg hc hk hxpos.le h'
          linarith
    · intro _ x hx
      have hb1 : 1 < 1 + c * x := by nlinarith [mul_pos hc hx]
      have hb : 0 < 1 + c * x := by linarith
      refine ⟨(1 + c * x) ^ (-(1 / 4 : ℝ)),
        ⟨Real.rpow_pos_of_pos hb _, Real.rpow_lt_one_of_one_lt_of_neg hb1 (by norm_num)⟩,
        ?_, ?_, ?_⟩
      · rw [tpow hb 4]
        have e : (-((4 : ℕ) : ℝ) / 4) = -1 := by norm_num
        rw [e, Real.rpow_neg_one]
        exact inv_mul_cancel₀ hb.ne'
      · unfold OMA.S_mo_467688.residual gain
        rw [tpow hb 5]
        have e : (-(1 / 4 : ℝ) - 1) = -((5 : ℕ) : ℝ) / 4 := by norm_num
        rw [e]
        ring
      · unfold OMA.S_mo_467688.residual gain
        rw [tpow hb 16, tpow hb 20]
        have e2 : (-(4 : ℝ) - 1) = -((20 : ℕ) : ℝ) / 4 := by norm_num
        have e1 : (-(4 : ℝ)) = -((16 : ℕ) : ℝ) / 4 := by norm_num
        rw [e2, e1]
