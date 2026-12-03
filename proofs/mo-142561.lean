import OMAStatements.S_mo_142561

-- Problem: Two sets of independent Bernoulli random variables
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_142561.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO142561

open OMA.S_mo_142561 Filter
open scoped BigOperators Topology

noncomputable section

theorem sv_true : signValue true = 1 := by simp [signValue]

theorem sv_false : signValue false = -1 := by simp [signValue]

/-- Product-sum exchange for two rows. -/
theorem sum_sum_prod {n : ℕ} {R : Type*} [CommSemiring R] (G : Fin n → Bool → Bool → R) :
    ∑ x : Signs n, ∑ z : Signs n, ∏ l, G l (x l) (z l) = ∏ l, ∑ a, ∑ b, G l a b := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum]

/-- The law of n iid sign pairs with correlation c. -/
def q (n : ℕ) (c : ℝ) (x z : Signs n) : ℝ :=
  ∏ i : Fin n, ((1 + c * signValue (x i) * signValue (z i)) / 4)

theorem q_nonneg {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x z : Signs n) :
    0 ≤ q n c x z := by
  refine Finset.prod_nonneg fun i _ => ?_
  have h : ∀ a b : Bool, 0 ≤ (1 + c * signValue a * signValue b) / 4 := by
    intro a b
    cases a <;> cases b <;> simp only [sv_true, sv_false] <;> linarith
  exact h _ _

theorem sum_q_z {n : ℕ} (c : ℝ) (x : Signs n) : ∑ z : Signs n, q n c x z = (1 / 2 : ℝ) ^ n := by
  refine Eq.trans (Fintype.prod_sum
    (fun (i : Fin n) (b : Bool) => (1 + c * signValue (x i) * signValue b) / 4)).symm ?_
  have h : ∀ i : Fin n, ∑ b : Bool, (1 + c * signValue (x i) * signValue b) / 4 = 1 / 2 := by
    intro i
    rw [Fintype.sum_bool, sv_true, sv_false]
    ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem sum_q_x {n : ℕ} (c : ℝ) (z : Signs n) : ∑ x : Signs n, q n c x z = (1 / 2 : ℝ) ^ n := by
  refine Eq.trans (Fintype.prod_sum
    (fun (i : Fin n) (a : Bool) => (1 + c * signValue a * signValue (z i)) / 4)).symm ?_
  have h : ∀ i : Fin n, ∑ a : Bool, (1 + c * signValue a * signValue (z i)) / 4 = 1 / 2 := by
    intro i
    rw [Fintype.sum_bool, sv_true, sv_false]
    ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem fac (c : ℝ) (p r : Prop) [Decidable p] [Decidable r] :
    ∑ a : Bool, ∑ b : Bool, (1 + c * signValue a * signValue b) / 4 *
      (if p then signValue a else 1) * (if r then signValue b else 1) =
      if p then (if r then c else 0) else (if r then 0 else 1) := by
  simp only [Fintype.sum_bool, sv_true, sv_false]
  split_ifs <;> ring

theorem cov_q {n : ℕ} (c : ℝ) (i l : Fin n) :
    ∑ x : Signs n, ∑ z : Signs n, q n c x z * signValue (x i) * signValue (z l) =
      if l = i then c else 0 := by
  have h : ∀ x z : Signs n, q n c x z * signValue (x i) * signValue (z l) =
      ∏ l' : Fin n, ((1 + c * signValue (x l') * signValue (z l')) / 4 *
        (if l' = i then signValue (x l') else 1) * (if l' = l then signValue (z l') else 1)) := by
    intro x z
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [q]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => h x z).trans ?_
  refine (sum_sum_prod (fun (l' : Fin n) (a b : Bool) =>
    (1 + c * signValue a * signValue b) / 4 *
        (if l' = i then signValue a else 1) * (if l' = l then signValue b else 1))).trans ?_
  simp only [fac]
  by_cases hli : l = i
  · subst hli
    rw [Finset.prod_eq_single l]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · rw [if_neg hli]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [Ne.symm hli]

/-- Number of cyclic shifts k with y = z shifted by k. -/
def cnt (m : ℕ) (y z : Signs (m + 1)) : ℝ :=
  ∑ k : Fin (m + 1), if y = (fun i => z (i + k)) then 1 else 0

theorem cnt_nonneg (m : ℕ) (y z : Signs (m + 1)) : 0 ≤ cnt m y z := by
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs <;> norm_num

theorem sum_cnt_mul (m : ℕ) (z : Signs (m + 1)) (g : Signs (m + 1) → ℝ) :
    ∑ y : Signs (m + 1), cnt m y z * g y = ∑ k : Fin (m + 1), g (fun i => z (i + k)) := by
  unfold cnt
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem sum_cnt_y (m : ℕ) (z : Signs (m + 1)) :
    ∑ y : Signs (m + 1), cnt m y z = ((m + 1 : ℕ) : ℝ) := by
  have h := sum_cnt_mul m z (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp

theorem sum_cnt_z (m : ℕ) (y : Signs (m + 1)) :
    ∑ z : Signs (m + 1), cnt m y z = ((m + 1 : ℕ) : ℝ) := by
  unfold cnt
  rw [Finset.sum_comm]
  have key : ∀ (k : Fin (m + 1)) (z : Signs (m + 1)),
      (if y = (fun i => z (i + k)) then (1 : ℝ) else 0) =
        if z = (fun i => y (i - k)) then 1 else 0 := by
    intro k z
    have hiff : (y = fun i => z (i + k)) ↔ z = fun i => y (i - k) := by
      constructor
      · intro h
        funext i
        rw [h]
        simp
      · intro h
        funext i
        rw [h]
        simp
    by_cases h : y = fun i => z (i + k)
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]
  simp_rw [key]
  simp

/-- The coupling: iid pairs (x,z), and y a uniformly random cyclic shift of z. -/
def W (m : ℕ) (c : ℝ) (x y z : Signs (m + 1)) : ℝ :=
  q (m + 1) c x z * (1 / ((m + 1 : ℕ) : ℝ) * cnt m y z)

def P (c : ℝ) : Laws := fun n =>
  match n with
  | 0 => fun _ _ => 0
  | (m + 1) => fun x y => ∑ z : Signs (m + 1), W m c x y z

theorem W_nonneg {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x y z : Signs (m + 1)) :
    0 ≤ W m c x y z :=
  mul_nonneg (q_nonneg hc0 hc1 x z) (mul_nonneg (by positivity) (cnt_nonneg m y z))

theorem W_sum_y (m : ℕ) (c : ℝ) (x z : Signs (m + 1)) :
    ∑ y : Signs (m + 1), W m c x y z = q (m + 1) c x z := by
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold W
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_cnt_y, one_div, inv_mul_cancel₀ hN, mul_one]

theorem pairing {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (m : ℕ) :
    AdmitsIndependentPairing c (P c (m + 1)) := by
  refine ⟨W m c, W_nonneg hc0 hc1, fun x y => rfl, fun x z => W_sum_y m c x z, ?_⟩
  intro x y z h
  have hc : cnt m y z ≠ 0 := by
    intro h0
    simp [W, h0] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hy : y = fun i => z (i + k) := by
    by_contra hne
    rw [if_neg hne] at hk
    exact hk rfl
  refine ⟨Equiv.subRight k, fun i => ?_⟩
  rw [hy]
  simp

theorem pairing_all {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) (hn : 0 < n) :
    AdmitsIndependentPairing c (P c n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact pairing hc0 hc1 m

theorem source {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : SourceHypotheses c (P c) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact Finset.sum_nonneg fun z _ => W_nonneg hc0 hc1 x y z
  · intro x
    show ∑ y : Signs (m + 1), ∑ z : Signs (m + 1), W m c x y z = _
    rw [Finset.sum_comm]
    simp_rw [W_sum_y]
    exact sum_q_z c x
  · intro y
    show ∑ x : Signs (m + 1), ∑ z : Signs (m + 1), W m c x y z = _
    rw [Finset.sum_comm]
    simp_rw [W, ← Finset.sum_mul, sum_q_x, ← Finset.mul_sum, sum_cnt_z]
    field_simp
  · intro i j
    show ∑ x : Signs (m + 1), ∑ y : Signs (m + 1),
      (∑ z : Signs (m + 1), W m c x y z) * signValue (x i) * signValue (y j) = _
    have hx : ∀ x : Signs (m + 1), ∑ y : Signs (m + 1),
        (∑ z : Signs (m + 1), W m c x y z) * signValue (x i) * signValue (y j) =
        ∑ z : Signs (m + 1), ∑ l : Fin (m + 1),
          1 / ((m + 1 : ℕ) : ℝ) * (q (m + 1) c x z * signValue (x i) * signValue (z l)) := by
      intro x
      have e1 : ∀ y : Signs (m + 1),
          (∑ z : Signs (m + 1), W m c x y z) * signValue (x i) * signValue (y j) =
          ∑ z : Signs (m + 1), q (m + 1) c x z * (1 / ((m + 1 : ℕ) : ℝ)) * signValue (x i) *
            (cnt m y z * signValue (y j)) := by
        intro y
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold W
        ring
      simp_rw [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum, sum_cnt_mul m z (fun y => signValue (y j))]
      have e2 : ∑ k : Fin (m + 1), signValue (z (j + k)) = ∑ l : Fin (m + 1), signValue (z l) :=
        Equiv.sum_comp (Equiv.addLeft j) (fun l => signValue (z l))
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp_rw [hx]
    have e3 : ∑ x : Signs (m + 1), ∑ z : Signs (m + 1), ∑ l : Fin (m + 1),
          1 / ((m + 1 : ℕ) : ℝ) * (q (m + 1) c x z * signValue (x i) * signValue (z l)) =
        ∑ l : Fin (m + 1), 1 / ((m + 1 : ℕ) : ℝ) *
          ∑ x : Signs (m + 1), ∑ z : Signs (m + 1),
            q (m + 1) c x z * signValue (x i) * signValue (z l) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [e3]
    simp_rw [cov_q]
    simp
    field_simp

/-! ### The characteristic function of the iid pairs -/

theorem term (r θ : ℝ) :
    ((r : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ : ℝ) : ℂ)) =
      ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

theorem one_pair (c u v : ℝ) :
    ∑ a : Bool, ∑ b : Bool, (((1 + c * signValue a * signValue b) / 4 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((u * signValue a + v * signValue b : ℝ) : ℂ)) =
      (((1 + c) / 2 * Real.cos (u + v) + (1 - c) / 2 * Real.cos (u - v) : ℝ) : ℂ) := by
  simp only [Fintype.sum_bool, sv_true, sv_false, term]
  have e1 : u * 1 + v * 1 = u + v := by ring
  have e2 : u * 1 + v * -1 = u - v := by ring
  have e3 : u * -1 + v * 1 = -(u - v) := by ring
  have e4 : u * -1 + v * -1 = -(u + v) := by ring
  rw [e1, e2, e3, e4, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

def R (c s t : ℝ) (n : ℕ) : ℝ :=
  (1 + c) / 2 * Real.cos ((s + t) / Real.sqrt n) + (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt n)

theorem char_q (n : ℕ) (c s t : ℝ) :
    ∑ x : Signs n, ∑ z : Signs n, ((q n c x z : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt (n : ℝ) : ℝ) : ℂ)) =
      (((R c s t n) ^ n : ℝ) : ℂ) := by
  have h : ∀ x z : Signs n, ((q n c x z : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt (n : ℝ) : ℝ) : ℂ)) =
      ∏ l : Fin n, ((((1 + c * signValue (x l) * signValue (z l)) / 4 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s / Real.sqrt n * signValue (x l) +
          t / Real.sqrt n * signValue (z l) : ℝ) : ℂ))) := by
    intro x z
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
    congr 1
    · simp [q]
    · congr 3
      unfold rowSum
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => h x z).trans ?_
  refine (sum_sum_prod (fun (_ : Fin n) (a b : Bool) =>
    (((1 + c * signValue a * signValue b) / 4 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((s / Real.sqrt n * signValue a +
          t / Real.sqrt n * signValue b : ℝ) : ℂ)))).trans ?_
  simp only [one_pair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e1 : s / Real.sqrt n + t / Real.sqrt n = (s + t) / Real.sqrt n := by ring
  have e2 : s / Real.sqrt n - t / Real.sqrt n = (s - t) / Real.sqrt n := by ring
  rw [e1, e2]
  simp [R]

theorem cos_lim (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (a / Real.sqrt n) - 1)) atTop (𝓝 (-a ^ 2 / 2)) := by
  have ev : ∀ᶠ n : ℕ in atTop,
      ‖(n : ℝ) * (Real.cos (a / Real.sqrt n) - (1 - (a / Real.sqrt n) ^ 2 / 2))‖ ≤
        a ^ 4 * (5 / 96) / n := by
    filter_upwards [eventually_ge_atTop (max 1 ⌈a ^ 2⌉₊)] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have hna : a ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have hpos : (0 : ℝ) < n := by linarith
    have hx2 : (a / Real.sqrt n) ^ 2 = a ^ 2 / n := by rw [div_pow, Real.sq_sqrt hpos.le]
    have hx1 : |a / Real.sqrt n| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, hx2, div_le_one hpos]
      exact hna
    have hb := Real.cos_bound hx1
    have h4 : |a / Real.sqrt n| ^ 4 = a ^ 4 / (n : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, hx2, div_pow]
      ring
    rw [h4] at hb
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    calc (n : ℝ) * |Real.cos (a / Real.sqrt n) - (1 - (a / Real.sqrt n) ^ 2 / 2)|
        ≤ (n : ℝ) * (a ^ 4 / (n : ℝ) ^ 2 * (5 / 96)) := by gcongr
      _ = a ^ 4 * (5 / 96) / n := by
        field_simp
  have h0 : Tendsto (fun n : ℕ =>
      (n : ℝ) * (Real.cos (a / Real.sqrt n) - (1 - (a / Real.sqrt n) ^ 2 / 2))) atTop (𝓝 0) :=
    squeeze_zero_norm' ev (tendsto_const_div_atTop_nhds_zero_nat _)
  have h1 := h0.const_add (-a ^ 2 / 2)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx2 : (a / Real.sqrt n) ^ 2 = a ^ 2 / n := by rw [div_pow, Real.sq_sqrt hpos.le]
  rw [hx2]
  field_simp
  ring

theorem R_lim (c s t : ℝ) :
    Tendsto (fun n : ℕ => (R c s t n) ^ n) atTop
      (𝓝 (Real.exp (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2))) := by
  have h := ((cos_lim (s + t)).const_mul ((1 + c) / 2)).add
    ((cos_lim (s - t)).const_mul ((1 - c) / 2))
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (R c s t n - 1)) atTop
      (𝓝 (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2)) := by
    convert h using 1
    · ext n
      simp only [R]
      ring
    · congr 1
      ring
  have h3 := Real.tendsto_one_add_pow_exp_of_tendsto h2
  simpa using h3

/-- Part 2: a pairing forces the Gaussian limit. -/
theorem pairing_gaussian (c : ℝ) (p : Laws)
    (h : ∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) : GaussianLimit c p := by
  intro s t
  have key : ∀ n : ℕ, 0 < n → sumsChar (p n) s t = (((R c s t n) ^ n : ℝ) : ℂ) := by
    intro n hn
    obtain ⟨w, hw0, hwp, hwq, hws⟩ := h n hn
    unfold sumsChar
    rw [← char_q]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑ y : Signs n, (p n x y : ℂ) * Complex.exp
          (Complex.I * (((s * rowSum x + t * rowSum y) / Real.sqrt (n : ℝ) : ℝ) : ℂ))
        = ∑ y : Signs n, ∑ z : Signs n, (w x y z : ℂ) * Complex.exp
          (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt (n : ℝ) : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← hwp x y, Complex.ofReal_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rcases (hw0 x y z).eq_or_lt with h0 | hpos
          · rw [← h0]
            simp
          · obtain ⟨σ, hσ⟩ := hws x y z hpos
            have hrow : rowSum z = rowSum y := by
              unfold rowSum
              simp_rw [hσ]
              exact Equiv.sum_comp σ (fun i => signValue (y i))
            rw [hrow]
      _ = ∑ z : Signs n, ∑ y : Signs n, (w x y z : ℂ) * Complex.exp
          (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt (n : ℝ) : ℝ) : ℂ)) :=
          Finset.sum_comm
      _ = ∑ z : Signs n, ((q n c x z : ℝ) : ℂ) * Complex.exp
          (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt (n : ℝ) : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, hwq x z]
          rfl
  have hlim := (Complex.continuous_ofReal.tendsto _).comp (R_lim c s t)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (key n hn).symm

/-! ### Part 3: the mixture counterexample -/

def mix (c : ℝ) : Laws := fun n x y => c * P 1 n x y + (1 - c) * P 0 n x y

theorem mix_source {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : SourceHypotheses c (mix c) := by
  intro n hn
  obtain ⟨a1, a2, a3, a4⟩ := source (c := 1) zero_le_one le_rfl n hn
  obtain ⟨b1, b2, b3, b4⟩ := source (c := 0) le_rfl zero_le_one n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact add_nonneg (mul_nonneg hc0 (a1 x y)) (mul_nonneg (sub_nonneg.2 hc1) (b1 x y))
  · intro x
    simp only [mix]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a2, b2]
    ring
  · intro y
    simp only [mix]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a3, b3]
    ring
  · intro i j
    have e : ∀ x y : Signs n, mix c n x y * signValue (x i) * signValue (y j) =
        c * (P 1 n x y * signValue (x i) * signValue (y j)) +
          (1 - c) * (P 0 n x y * signValue (x i) * signValue (y j)) := by
      intro x y
      simp only [mix]
      ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [a4, b4]
    ring

theorem mix_char (c : ℝ) (n : ℕ) (s t : ℝ) :
    sumsChar (mix c n) s t =
      (c : ℂ) * sumsChar (P 1 n) s t + ((1 - c : ℝ) : ℂ) * sumsChar (P 0 n) s t := by
  unfold sumsChar
  simp only [mix]
  push_cast
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

theorem mix_not_gaussian {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : ¬ GaussianLimit c (mix c) := by
  intro hG
  have hlim := hG 1 1
  have h1 := pairing_gaussian 1 (P 1) (pairing_all zero_le_one le_rfl) 1 1
  have h0 := pairing_gaussian 0 (P 0) (pairing_all le_rfl zero_le_one) 1 1
  have hmix := (h1.const_mul (c : ℂ)).add (h0.const_mul ((1 - c : ℝ) : ℂ))
  have heq := tendsto_nhds_unique hlim (hmix.congr (fun n => (mix_char c n 1 1).symm))
  have hr : Real.exp (-((1 : ℝ) ^ 2 + 2 * c * 1 * 1 + 1 ^ 2) / 2) =
      c * Real.exp (-((1 : ℝ) ^ 2 + 2 * 1 * 1 * 1 + 1 ^ 2) / 2) +
        (1 - c) * Real.exp (-((1 : ℝ) ^ 2 + 2 * 0 * 1 * 1 + 1 ^ 2) / 2) := by
    exact_mod_cast heq
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by norm_num) hc0 (sub_pos.2 hc1) (by ring)
  simp only [smul_eq_mul] at hconv
  have e1 : -((1 : ℝ) ^ 2 + 2 * c * 1 * 1 + 1 ^ 2) / 2 = c * -2 + (1 - c) * -1 := by ring
  have e2 : -((1 : ℝ) ^ 2 + 2 * 1 * 1 * 1 + 1 ^ 2) / 2 = -2 := by norm_num
  have e3 : -((1 : ℝ) ^ 2 + 2 * 0 * 1 * 1 + 1 ^ 2) / 2 = -1 := by norm_num
  rw [e1, e2, e3] at hr
  linarith

end

end MO142561

theorem OMA.solution : type_of% @OMA.S_mo_142561.main := by
  intro c hc0 hc1
  refine ⟨⟨MO142561.P c, MO142561.source hc0.le hc1, MO142561.pairing_all hc0.le hc1⟩,
    fun p _ h => MO142561.pairing_gaussian c p h, fun hlt => ?_⟩
  exact ⟨MO142561.mix c, MO142561.mix_source hc0.le hc1, MO142561.mix_not_gaussian hc0 hlt⟩
