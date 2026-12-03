import OMAStatements.S_mo_210007

-- Problem: Customers and Anti-Customer Queueing Problem: What is the Customer delete probability
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_210007.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo210007
noncomputable section
open OMA.S_mo_210007 OMA.S_mo_210007.AntiPath OMA.S_mo_210007.AntiDynamics
  OMA.S_mo_210007.AntiStream OMA.S_mo_210007.AntiPath.Event Finset

lemma sum_event (g : Event → ℝ) : ∑ e, g e = g arrival + g service + g anti + g leave := by
  rw [show (Finset.univ : Finset Event) = {arrival, service, anti, leave} from rfl]
  simp [Finset.sum_insert]
  ring

lemma scale_pos {r : Rates} (hr : Positive r) : 0 < scale r.lam r.mu r.a r.v := by
  unfold scale; linarith [hr.lam, hr.mu, hr.a, hr.v]

lemma sumP (r : Rates) (g : Event → ℝ) :
    ∑ e, probability r e * g e = (r.lam * g arrival + r.mu * g service + r.a * g anti
      + r.v * g leave) / scale r.lam r.mu r.a r.v := by
  rw [sum_event]; simp only [probability]; ring

lemma sumP1 {r : Rates} (hr : Positive r) : ∑ e, probability r e = 1 := by
  have h := sumP r (fun _ => 1)
  simp only [mul_one] at h
  rw [h, div_eq_one_iff_eq (scale_pos hr).ne']
  unfold scale; ring

lemma prob_nonneg {r : Rates} (hr : Positive r) (e : Event) : 0 ≤ probability r e := by
  have := scale_pos hr
  cases e <;> simp only [probability] <;> apply div_nonneg <;>
    linarith [hr.lam, hr.mu, hr.a, hr.v]

lemma weight_nonneg {r : Rates} (hr : Positive r) {N : ℕ} (w : Word N) : 0 ≤ weight r w :=
  Finset.prod_nonneg fun j _ => prob_nonneg hr _

lemma exp_succ (r : Rates) (N : ℕ) (F : Word (N+1) → ℝ) :
    expectation r (N+1) F
      = ∑ e, probability r e * expectation r N (fun w => F (Fin.cons e w)) := by
  unfold expectation weight
  rw [← (Fin.consEquiv (fun _ => Event)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma exp_mono {r : Rates} (hr : Positive r) {N : ℕ} {f g : Word N → ℝ} (h : ∀ w, f w ≤ g w) :
    expectation r N f ≤ expectation r N g :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (weight_nonneg hr w)

lemma exp_const {r : Rates} (hr : Positive r) (N : ℕ) (k : ℝ) :
    expectation r N (fun _ => k) = k := by
  induction N with
  | zero => simp [expectation, weight]
  | succ N ih => rw [exp_succ]; simp only [ih]; rw [← Finset.sum_mul, sumP1 hr, one_mul]

lemma exp_lin {r : Rates} (hr : Positive r) (N : ℕ) (f g : Word N → ℝ) (α β k : ℝ) :
    expectation r N (fun w => α * f w + β * g w + k)
      = α * expectation r N f + β * expectation r N g + k := by
  have h1 : ∑ w : Word N, weight r w * k = k := exp_const hr N k
  unfold expectation
  conv_rhs => rw [← h1]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

lemma exp_const_add {r : Rates} (hr : Positive r) (N : ℕ) (x : ℝ) (g : Word N → ℝ) :
    expectation r N (fun w => x + g w) = x + expectation r N g := by
  have := exp_lin hr N g g 1 0 x
  calc expectation r N (fun w => x + g w)
      = expectation r N (fun w => 1 * g w + 0 * g w + x) := by congr 1; funext w; ring
    _ = _ := by rw [this]; ring

lemma exp_sq {r : Rates} (hr : Positive r) (N : ℕ) (x : ℝ) (g : Word N → ℝ) :
    expectation r N (fun w => (x + g w)^2)
      = x^2 + 2*x*expectation r N g + expectation r N (fun w => g w ^2) := by
  have := exp_lin hr N g (fun w => g w ^2) (2*x) 1 (x^2)
  calc expectation r N (fun w => (x + g w)^2)
      = expectation r N (fun w => 2 * x * g w + 1 * g w ^ 2 + x ^ 2) := by
        congr 1; funext w; ring
    _ = _ := by rw [this]; ring

lemma exp_count_le {r : Rates} (hr : Positive r) (ξ : ℕ → Event → ℝ) (K : ℝ)
    (h : ∀ s, ∑ e, probability r e * ξ s e ≤ K) :
    ∀ N s, expectation r N (fun w => count ξ N s w) ≤ K * N := by
  intro N; induction N with
  | zero => intro s; simp [count, exp_const hr]
  | succ N ih =>
    intro s
    rw [exp_succ]
    simp only [count, Fin.cons_zero, Fin.tail_cons]
    have h2 : ∀ e, probability r e * expectation r N (fun w => ξ s e + count ξ N (move s e) w)
        ≤ probability r e * ξ s e + probability r e * (K * N) := by
      intro e
      rw [exp_const_add hr, mul_add]
      have := mul_le_mul_of_nonneg_left (ih (move s e)) (prob_nonneg hr e)
      linarith
    calc _ ≤ ∑ e, (probability r e * ξ s e + probability r e * (K*N)) :=
          Finset.sum_le_sum fun e _ => h2 e
      _ = ∑ e, probability r e * ξ s e + (K*N) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, sumP1 hr, one_mul]
      _ ≤ _ := by push_cast; linarith [h s]

lemma exp_count_zero {r : Rates} (hr : Positive r) (ξ : ℕ → Event → ℝ)
    (h : ∀ s, ∑ e, probability r e * ξ s e = 0) :
    ∀ N s, expectation r N (fun w => count ξ N s w) = 0 := by
  intro N; induction N with
  | zero => intro s; simp [count, exp_const hr]
  | succ N ih =>
    intro s
    rw [exp_succ]
    simp only [count, Fin.cons_zero, Fin.tail_cons]
    simp_rw [exp_const_add hr, ih, add_zero]
    exact h s

lemma exp_count_sq {r : Rates} (hr : Positive r) (ξ : ℕ → Event → ℝ) (B : ℝ)
    (h : ∀ s, ∑ e, probability r e * ξ s e = 0) (hB : ∀ s e, ξ s e ^ 2 ≤ B) :
    ∀ N s, expectation r N (fun w => (count ξ N s w)^2) ≤ B * N := by
  intro N; induction N with
  | zero => intro s; simp [count, exp_const hr]
  | succ N ih =>
    intro s
    rw [exp_succ]
    simp only [count, Fin.cons_zero, Fin.tail_cons]
    have h2 : ∀ e, probability r e *
        expectation r N (fun w => (ξ s e + count ξ N (move s e) w)^2)
        ≤ probability r e * (B + B * N) := by
      intro e
      rw [exp_sq hr, exp_count_zero hr ξ h, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (add_le_add (hB s e) (ih _)) (prob_nonneg hr e)
    calc _ ≤ ∑ e, probability r e * (B + B * N) := Finset.sum_le_sum fun e _ => h2 e
      _ = B + B * N := by rw [← Finset.sum_mul, sumP1 hr, one_mul]
      _ = _ := by push_cast; ring

lemma count_decomp (c c1 c2 : ℕ → Event → ℝ) (k m : ℝ) (h : ℕ → ℝ)
    (H : ∀ s e, c s e = c1 s e + k + m * c2 s e + (h (move s e) - h s)) :
    ∀ N s (w : Word N), count c N s w
      = count c1 N s w + N * k + m * count c2 N s w + (h (endpoint N s w) - h s) := by
  intro N; induction N with
  | zero => intro s w; simp [count, endpoint]
  | succ N ih => intro s w; simp only [count, endpoint]; rw [ih, H]; push_cast; ring

lemma count_zero : ∀ N s (w : Word N), count (fun _ _ => (0:ℝ)) N s w = 0 := by
  intro N; induction N with
  | zero => intro s w; simp [count]
  | succ N ih => intro s w; simp only [count]; rw [ih]; ring

lemma count_abs_le (c c' : ℕ → Event → ℝ) (H : ∀ s e, |c s e| ≤ c' s e) :
    ∀ N s (w : Word N), |count c N s w| ≤ count c' N s w := by
  intro N; induction N with
  | zero => intro s w; simp [count]
  | succ N ih =>
    intro s w; simp only [count]
    exact (abs_add_le _ _).trans (add_le_add (H _ _) (ih _ _))

/-- number of customers -/
def cc (s : ℕ) : ℝ := ((s - 1 : ℕ) : ℝ)

lemma cc_nonneg (s : ℕ) : 0 ≤ cc s := Nat.cast_nonneg _

lemma cc_le (s : ℕ) : cc s ≤ s := by unfold cc; exact_mod_cast Nat.sub_le s 1

lemma cc_drift {r : Rates} (hr : Positive r) (hle : r.lam ≤ r.mu + r.a) (s : ℕ) :
    ∑ e, probability r e * (cc (move s e)^2 - cc s ^2) ≤ 1 := by
  have hS := scale_pos hr
  rw [sumP, div_le_one hS]
  have hl := hr.lam; have hm := hr.mu; have ha := hr.a; have hv := hr.v
  rcases s with _|_|k
  · simp [move, serviceMove, waitMove, cc, scale]; unfold scale at hS; linarith
  · simp [move, serviceMove, waitMove, cc, scale]; linarith
  · simp [move, serviceMove, waitMove, cc, scale]
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg hk (sub_nonneg.2 hle)]

lemma exp_cc {r : Rates} (hr : Positive r) (hle : r.lam ≤ r.mu + r.a) (N s : ℕ) :
    expectation r N (fun w => cc (endpoint N s w)^2) ≤ cc s ^2 + N := by
  have h1 := exp_count_le hr (fun s e => cc (move s e)^2 - cc s ^2) 1 (cc_drift hr hle) N s
  have h2 := count_decomp (fun s e => cc (move s e)^2 - cc s ^2) (fun _ _ => 0) (fun _ _ => 0)
    0 0 (fun s => cc s ^2) (fun s e => by ring) N s
  have h3 : (fun w => cc (endpoint N s w)^2)
      = fun w => 1 * count (fun s e => cc (move s e)^2 - cc s ^2) N s w + 0 * 0 + cc s ^2 := by
    funext w; rw [h2, count_zero]; ring
  rw [h3, exp_lin hr]
  linarith

/-! ### Part 4 -/

def Dn (r : Rates) : ℝ := (r.mu+r.a)*(r.v+r.a)+r.mu*r.lam
def c0 (r : Rates) : ℝ := r.a*r.mu/Dn r
def h0 (r : Rates) : ℝ := r.lam*r.mu/Dn r
def ff (r : Rates) : ℝ := r.a*(r.mu+r.a+r.v)/Dn r
def hh (r : Rates) (s : ℕ) : ℝ := (if s = 0 then h0 r else 0) - c0 r * cc s

lemma Dn_pos {r : Rates} (hr : Positive r) : 0 < Dn r := by
  unfold Dn
  have := mul_pos (add_pos hr.mu hr.a) (add_pos hr.v hr.a)
  have := mul_pos hr.mu hr.lam
  linarith

lemma c0_bd {r : Rates} (hr : Positive r) : 0 ≤ c0 r ∧ c0 r ≤ 1 := by
  have hl := hr.lam; have hm := hr.mu; have ha := hr.a; have hv := hr.v
  have hD := Dn_pos hr
  refine ⟨div_nonneg (by positivity) hD.le, ?_⟩
  unfold c0; rw [div_le_one hD]; unfold Dn; nlinarith [mul_pos hm hl, mul_pos hm hv, mul_pos ha hv, mul_pos ha ha]

lemma h0_bd {r : Rates} (hr : Positive r) : 0 ≤ h0 r ∧ h0 r ≤ 1 := by
  have hl := hr.lam; have hm := hr.mu; have ha := hr.a; have hv := hr.v
  have hD := Dn_pos hr
  refine ⟨div_nonneg (by positivity) hD.le, ?_⟩
  unfold h0; rw [div_le_one hD]; unfold Dn; nlinarith [mul_pos hm hl, mul_pos hm hv, mul_pos ha hv, mul_pos ha ha, mul_pos hm ha]

lemma ff_bd {r : Rates} (hr : Positive r) : 0 ≤ ff r ∧ ff r ≤ 1 := by
  have hl := hr.lam; have hm := hr.mu; have ha := hr.a; have hv := hr.v
  have hD := Dn_pos hr
  refine ⟨div_nonneg (by positivity) hD.le, ?_⟩
  unfold ff; rw [div_le_one hD]; unfold Dn; nlinarith [mul_pos hm hl, mul_pos hm hv, mul_pos ha hv, mul_pos ha ha, mul_pos hm ha]

def xi1 (r : Rates) (s : ℕ) (e : Event) : ℝ :=
  deleted s e - ff r * removed s e + (hh r (move s e) - hh r s)

lemma xi1_mean {r : Rates} (hr : Positive r) (s : ℕ) :
    ∑ e, probability r e * xi1 r s e = 0 := by
  have hS := scale_pos hr
  have hD := (Dn_pos hr).ne'
  rw [sumP, div_eq_zero_iff]; left
  rcases s with _|_|k
  · simp [xi1, deleted, removed, move, serviceMove, waitMove, hh, cc, ff, h0, c0]
    field_simp; unfold Dn; ring
  · simp [xi1, deleted, removed, move, serviceMove, waitMove, hh, cc, ff, h0, c0]
    field_simp; unfold Dn; ring
  · simp [xi1, deleted, removed, move, serviceMove, waitMove, hh, cc, ff, h0, c0]
    field_simp; unfold Dn; ring

lemma del_rem_cases (s : ℕ) (e : Event) :
    (deleted s e = 0 ∧ removed s e = 0) ∨ (deleted s e = 1 ∧ removed s e = 1)
      ∨ (deleted s e = 0 ∧ removed s e = 1) := by
  cases e <;> simp only [deleted, removed] <;> split_ifs <;> simp_all

lemma move_cases (s : ℕ) (e : Event) : move s e = s ∨ move s e = s + 1 ∨ move s e + 1 = s := by
  rcases s with _|_|k <;> cases e <;> simp [move, serviceMove, waitMove]

lemma hh_step {r : Rates} (hr : Positive r) (s : ℕ) : |hh r (s+1) - hh r s| ≤ 1 := by
  obtain ⟨a1, a2⟩ := c0_bd hr
  obtain ⟨b1, b2⟩ := h0_bd hr
  rcases s with _|k
  · simp [hh, cc]; rw [abs_le]; constructor <;> linarith
  · simp [hh, cc]; rw [abs_le]; constructor <;> linarith

lemma xi1_sq {r : Rates} (hr : Positive r) (s : ℕ) (e : Event) : xi1 r s e ^ 2 ≤ 4 := by
  obtain ⟨f1, f2⟩ := ff_bd hr
  have hx : |deleted s e - ff r * removed s e| ≤ 1 := by
    rw [abs_le]
    rcases del_rem_cases s e with ⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩ <;> rw [h1, h2] <;>
      constructor <;> linarith
  have hy : |hh r (move s e) - hh r s| ≤ 1 := by
    rcases move_cases s e with h|h|h
    · rw [h]; simp
    · rw [h]; exact hh_step hr s
    · have := hh_step hr (move s e); rw [h] at this; rwa [abs_sub_comm]
  rw [abs_le] at hx hy
  unfold xi1
  nlinarith [hx.1, hx.2, hy.1, hy.2]

lemma hh_diff {r : Rates} (hr : Positive r) (s t : ℕ) :
    (hh r t - hh r s)^2 ≤ 2 * cc t ^2 + 2 * cc s ^2 + 2 := by
  obtain ⟨a1, a2⟩ := c0_bd hr
  obtain ⟨b1, b2⟩ := h0_bd hr
  have hi : ∀ u : ℕ, 0 ≤ (if u = 0 then h0 r else 0) ∧ (if u = 0 then h0 r else 0) ≤ 1 := by
    intro u; by_cases hu : u = 0 <;> simp [hu, b1, b2]
  obtain ⟨i1, i2⟩ := hi s
  obtain ⟨j1, j2⟩ := hi t
  have hs := cc_nonneg s; have ht := cc_nonneg t
  unfold hh
  generalize (if s = 0 then h0 r else 0) = i at *
  generalize (if t = 0 then h0 r else 0) = j at *
  generalize cc s = x at *
  generalize cc t = y at *
  generalize c0 r = c at *
  have hu : (j - i)^2 ≤ 1 := by nlinarith
  have hz : (c * (y - x))^2 ≤ y^2 + x^2 := by
    have h1 : (c * (y - x))^2 ≤ (y - x)^2 := by
      have : c^2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (y - x)]
    nlinarith [mul_nonneg hs ht]
  nlinarith [sq_nonneg ((j - i) + c * (y - x))]

theorem part4a {r : Rates} (hr : Positive r) (hle : r.lam ≤ r.mu + r.a) (N s : ℕ) :
    expectation r N (fun w => (deletions N s w -
        AntiFlux.deletionFraction r.lam r.mu r.a r.v * removals N s w)^2)
      ≤ 21*N+6*(s:ℝ)^2 := by
  rcases N with _|N
  · simp [count, exp_const hr]
  set N' := N + 1 with hN'
  have hdec := count_decomp (xi1 r) deleted removed 0 (-(ff r)) (hh r)
    (fun s e => by unfold xi1; ring) N' s
  have key : ∀ w : Word N', (deletions N' s w -
        AntiFlux.deletionFraction r.lam r.mu r.a r.v * removals N' s w)^2
      ≤ 3 * (count (xi1 r) N' s w)^2 + 3 * cc (endpoint N' s w)^2 + (3 * cc s ^2 + 3) := by
    intro w
    have h1 := hdec w
    have h2 := hh_diff hr s (endpoint N' s w)
    have e1 : deletions N' s w - AntiFlux.deletionFraction r.lam r.mu r.a r.v * removals N' s w
        = count (xi1 r) N' s w - (hh r (endpoint N' s w) - hh r s) := by
      rw [h1]; show _ - ff r * _ = _; ring
    rw [e1]
    nlinarith [sq_nonneg (2 * count (xi1 r) N' s w + (hh r (endpoint N' s w) - hh r s))]
  refine (exp_mono hr key).trans ?_
  rw [exp_lin hr]
  have m1 := exp_count_sq hr (xi1 r) 4 (xi1_mean hr) (xi1_sq hr) N' s
  have m2 := exp_cc hr hle N' s
  have m3 : cc s ^ 2 ≤ (s:ℝ)^2 := by nlinarith [cc_nonneg s, cc_le s]
  have m4 : (1:ℝ) ≤ (N' : ℝ) := by rw [hN']; push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  nlinarith

def xi2 (r : Rates) (_ : ℕ) (e : Event) : ℝ :=
  (if e = arrival then 1 else 0) - r.lam / scale r.lam r.mu r.a r.v

lemma q_bd {r : Rates} (hr : Positive r) :
    0 ≤ r.lam / scale r.lam r.mu r.a r.v ∧ r.lam / scale r.lam r.mu r.a r.v ≤ 1 := by
  have hS := scale_pos hr
  refine ⟨div_nonneg hr.lam.le hS.le, ?_⟩
  rw [div_le_one hS]; unfold scale; linarith [hr.lam, hr.mu, hr.a, hr.v]

lemma xi2_mean {r : Rates} (hr : Positive r) (s : ℕ) :
    ∑ e, probability r e * xi2 r s e = 0 := by
  have hS := scale_pos hr
  rw [sumP, div_eq_zero_iff]; left
  simp [xi2]
  field_simp
  unfold scale; ring

lemma xi2_sq {r : Rates} (hr : Positive r) (s : ℕ) (e : Event) : xi2 r s e ^ 2 ≤ 1 := by
  obtain ⟨q1, q2⟩ := q_bd hr
  unfold xi2; split_ifs <;> nlinarith

lemma removed_step (r : Rates) (s : ℕ) (e : Event) :
    removed s e = xi2 r s e + r.lam / scale r.lam r.mu r.a r.v + 0 * (0:ℝ)
      + ((fun u => - cc u) (move s e) - (fun u => - cc u) s) := by
  rcases s with _|_|k <;> cases e <;>
    simp [removed, deleted, xi2, move, serviceMove, waitMove, cc]

theorem part4b {r : Rates} (hr : Positive r) (hle : r.lam ≤ r.mu + r.a) (N s : ℕ) :
    expectation r N (fun w => (removals N s w -
        (N:ℝ)*(r.lam/AntiDynamics.scale r.lam r.mu r.a r.v))^2) ≤ 21*N+6*(s:ℝ)^2 := by
  have hdec := count_decomp removed (xi2 r) (fun _ _ => 0) _ 0 (fun u => - cc u)
    (removed_step r) N s
  have key : ∀ w : Word N, (removals N s w -
        (N:ℝ)*(r.lam/AntiDynamics.scale r.lam r.mu r.a r.v))^2
      ≤ 2 * (count (xi2 r) N s w)^2 + 2 * cc (endpoint N s w)^2 + 2 * cc s ^2 := by
    intro w
    have h1 : removals N s w = _ := hdec w
    simp only [zero_mul, add_zero] at h1
    have e1 : removals N s w - (N:ℝ)*(r.lam/AntiDynamics.scale r.lam r.mu r.a r.v)
        = count (xi2 r) N s w - (cc (endpoint N s w) - cc s) := by
      rw [h1]; ring
    rw [e1]
    nlinarith [sq_nonneg (count (xi2 r) N s w + (cc (endpoint N s w) - cc s)),
      mul_nonneg (cc_nonneg s) (cc_nonneg (endpoint N s w))]
  refine (exp_mono hr key).trans ?_
  rw [exp_lin hr]
  have m1 := exp_count_sq hr (xi2 r) 1 (xi2_mean hr) (xi2_sq hr) N s
  have m2 := exp_cc hr hle N s
  have m3 : cc s ^ 2 ≤ (s:ℝ)^2 := by nlinarith [cc_nonneg s, cc_le s]
  have m4 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

section stat
open OMA.S_mo_210007.AntiStationary Filter
open scoped Topology

variable {lam mu a v : ℝ}

lemma stat_forward (hl : 0 < lam) (hm : 0 < mu) (ha : 0 < a) (hv : 0 < v) {p : ℕ → ℝ}
    (h : Stationary lam mu a v p) : lam < mu + a ∧ p = law lam mu a v := by
  obtain ⟨hnn, hmass, hb0, hb1, hbi⟩ := h
  have hma : 0 < mu + a := by linarith
  have hvl : 0 < v + lam := by linarith
  have hρ0 : 0 < rho lam mu a := div_pos hl hma
  have hF : ∀ k, p (k+2) * (mu + a) = p (k+1) * lam := by
    intro k; induction k with
    | zero => linarith
    | succ k ih => have := hbi k; linarith
  have hstep : ∀ k, p (k+2) = rho lam mu a * p (k+1) := by
    intro k; have := hF k; unfold rho; field_simp; linarith
  have hpow : ∀ k, p (k+1) = rho lam mu a ^ k * p 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [hstep k, ih, pow_succ]; ring
  have hp0 : p 0 = theta lam a v * p 1 := by
    unfold theta; field_simp; linarith
  have hsum1 : Summable (fun k => p (k+1)) := (summable_nat_add_iff 1).2 hmass.summable
  have hp1 : 0 < p 1 := by
    rcases (hnn 1).lt_or_eq with h|h
    · exact h
    · exfalso
      have hz : p = fun _ => 0 := by
        funext k; rcases k with _|k
        · rw [hp0, ← h]; ring
        · rw [hpow, ← h]; ring
      rw [hz] at hmass
      exact zero_ne_one (hasSum_zero.unique hmass)
  have hρ1 : rho lam mu a < 1 := by
    by_contra hge
    rw [not_lt] at hge
    have ht := hsum1.tendsto_atTop_zero
    have : p 1 ≤ 0 := ge_of_tendsto' ht (fun k => by
      rw [hpow k]
      exact le_mul_of_one_le_left hp1.le (one_le_pow₀ hge))
    linarith
  have hgs : HasSum (fun k => p (k+1)) ((1 - rho lam mu a)⁻¹ * p 1) := by
    have := (hasSum_geometric_of_lt_one hρ0.le hρ1).mul_right (p 1)
    simpa only [← hpow] using this
  have htot := (hasSum_nat_add_iff 1).1 hgs
  have h1 := htot.unique hmass
  simp only [Finset.sum_range_one] at h1
  have h1ρ : 0 < 1 - rho lam mu a := by linarith
  have hZ : p 1 * Z lam mu a v = 1 := by
    have : p 1 * Z lam mu a v = (1 - rho lam mu a)⁻¹ * p 1 + p 0 := by
      unfold Z; rw [hp0]; ring
    rw [this, h1]
  have hZ0 : Z lam mu a v ≠ 0 := fun h0 => by rw [h0] at hZ; simp at hZ
  have hp1' : p 1 = 1 / Z lam mu a v := by field_simp; linarith
  refine ⟨?_, ?_⟩
  · have := hρ1; unfold rho at this; rwa [div_lt_one hma] at this
  · funext k; rcases k with _|k
    · show p 0 = theta lam a v / Z lam mu a v
      rw [hp0, hp1']; ring
    · show p (k+1) = rho lam mu a ^ k / Z lam mu a v
      rw [hpow, hp1']; ring

lemma Z_eq (hl : 0 < lam) (hm : 0 < mu) (ha : 0 < a) (hv : 0 < v) (hlt : lam < mu + a) :
    Z lam mu a v = ((mu+a)*(v+a)+mu*lam) / ((v+lam)*(mu+a-lam)) := by
  have hma : mu + a ≠ 0 := by linarith
  have hvl : v + lam ≠ 0 := by linarith
  have hd : mu + a - lam ≠ 0 := by linarith
  have : 1 - lam/(mu+a) = (mu+a-lam)/(mu+a) := by field_simp
  unfold Z theta rho; rw [this]; field_simp; ring

lemma Z_pos (hl : 0 < lam) (hm : 0 < mu) (ha : 0 < a) (hv : 0 < v) (hlt : lam < mu + a) :
    0 < Z lam mu a v := by
  rw [Z_eq hl hm ha hv hlt]
  have h1 : 0 < mu + a - lam := by linarith
  have h2 : 0 < v + lam := by linarith
  positivity

lemma stat_backward (hl : 0 < lam) (hm : 0 < mu) (ha : 0 < a) (hv : 0 < v)
    (hlt : lam < mu + a) : Stationary lam mu a v (law lam mu a v) := by
  have hma : 0 < mu + a := by linarith
  have hvl : 0 < v + lam := by linarith
  have hρ0 : 0 < rho lam mu a := div_pos hl hma
  have hρ1 : rho lam mu a < 1 := by unfold rho; rwa [div_lt_one hma]
  have hθ : 0 < theta lam a v := div_pos ha hvl
  have hZ := Z_pos hl hm ha hv hlt
  have hρm : rho lam mu a * (mu + a) = lam := by unfold rho; field_simp
  have hθm : theta lam a v * (v + lam) = a := by unfold theta; field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k; rcases k with _|k
    · exact div_nonneg hθ.le hZ.le
    · exact div_nonneg (pow_nonneg hρ0.le k) hZ.le
  · have hg : HasSum (fun k => law lam mu a v (k+1)) ((1 - rho lam mu a)⁻¹ / Z lam mu a v) :=
      (hasSum_geometric_of_lt_one hρ0.le hρ1).div_const _
    have := (hasSum_nat_add_iff 1).1 hg
    have h2 : (1 - rho lam mu a)⁻¹ / Z lam mu a v + ∑ i ∈ range 1, law lam mu a v i = 1 := by
      rw [Finset.sum_range_one]
      show _ + theta lam a v / Z lam mu a v = 1
      rw [← add_div, div_eq_one_iff_eq hZ.ne']
      unfold Z; ring
    rw [h2] at this
    exact this
  · show theta lam a v / Z lam mu a v * (v + lam) = rho lam mu a ^ 0 / Z lam mu a v * a
    rw [div_mul_eq_mul_div, hθm]; simp; ring
  · show rho lam mu a ^ 0 / Z lam mu a v * (a + lam)
      = theta lam a v / Z lam mu a v * (v + lam) + rho lam mu a ^ 1 / Z lam mu a v * (mu + a)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, hθm, pow_one, hρm]; simp; ring
  · intro k
    show rho lam mu a ^ (k+1) / Z lam mu a v * (mu + a + lam)
      = rho lam mu a ^ k / Z lam mu a v * lam + rho lam mu a ^ (k+2) / Z lam mu a v * (mu + a)
    have : rho lam mu a ^ (k+2) * (mu + a) = rho lam mu a ^ (k+1) * lam := by
      rw [pow_succ, mul_assoc, hρm]
    have h2 : rho lam mu a ^ (k+1) * (mu + a) = rho lam mu a ^ k * lam := by
      rw [pow_succ, mul_assoc, hρm]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, mul_add, h2]

lemma flux_law (hl : 0 < lam) (hm : 0 < mu) (ha : 0 < a) (hv : 0 < v) (hlt : lam < mu + a) :
    AntiFlux.removed lam a (law lam mu a v) + AntiFlux.completed mu (law lam mu a v) = lam ∧
    AntiFlux.removed lam a (law lam mu a v) /
      (AntiFlux.removed lam a (law lam mu a v) + AntiFlux.completed mu (law lam mu a v))
        = AntiFlux.deletionFraction lam mu a v := by
  have hma : 0 < mu + a := by linarith
  have hvl : 0 < v + lam := by linarith
  have hd : 0 < mu + a - lam := by linarith
  have hρ0 : 0 < rho lam mu a := div_pos hl hma
  have hρ1 : rho lam mu a < 1 := by unfold rho; rwa [div_lt_one hma]
  have hZ := Z_pos hl hm ha hv hlt
  have hD : 0 < (mu+a)*(v+a)+mu*lam := by positivity
  have hbusy : AntiFlux.busy (law lam mu a v) = lam / (mu + a - lam) / Z lam mu a v := by
    have hg : HasSum (fun k => law lam mu a v (k+2))
        (rho lam mu a * (1 - rho lam mu a)⁻¹ / Z lam mu a v) := by
      have := ((hasSum_geometric_of_lt_one hρ0.le hρ1).mul_left (rho lam mu a)).div_const
        (Z lam mu a v)
      have h3 : (fun k => law lam mu a v (k+2))
          = fun i => rho lam mu a * rho lam mu a ^ i / Z lam mu a v := by
        funext k
        show rho lam mu a ^ (k+1) / _ = _
        rw [pow_succ']
      rw [h3]; exact this
    unfold AntiFlux.busy
    rw [hg.tsum_eq]
    congr 1
    unfold rho
    have : 1 - lam/(mu+a) = (mu+a-lam)/(mu+a) := by field_simp
    rw [this]; field_simp
  have hp0 : law lam mu a v 0 = a / (v + lam) / Z lam mu a v := rfl
  have hsum : AntiFlux.removed lam a (law lam mu a v) + AntiFlux.completed mu (law lam mu a v)
      = lam := by
    unfold AntiFlux.removed AntiFlux.completed
    rw [hbusy, hp0, Z_eq hl hm ha hv hlt]
    field_simp; ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  unfold AntiFlux.removed AntiFlux.deletionFraction
  rw [hbusy, hp0, Z_eq hl hm ha hv hlt]
  field_simp; ring

end stat


/-! ### Streams -/

section streams
open MeasureTheory Filter
open scoped Topology ENNReal

lemma count_snoc (c : ℕ → Event → ℝ) : ∀ n s (ω : ℕ → Event),
    count c (n+1) s (firstEvents (n+1) ω)
      = count c n s (firstEvents n ω) + c (endpoint n s (firstEvents n ω)) (ω n) := by
  intro n; induction n with
  | zero => intro s ω; simp [count, endpoint, firstEvents]
  | succ n ih =>
    intro s ω
    have e1 : count c (n+2) s (firstEvents (n+2) ω) = c s (ω 0)
        + count c (n+1) (move s (ω 0)) (firstEvents (n+1) (fun i => ω (i+1))) := rfl
    have e2 : count c (n+1) s (firstEvents (n+1) ω) = c s (ω 0)
        + count c n (move s (ω 0)) (firstEvents n (fun i => ω (i+1))) := rfl
    have e3 : endpoint (n+1) s (firstEvents (n+1) ω)
        = endpoint n (move s (ω 0)) (firstEvents n (fun i => ω (i+1))) := rfl
    rw [e1, e2, e3, ih]; ring

lemma atom_singleton (r : Rates) (e : Event) :
    atomMeasure r {e} = ENNReal.ofReal (probability r e) := by
  unfold atomMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma atom_prob {r : Rates} (hr : Positive r) : IsProbabilityMeasure (atomMeasure r) := by
  constructor
  unfold atomMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => prob_nonneg hr e), sumP1 hr, ENNReal.ofReal_one]

lemma stream_cyl {r : Rates} (hr : Positive r) (n : ℕ) (w : Word n) :
    streamLaw r {ω | firstEvents n ω = w} = ENNReal.ofReal (weight r w) := by
  have : IsProbabilityMeasure (atomMeasure r) := atom_prob hr
  have hset : {ω : ℕ → Event | firstEvents n ω = w}
      = Set.pi (Finset.range n : Set ℕ) (fun i => {e | ∀ h : i < n, e = w ⟨i, h⟩}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro rfl i hi h; rfl
    · intro H; funext i; exact H i i.2 i.2
  unfold streamLaw
  rw [hset, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_range (fun i => atomMeasure r {e | ∀ h : i < n, e = w ⟨i, h⟩})]
  unfold weight
  rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => prob_nonneg hr _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← atom_singleton]
  congr 1
  ext e
  simp [i.2]

lemma meas_first (n : ℕ) : Measurable (firstEvents n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply _)

lemma lint_word {r : Rates} (hr : Positive r) (n : ℕ) (g : Word n → ℝ) (hg : ∀ w, 0 ≤ g w) :
    ∫⁻ ω, ENNReal.ofReal (g (firstEvents n ω)) ∂(streamLaw r)
      = ENNReal.ofReal (expectation r n g) := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (g (firstEvents n ω)) ∂(streamLaw r)
      = ∫⁻ w, ENNReal.ofReal (g w) ∂((streamLaw r).map (firstEvents n)) :=
    (lintegral_map (μ := streamLaw r) (f := fun w : Word n => ENNReal.ofReal (g w))
      (g := firstEvents n) Measurable.of_discrete (meas_first n)).symm
  rw [h1, lintegral_fintype]
  unfold expectation
  rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (weight_nonneg hr w) (hg w))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Measure.map_apply (meas_first n) (measurableSet_singleton w)]
  have : (firstEvents n) ⁻¹' {w} = {ω | firstEvents n ω = w} := rfl
  rw [this, stream_cyl hr, ENNReal.ofReal_mul (weight_nonneg hr w), mul_comm]

lemma bound_aux (x : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hd : ∀ m d : ℕ, |x (m+d) - x m| ≤ B * d)
    (n : ℕ) (hn : 1 ≤ n) :
    |x n / n| ≤ |x ((Nat.sqrt n - 1 + 1)^2)| / (((Nat.sqrt n - 1 : ℕ):ℝ)+1)^2
      + 2*B/(((Nat.sqrt n - 1 : ℕ):ℝ)+1) := by
  have hk1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
  obtain ⟨j, hj⟩ : ∃ j, Nat.sqrt n = j + 1 := ⟨Nat.sqrt n - 1, by omega⟩
  have hk2 : (j+1) * (j+1) ≤ n := by have := Nat.sqrt_le n; rwa [hj] at this
  have hk3 : n < (j+1+1) * (j+1+1) := by have := Nat.lt_succ_sqrt n; rwa [hj] at this
  rw [hj]
  simp only [Nat.add_sub_cancel]
  obtain ⟨d, hd'⟩ : ∃ d, n = (j+1)^2 + d := ⟨n - (j+1)^2, by
    have : (j+1)^2 ≤ n := by nlinarith
    omega⟩
  have hdk : d ≤ 2 * (j+1) := by nlinarith
  have hx := hd ((j+1)^2) d
  have hK : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have hdR : (d:ℝ) ≤ 2 * ((j:ℝ)+1) := by exact_mod_cast hdk
  have hnR : (n:ℝ) = ((j:ℝ)+1)^2 + d := by rw [hd']; push_cast; ring
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have habs : |x n| ≤ |x ((j+1)^2)| + 2 * B * ((j:ℝ)+1) := by
    rw [hd']
    have := abs_sub_abs_le_abs_sub (x ((j+1)^2+d)) (x ((j+1)^2))
    nlinarith [mul_le_mul_of_nonneg_left hdR hB]
  have hnpos : (0:ℝ) < n := by rw [hnR]; positivity
  rw [abs_div, abs_of_pos hnpos]
  calc |x n| / (n:ℝ) ≤ (|x ((j+1)^2)| + 2 * B * ((j:ℝ)+1)) / (((j:ℝ)+1)^2) := by
        apply div_le_div₀ (by positivity) habs (by positivity)
        rw [hnR]; linarith
    _ = _ := by field_simp

lemma slln {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (C B : ℝ)
    (hC : 0 ≤ C) (hmeas : ∀ n, Measurable (X n))
    (hint : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal ((X n ω)^2) ∂μ ≤ ENNReal.ofReal (C * ((n:ℝ)+1)))
    (hinc : ∀ n ω, |X (n+1) ω - X n ω| ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => X n ω / n) atTop (𝓝 0) := by
  set f : ℕ → Ω → ENNReal :=
    fun k ω => ENNReal.ofReal ((X ((k+1)^2) ω / ((k:ℝ)+1)^2)^2) with hf
  have hfm : ∀ k, Measurable (f k) := fun k =>
    ENNReal.measurable_ofReal.comp (((hmeas _).div_const _).pow_const 2)
  have hfi : ∀ k, ∫⁻ ω, f k ω ∂μ ≤ ENNReal.ofReal (2 * C / ((k:ℝ)+1)^2) := by
    intro k
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    have e : ∀ ω, f k ω
        = ENNReal.ofReal ((X ((k+1)^2) ω)^2) * ENNReal.ofReal (1 / ((k:ℝ)+1)^4) := by
      intro ω
      show ENNReal.ofReal ((X ((k+1)^2) ω / ((k:ℝ)+1)^2)^2) = _
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; rw [div_pow]; ring
    simp_rw [e]
    have hm2 : Measurable (fun ω => ENNReal.ofReal ((X ((k+1)^2) ω)^2)) :=
      ENNReal.measurable_ofReal.comp ((hmeas _).pow_const 2)
    rw [lintegral_mul_const _ hm2]
    have ht : 1 ≤ ((k:ℝ)+1)^2 := by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    calc _ ≤ ENNReal.ofReal (C * ((((k+1)^2 : ℕ):ℝ) + 1)) * ENNReal.ofReal (1 / ((k:ℝ)+1)^4) := by
          gcongr; exact hint _
      _ = ENNReal.ofReal (C * ((((k+1)^2 : ℕ):ℝ) + 1) * (1 / ((k:ℝ)+1)^4)) :=
          (ENNReal.ofReal_mul (mul_nonneg hC (by positivity))).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          rw [show ((k:ℝ)+1)^4 = (((k:ℝ)+1)^2)^2 by ring]
          generalize ((k:ℝ)+1)^2 = t at *
          have ht0 : 0 < t := by linarith
          rw [mul_one_div, div_le_div_iff₀ (by positivity) ht0]
          nlinarith [mul_nonneg (mul_nonneg hC ht0.le) (by linarith : (0:ℝ) ≤ t - 1)]
  have hs : Summable (fun k : ℕ => 2 * C / ((k:ℝ)+1)^2) := by
    have h0 : Summable (fun k : ℕ => 1 / ((k:ℝ))^2) := Real.summable_one_div_nat_pow.2 one_lt_two
    have := ((summable_nat_add_iff 1).2 h0).mul_left (2*C)
    refine this.congr (fun k => ?_)
    push_cast; ring
  have hsum : ∑' k, ∫⁻ ω, f k ω ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hfi)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (by linarith) (by positivity)) hs]
    exact ENNReal.ofReal_ne_top
  have hae : ∀ᵐ ω ∂μ, ∑' k, f k ω < ⊤ := by
    apply ae_lt_top (Measurable.ennreal_tsum hfm)
    rw [lintegral_tsum (fun k => (hfm k).aemeasurable)]; exact hsum
  filter_upwards [hae] with ω hω
  have ht : Tendsto (fun k => f k ω) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun k : ℕ => (X ((k+1)^2) ω / ((k:ℝ)+1)^2)^2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simp only [ENNReal.toReal_zero] at this
    exact this.congr (fun k => ENNReal.toReal_ofReal (sq_nonneg _))
  have ht2 : Tendsto (fun k : ℕ => |X ((k+1)^2) ω| / ((k:ℝ)+1)^2) atTop (𝓝 0) := by
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    refine h2.congr (fun k => ?_)
    show Real.sqrt _ = _
    rw [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < ((k:ℝ)+1)^2)]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hinc 0 ω)
  have hd : ∀ m d : ℕ, |X (m+d) ω - X m ω| ≤ B * d := by
    intro m d; induction d with
    | zero => simp
    | succ d ih =>
      have := hinc (m+d) ω
      calc |X (m+(d+1)) ω - X m ω|
          = |(X (m+d+1) ω - X (m+d) ω) + (X (m+d) ω - X m ω)| := by
            congr 1; rw [← add_assoc]; ring
        _ ≤ B + B*d := (abs_add_le _ _).trans (add_le_add this ih)
        _ = _ := by push_cast; ring
  have h3 : Tendsto (fun j : ℕ => 2 * B / ((j:ℝ)+1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*B)
    rw [mul_zero] at this
    exact this.congr (fun j => by ring)
  have hφ0 := ht2.add h3
  rw [add_zero] at hφ0
  have hj : Tendsto (fun n : ℕ => Nat.sqrt n - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b+1)*(b+1), fun n hn => ?_⟩
    have : b + 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
    omega
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ (hφ0.comp hj)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact bound_aux (fun n => X n ω) B hB hd n hn

lemma slln_words {r : Rates} (hr : Positive r) (G : (n : ℕ) → Word n → ℝ) (C B : ℝ)
    (hC : 0 ≤ C) (hE : ∀ n : ℕ, expectation r n (fun w => (G n w)^2) ≤ C * ((n:ℝ)+1))
    (hinc : ∀ n ω, |G (n+1) (firstEvents (n+1) ω) - G n (firstEvents n ω)| ≤ B) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ => G n (firstEvents n ω) / n) atTop (𝓝 0) :=
  slln (streamLaw r) (fun n ω => G n (firstEvents n ω)) C B hC
    (fun n => (Measurable.of_discrete).comp (meas_first n))
    (fun n => by
      rw [lint_word hr n _ (fun w => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hE n)) hinc

lemma ratio_lim (D R : ℕ → ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (hD : Tendsto (fun n : ℕ => D n / n) atTop (𝓝 α))
    (hR : Tendsto (fun n : ℕ => R n / n) atTop (𝓝 β)) :
    Tendsto (fun n => D n / R n) atTop (𝓝 (α/β)) := by
  refine (hD.div hR hβ).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  show D n / n / (R n / n) = D n / R n
  field_simp

lemma lim_shift (X Y : ℕ → ℝ) (c : ℝ) (h : Tendsto (fun n : ℕ => X n / n) atTop (𝓝 0))
    (e : ∀ n : ℕ, Y n = X n + n * c) : Tendsto (fun n : ℕ => Y n / n) atTop (𝓝 c) := by
  have h2 := h.add_const c
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [e]; field_simp

lemma lim_dom (E V : ℕ → ℝ) (h : Tendsto (fun n : ℕ => V n / n) atTop (𝓝 0))
    (e : ∀ n, |E n| ≤ V n) : Tendsto (fun n : ℕ => E n / n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) h
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (e n) (Nat.cast_nonneg n)

lemma del_rem_abs {r : Rates} (hr : Positive r) (s : ℕ) (e : Event) :
    |deleted s e - ff r * removed s e| ≤ 1 := by
  obtain ⟨f1, f2⟩ := ff_bd hr
  rw [abs_le]
  rcases del_rem_cases s e with ⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩ <;> rw [h1, h2] <;>
    constructor <;> linarith

/-- recurrent case -/
theorem part3a {r : Rates} (hr : Positive r) (hle : r.lam ≤ r.mu + r.a) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (AntiFlux.deletionFraction r.lam r.mu r.a r.v)) := by
  obtain ⟨q1, q2⟩ := q_bd hr
  have hq : 0 < r.lam / scale r.lam r.mu r.a r.v := div_pos hr.lam (scale_pos hr)
  have hC : (0:ℝ) ≤ 21 + 6 * (s:ℝ)^2 := by positivity
  have A1 := slln_words hr (fun n w => deletions n s w - ff r * removals n s w)
    (21 + 6 * (s:ℝ)^2) 1 hC
    (fun n => (part4a hr hle n s).trans (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), sq_nonneg (s:ℝ)]))
    (fun n ω => by
      show |count deleted (n+1) s _ - ff r * count removed (n+1) s _
        - (count deleted n s _ - ff r * count removed n s _)| ≤ 1
      rw [count_snoc, count_snoc]
      have := del_rem_abs hr (endpoint n s (firstEvents n ω)) (ω n)
      convert this using 1; congr 1; ring)
  have A2 := slln_words hr
    (fun n w => removals n s w - (n:ℝ) * (r.lam / scale r.lam r.mu r.a r.v))
    (21 + 6 * (s:ℝ)^2) 1 hC
    (fun n => (part4b hr hle n s).trans (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n), sq_nonneg (s:ℝ)]))
    (fun n ω => by
      show |count removed (n+1) s _ - ((n+1 : ℕ):ℝ) * _
        - (count removed n s _ - (n:ℝ) * _)| ≤ 1
      rw [count_snoc]
      have h := del_rem_cases (endpoint n s (firstEvents n ω)) (ω n)
      rw [abs_le]; push_cast
      rcases h with ⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩ <;> rw [h2] <;> constructor <;> linarith)
  filter_upwards [A1, A2] with ω h1 h2
  have hR := lim_shift
    (fun n : ℕ => removals n s (firstEvents n ω) - (n:ℝ) * (r.lam / scale r.lam r.mu r.a r.v))
    (fun n : ℕ => removals n s (firstEvents n ω)) (r.lam / scale r.lam r.mu r.a r.v) h2
    (fun n => by ring)
  have hD : Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / n) atTop
      (𝓝 (ff r * (r.lam / scale r.lam r.mu r.a r.v))) := by
    have := h1.add (hR.const_mul (ff r))
    rw [zero_add] at this
    exact this.congr (fun n => by ring)
  have := ratio_lim _ _ _ _ hq.ne' hD hR
  rwa [mul_div_cancel_right₀ _ hq.ne'] at this

/-! transient case -/

def low (s : ℕ) (_ : Event) : ℝ := if s ≤ 1 then 1 else 0
def bet (r : Rates) : ℝ := (r.mu + r.a) / r.lam
def eps (r : Rates) : ℝ := (r.lam - r.mu - r.a) / (2 * r.a)
def dlt (r : Rates) : ℝ := (r.lam - r.mu - r.a) * r.lam / (2 * (r.lam + r.mu + r.a + r.v) * (r.a + r.lam))
def hly (r : Rates) (s : ℕ) : ℝ := if s = 0 then 1 + eps r else bet r ^ (s - 1)
def xiV (r : Rates) (s : ℕ) (e : Event) : ℝ := dlt r * low s e + (hly r (move s e) - hly r s)

lemma xiV_drift {r : Rates} (hr : Positive r) (hgt : r.mu + r.a < r.lam) (s : ℕ) :
    ∑ e, probability r e * xiV r s e ≤ 0 := by
  have hS := scale_pos hr
  have hl := hr.lam; have hm := hr.mu; have ha := hr.a; have hv := hr.v
  have hlb : r.lam * bet r = r.mu + r.a := by unfold bet; field_simp
  have hae : r.a * eps r = (r.lam - r.mu - r.a) / 2 := by unfold eps; field_simp
  have he : 0 < eps r := div_pos (by linarith) (by linarith)
  have hd2 : dlt r * (r.lam + r.mu + r.a + r.v) ≤ (r.lam - r.mu - r.a) / 2 := by
    unfold dlt
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos (sub_pos.2 hgt) ha) (add_pos (add_pos (add_pos hl hm) ha) hv),
      mul_pos (sub_pos.2 hgt) hl]
  have hd1 : dlt r * (r.lam + r.mu + r.a + r.v) ≤ (r.lam + r.v) * eps r := by
    unfold dlt eps
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hg : 0 < r.lam - (r.mu + r.a) := sub_pos.2 hgt
    have hΛ : 0 < r.lam + r.mu + r.a + r.v := by linarith
    have key : r.lam * r.a ≤ (r.lam + r.v) * (r.a + r.lam) := by nlinarith [mul_pos hl hl, mul_pos hv ha, mul_pos hv hl]
    have := mul_le_mul_of_nonneg_left key (mul_pos (mul_pos hg hΛ) (by norm_num : (0:ℝ) < 4)).le
    nlinarith
  rw [sumP]
  apply div_nonpos_of_nonpos_of_nonneg _ hS.le
  rcases s with _|_|k
  · have v0 : hly r 0 = 1 + eps r := by simp [hly]
    have v1 : hly r 1 = 1 := by simp [hly]
    simp only [xiV, low, move, serviceMove, waitMove, v0, v1]
    norm_num
    nlinarith
  · have v0 : hly r 0 = 1 + eps r := by simp [hly]
    have v1 : hly r 1 = 1 := by simp [hly]
    have v2 : hly r 2 = bet r := by simp [hly]
    simp only [xiV, low, move, serviceMove, waitMove, v0, v1, v2]
    norm_num
    nlinarith
  · have v1 : hly r (k+1) = bet r ^ k := by simp [hly]
    have v2 : hly r (k+2) = bet r ^ (k+1) := by simp [hly]
    have v3 : hly r (k+2+1) = bet r ^ (k+2) := by simp [hly]
    have m1 : k + 2 - 1 = k + 1 := by omega
    have l0 : ¬ (k + 2 ≤ 1) := by omega
    simp only [xiV, low, move, serviceMove, waitMove, m1, v1, v2, v3, l0, if_false]
    have e1 : r.lam * bet r ^ (k+2) = (r.mu + r.a) * bet r ^ (k+1) := by
      linear_combination (bet r ^ (k+1)) * hlb
    have e2 : r.lam * bet r ^ (k+1) = (r.mu + r.a) * bet r ^ k := by
      linear_combination (bet r ^ k) * hlb
    nlinarith

lemma hly_nonneg {r : Rates} (hr : Positive r) (hgt : r.mu + r.a < r.lam) (s : ℕ) :
    0 ≤ hly r s := by
  have hl := hr.lam; have hm := hr.mu; have ha := hr.a
  have he : 0 < eps r := div_pos (by linarith) (by linarith)
  have hb : 0 < bet r := div_pos (by linarith) hl
  unfold hly; split_ifs
  · linarith
  · positivity

lemma dlt_pos {r : Rates} (hr : Positive r) (hgt : r.mu + r.a < r.lam) : 0 < dlt r := by
  have hl := hr.lam; have hm := hr.mu; have ha := hr.a; have hv := hr.v
  have hg : 0 < r.lam - r.mu - r.a := by linarith
  unfold dlt; positivity

lemma count_const (k : ℝ) : ∀ N s (w : Word N), count (fun _ _ => k) N s w = N * k := by
  intro N; induction N with
  | zero => intro s w; simp [count]
  | succ N ih => intro s w; simp only [count]; rw [ih]; push_cast; ring

lemma low_bd (s : ℕ) (e : Event) : 0 ≤ low s e ∧ low s e ≤ 1 := by
  unfold low; split_ifs <;> constructor <;> norm_num

lemma V_bd (N s : ℕ) (w : Word N) : 0 ≤ count low N s w ∧ count low N s w ≤ N := by
  have h1 := count_abs_le low low (fun s e => by rw [abs_of_nonneg (low_bd s e).1]) N s w
  have h2 := count_abs_le low (fun _ _ => 1)
    (fun s e => by rw [abs_of_nonneg (low_bd s e).1]; exact (low_bd s e).2) N s w
  rw [count_const, mul_one] at h2
  exact ⟨(abs_nonneg _).trans h1, (le_abs_self _).trans h2⟩

lemma exp_V_sq {r : Rates} (hr : Positive r) (hgt : r.mu + r.a < r.lam) (N s : ℕ) :
    expectation r N (fun w => (count low N s w)^2) ≤ hly r s / dlt r * ((N:ℝ)+1) := by
  have hδ := dlt_pos hr hgt
  have h1 := exp_count_le hr (xiV r) 0 (xiV_drift hr hgt) N s
  rw [zero_mul] at h1
  have hdec := count_decomp (xiV r) (fun _ _ => 0) low 0 (dlt r) (hly r)
    (fun s e => by unfold xiV; ring) N s
  have key : ∀ w : Word N, (count low N s w)^2
      ≤ (N / dlt r) * count (xiV r) N s w + 0 * count (xiV r) N s w + (N / dlt r) * hly r s := by
    intro w
    have h2 := hdec w
    rw [count_zero] at h2
    obtain ⟨b1, b2⟩ := V_bd N s w
    have h3 := hly_nonneg hr hgt (endpoint N s w)
    have h4 : dlt r * count low N s w ≤ count (xiV r) N s w + hly r s := by linarith
    have h5 : (count low N s w)^2 ≤ N * count low N s w := by nlinarith
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have h6 : (N:ℝ) * count low N s w ≤ (N / dlt r) * (count (xiV r) N s w + hly r s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith [mul_le_mul_of_nonneg_left h4 hN]
    linarith
  refine (exp_mono hr key).trans ?_
  rw [exp_lin hr]
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h7 : (N / dlt r) * expectation r N (fun w => count (xiV r) N s w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg hN hδ.le) h1
  have h8 : (N / dlt r) * hly r s ≤ hly r s / dlt r * ((N:ℝ)+1) := by
    have := div_nonneg (hly_nonneg hr hgt s) hδ.le
    have e : (N / dlt r) * hly r s = hly r s / dlt r * N := by ring
    rw [e]; nlinarith
  linarith

/-- strong law for an event indicator with values in [0,1] -/
lemma slln_iid {r : Rates} (hr : Positive r) (ι : Event → ℝ)
    (h01 : ∀ e, 0 ≤ ι e ∧ ι e ≤ 1) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r, Tendsto (fun n : ℕ =>
      count (fun _ e => ι e - ∑ e', probability r e' * ι e') n s (firstEvents n ω) / n)
      atTop (𝓝 0) := by
  set p := ∑ e', probability r e' * ι e' with hp
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun e _ => mul_nonneg (prob_nonneg hr e) (h01 e).1
  have hp1 : p ≤ 1 := by
    rw [← sumP1 hr]
    exact Finset.sum_le_sum fun e _ => by
      have := mul_le_mul_of_nonneg_left (h01 e).2 (prob_nonneg hr e); linarith
  have hmean : ∀ s : ℕ, ∑ e, probability r e * ((fun (_ : ℕ) e => ι e - p) s e) = 0 := by
    intro s
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sumP1 hr, one_mul]
    rw [← hp]; ring
  have hsq : ∀ (s : ℕ) e, ((fun (_ : ℕ) e => ι e - p) s e)^2 ≤ 1 := by
    intro s e
    have := h01 e
    show (ι e - p)^2 ≤ 1
    nlinarith
  refine slln_words hr (fun n w => count (fun _ e => ι e - p) n s w) 1 1 zero_le_one
    (fun n => (exp_count_sq hr _ 1 hmean hsq n s).trans (by linarith)) (fun n ω => ?_)
  show |count (fun _ e => ι e - p) (n+1) s _ - count (fun _ e => ι e - p) n s _| ≤ 1
  rw [count_snoc, add_sub_cancel_left, abs_le]
  have := h01 (ω n)
  constructor <;> linarith

def anti1 (e : Event) : ℝ := if e = anti then 1 else 0
def as1 (e : Event) : ℝ := if e = anti ∨ e = service then 1 else 0

lemma del_low (s : ℕ) (e : Event) : |deleted s e - anti1 e| ≤ low s e := by
  rcases s with _|_|k <;> cases e <;> simp [deleted, anti1, low]

lemma rem_low (s : ℕ) (e : Event) : |removed s e - as1 e| ≤ low s e := by
  rcases s with _|_|k <;> cases e <;> simp [removed, deleted, as1, low]

lemma lim_count {r : Rates} (c : ℕ → Event → ℝ) (ι : Event → ℝ) (p : ℝ) (s : ℕ)
    (ω : ℕ → Event) (hc : ∀ s e, |c s e - ι e| ≤ low s e)
    (h1 : Tendsto (fun n : ℕ => count (fun _ e => ι e - p) n s (firstEvents n ω) / n)
      atTop (𝓝 0))
    (hV : Tendsto (fun n : ℕ => count low n s (firstEvents n ω) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => count c n s (firstEvents n ω) / n) atTop (𝓝 p) := by
  have hdec := fun n => count_decomp c (fun _ e => ι e - p) (fun s e => c s e - ι e) p 1
    (fun _ => 0) (fun s e => by ring) n s (firstEvents n ω)
  have hE := lim_dom (fun n => count (fun s e => c s e - ι e) n s (firstEvents n ω)) _ hV
    (fun n => count_abs_le _ low hc n s _)
  have h2 := h1.add hE
  rw [add_zero] at h2
  have h2' : Tendsto (fun n : ℕ => (count (fun _ e => ι e - p) n s (firstEvents n ω)
      + count (fun s e => c s e - ι e) n s (firstEvents n ω)) / n) atTop (𝓝 0) :=
    h2.congr (fun n => by ring)
  exact lim_shift (fun n : ℕ => count (fun _ e => ι e - p) n s (firstEvents n ω)
      + count (fun s e => c s e - ι e) n s (firstEvents n ω))
    (fun n : ℕ => count c n s (firstEvents n ω)) p h2' (fun n => by rw [hdec n]; ring)

theorem part3b {r : Rates} (hr : Positive r) (hgt : r.mu + r.a < r.lam) (s : ℕ) :
    ∀ᵐ ω ∂streamLaw r,
      Tendsto (fun n : ℕ => deletions n s (firstEvents n ω) / removals n s (firstEvents n ω))
        atTop (𝓝 (r.a / (r.mu + r.a))) := by
  have hS := scale_pos hr
  have hl := hr.lam; have hm := hr.mu; have ha := hr.a; have hv := hr.v
  have B1 := slln_iid hr anti1 (fun e => by unfold anti1; split_ifs <;> constructor <;> norm_num) s
  have B2 := slln_iid hr as1 (fun e => by unfold as1; split_ifs <;> constructor <;> norm_num) s
  have B3 := slln_words hr (fun n w => count low n s w) (hly r s / dlt r) 1
    (div_nonneg (hly_nonneg hr hgt s) (dlt_pos hr hgt).le)
    (fun n => exp_V_sq hr hgt n s)
    (fun n ω => by
      show |count low (n+1) s _ - count low n s _| ≤ 1
      rw [count_snoc, add_sub_cancel_left, abs_le]
      have := low_bd (endpoint n s (firstEvents n ω)) (ω n)
      constructor <;> linarith)
  have p3 : ∑ e', probability r e' * anti1 e' = r.a / scale r.lam r.mu r.a r.v := by
    rw [sumP]; simp [anti1]
  have p4 : ∑ e', probability r e' * as1 e' = (r.mu + r.a) / scale r.lam r.mu r.a r.v := by
    rw [sumP]; simp [as1]
  filter_upwards [B1, B2, B3] with ω h1 h2 h3
  have hD := lim_count (r := r) deleted anti1 _ s ω del_low h1 h3
  have hR := lim_count (r := r) removed as1 _ s ω rem_low h2 h3
  rw [p3] at hD
  rw [p4] at hR
  have hne : (r.mu + r.a) / scale r.lam r.mu r.a r.v ≠ 0 := (div_pos (by linarith) hS).ne'
  have := ratio_lim _ _ _ _ hne hD hR
  have e : r.a / scale r.lam r.mu r.a r.v / ((r.mu + r.a) / scale r.lam r.mu r.a r.v)
      = r.a / (r.mu + r.a) := by
    have : r.mu + r.a ≠ 0 := by linarith
    field_simp
  rwa [e] at this

end streams

end
end Mo210007

theorem OMA.solution : type_of% @OMA.S_mo_210007.main := by
  intro r hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p; constructor
    · exact Mo210007.stat_forward hr.lam hr.mu hr.a hr.v
    · rintro ⟨h1, rfl⟩; exact Mo210007.stat_backward hr.lam hr.mu hr.a hr.v h1
  · intro p hp
    obtain ⟨h1, rfl⟩ := Mo210007.stat_forward hr.lam hr.mu hr.a hr.v hp
    exact Mo210007.flux_law hr.lam hr.mu hr.a hr.v h1
  · intro s
    by_cases h : r.mu + r.a < r.lam
    · simp only [if_pos h]; exact Mo210007.part3b hr h s
    · simp only [if_neg h]; exact Mo210007.part3a hr (not_lt.1 h) s
  · intro hle N s; exact ⟨Mo210007.part4a hr hle N s, Mo210007.part4b hr hle N s⟩
