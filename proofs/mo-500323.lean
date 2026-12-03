import OMAStatements.S_mo_500323

-- Problem: Tangent space on polyhedral spaces
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_500323.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo500323

open OMA.S_mo_500323

theorem pt_congr {X : Type} {x y : X} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hxy : x = y) (hrs : r = s) : ConePt.pt x r hr = ConePt.pt y s hs := by
  subst hxy; subst hrs; rfl

theorem mid_congr {X : Type} {x y : X} {a b : ℝ} (ha : 0 < a ∧ a < Real.pi)
    (hb : 0 < b ∧ b < Real.pi) (hxy : x = y) (hab : a = b) :
    SuspPt.mid x a ha = SuspPt.mid y b hb := by
  subst hxy; subst hab; rfl

theorem coneDist_nonneg {X : Type} (d : X → X → ℝ) (p q : ConePt X) : 0 ≤ coneDist d p q := by
  rcases p with _ | ⟨x, r, hr⟩ <;> rcases q with _ | ⟨y, s, hs⟩ <;> simp only [coneDist]
  · exact le_rfl
  · exact hs.le
  · exact hr.le
  · exact Real.sqrt_nonneg _

theorem cone_sq {X : Type} (d : X → X → ℝ) (x y : X) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    coneDist d (ConePt.pt x r hr) (ConePt.pt y s hs) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (min (d x y) Real.pi) := by
  simp only [coneDist]
  apply Real.sq_sqrt
  nlinarith [sq_nonneg (r - s),
    mul_nonneg (mul_pos hr hs).le (sub_nonneg.2 (Real.cos_le_one (min (d x y) Real.pi)))]

theorem bd {a b : ℝ} (ha : 0 < a ∧ a < Real.pi) (hb : 0 < b ∧ b < Real.pi) (m : ℝ) :
    -1 ≤ Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos m ∧
      Real.cos a * Real.cos b + Real.sin a * Real.sin b * Real.cos m ≤ 1 := by
  have hp : 0 < Real.sin a * Real.sin b :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  have h1 := Real.cos_le_one (a - b)
  rw [Real.cos_sub] at h1
  have h2 := Real.neg_one_le_cos (a + b)
  rw [Real.cos_add] at h2
  have h3 : Real.sin a * Real.sin b * Real.cos m ≤ Real.sin a * Real.sin b * 1 :=
    mul_le_mul_of_nonneg_left (Real.cos_le_one m) hp.le
  have h4 : Real.sin a * Real.sin b * (-1) ≤ Real.sin a * Real.sin b * Real.cos m :=
    mul_le_mul_of_nonneg_left (Real.neg_one_le_cos m) hp.le
  constructor <;> linarith

noncomputable def fwd {X : Type} : ConePt (SuspPt X) → ℝ × ConePt X
  | .apex => (0, .apex)
  | .pt .north r _ => (r, .apex)
  | .pt .south r _ => (-r, .apex)
  | .pt (.mid x θ hθ) r hr =>
      (r * Real.cos θ,
        .pt x (r * Real.sin θ) (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)))

theorem rad_pos (t : ℝ) {s : ℝ} (hs : 0 < s) : 0 < Real.sqrt (t ^ 2 + s ^ 2) :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hs 2))

theorem abs_lt_rad (t : ℝ) {s : ℝ} (hs : 0 < s) : |t| < Real.sqrt (t ^ 2 + s ^ 2) := by
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  have := pow_pos hs 2
  linarith

theorem arccos_mem (t : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < Real.arccos (t / Real.sqrt (t ^ 2 + s ^ 2)) ∧
      Real.arccos (t / Real.sqrt (t ^ 2 + s ^ 2)) < Real.pi := by
  have hr := rad_pos t hs
  have hlt := abs_lt_rad t hs
  have h := abs_lt.1 hlt
  constructor
  · rw [Real.arccos_pos, div_lt_one hr]
    exact h.2
  · rw [Real.arccos_lt_pi, lt_div_iff₀ hr]
    linarith [h.1]

noncomputable def bwd {X : Type} : ℝ × ConePt X → ConePt (SuspPt X)
  | (t, .apex) =>
      if h : 0 < t then .pt .north t h
      else if h' : t < 0 then .pt .south (-t) (neg_pos.2 h') else .apex
  | (t, .pt x s hs) =>
      .pt (.mid x (Real.arccos (t / Real.sqrt (t ^ 2 + s ^ 2))) (arccos_mem t hs))
        (Real.sqrt (t ^ 2 + s ^ 2)) (rad_pos t hs)

theorem bwd_fwd {X : Type} (p : ConePt (SuspPt X)) : bwd (fwd p) = p := by
  rcases p with _ | ⟨a, r, hr⟩
  · simp [fwd, bwd]
  · rcases a with _ | _ | ⟨x, θ, hθ⟩
    · simp [fwd, bwd, hr]
    · have h1 : ¬ (0 < -r) := by linarith
      simp [fwd, bwd, hr, hr.le]
    · simp only [fwd, bwd]
      have hR : Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
      apply pt_congr _ _ _ hR
      apply mid_congr _ _ rfl
      rw [hR, mul_div_cancel_left₀ _ hr.ne', Real.arccos_cos hθ.1.le hθ.2.le]

theorem fwd_bwd {X : Type} (p : ℝ × ConePt X) : fwd (bwd p) = p := by
  rcases p with ⟨t, _ | ⟨x, s, hs⟩⟩
  · by_cases h : 0 < t
    · simp [fwd, bwd, h]
    · by_cases h' : t < 0
      · simp [fwd, bwd, h, h']
      · have : t = 0 := le_antisymm (not_lt.1 h) (not_lt.1 h')
        simp [fwd, bwd, this]
  · simp only [fwd, bwd]
    have hr := rad_pos t hs
    have h := abs_lt.1 (abs_lt_rad t hs)
    have hsq : Real.sqrt (t ^ 2 + s ^ 2) ^ 2 = t ^ 2 + s ^ 2 :=
      Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hs 2)).le
    have hc1 : -1 ≤ t / Real.sqrt (t ^ 2 + s ^ 2) := by
      rw [le_div_iff₀ hr]; linarith [h.1]
    have hc2 : t / Real.sqrt (t ^ 2 + s ^ 2) ≤ 1 := by
      rw [div_le_one hr]; exact h.2.le
    have e1 : Real.sqrt (t ^ 2 + s ^ 2) * Real.cos (Real.arccos (t / Real.sqrt (t ^ 2 + s ^ 2)))
        = t := by
      rw [Real.cos_arccos hc1 hc2, mul_div_cancel₀ _ hr.ne']
    have e2 : Real.sqrt (t ^ 2 + s ^ 2) * Real.sin (Real.arccos (t / Real.sqrt (t ^ 2 + s ^ 2)))
        = s := by
      rw [Real.sin_arccos]
      have h0 : 0 ≤ 1 - (t / Real.sqrt (t ^ 2 + s ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg (t / Real.sqrt (t ^ 2 + s ^ 2))]
      have h5 : (Real.sqrt (t ^ 2 + s ^ 2) *
          Real.sqrt (1 - (t / Real.sqrt (t ^ 2 + s ^ 2)) ^ 2)) ^ 2 = s ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h0, div_pow, hsq]
        have hne : t ^ 2 + s ^ 2 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hs 2)).ne'
        field_simp
        ring
      exact (sq_eq_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) hs.le).1 h5
    exact Prod.ext e1 (pt_congr _ _ rfl e2)

theorem fwd_dist {X : Type} (d : X → X → ℝ) (p q : ConePt (SuspPt X)) :
    coneDist (suspDist d) p q =
      Real.sqrt (((fwd p).1 - (fwd q).1) ^ 2 + coneDist d (fwd p).2 (fwd q).2 ^ 2) := by
  have hpi : min (0 : ℝ) Real.pi = 0 := min_eq_left Real.pi_pos.le
  rcases p with _ | ⟨a, r, hr⟩ <;> rcases q with _ | ⟨b, s, hs⟩
  · simp [fwd, coneDist]
  · rcases b with _ | _ | ⟨y, β, hβ⟩
    · simp only [fwd, coneDist]
      rw [show (0 - s) ^ 2 + (0 : ℝ) ^ 2 = s ^ 2 by ring, Real.sqrt_sq hs.le]
    · simp only [fwd, coneDist]
      rw [show (0 - -s) ^ 2 + (0 : ℝ) ^ 2 = s ^ 2 by ring, Real.sqrt_sq hs.le]
    · simp only [fwd, coneDist]
      rw [show (0 - s * Real.cos β) ^ 2 + (s * Real.sin β) ^ 2 = s ^ 2 by
        linear_combination s ^ 2 * Real.sin_sq_add_cos_sq β, Real.sqrt_sq hs.le]
  · rcases a with _ | _ | ⟨x, α, hα⟩
    · simp only [fwd, coneDist]
      rw [show (r - 0) ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr.le]
    · simp only [fwd, coneDist]
      rw [show (-r - 0) ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr.le]
    · simp only [fwd, coneDist]
      rw [show (r * Real.cos α - 0) ^ 2 + (r * Real.sin α) ^ 2 = r ^ 2 by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq α, Real.sqrt_sq hr.le]
  · rcases a with _ | _ | ⟨x, α, hα⟩ <;> rcases b with _ | _ | ⟨y, β, hβ⟩
    · simp only [fwd, coneDist, suspDist]
      rw [hpi, Real.cos_zero]; congr 1; ring
    · simp only [fwd, coneDist, suspDist]
      rw [min_self, Real.cos_pi]; congr 1; ring
    · simp only [fwd, coneDist, suspDist]
      rw [min_eq_left hβ.2.le]; congr 1
      linear_combination (-s ^ 2) * Real.sin_sq_add_cos_sq β
    · simp only [fwd, coneDist, suspDist]
      rw [min_self, Real.cos_pi]; congr 1; ring
    · simp only [fwd, coneDist, suspDist]
      rw [hpi, Real.cos_zero]; congr 1; ring
    · simp only [fwd, coneDist, suspDist]
      rw [min_eq_left (by linarith [hβ.1]), Real.cos_pi_sub]; congr 1
      linear_combination (-s ^ 2) * Real.sin_sq_add_cos_sq β
    · simp only [fwd, coneDist, suspDist]
      rw [min_eq_left hα.2.le]; congr 1
      linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq α
    · simp only [fwd, coneDist, suspDist]
      rw [min_eq_left (by linarith [hα.1]), Real.cos_pi_sub]; congr 1
      linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq α
    · simp only [fwd]
      rw [cone_sq]
      simp only [coneDist, suspDist]
      rw [min_eq_left (Real.arccos_le_pi _),
        Real.cos_arccos (bd hα hβ _).1 (bd hα hβ _).2]
      congr 1
      linear_combination (-r ^ 2) * Real.sin_sq_add_cos_sq α +
        (-s ^ 2) * Real.sin_sq_add_cos_sq β

noncomputable def consE (k : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin k) ≃ EuclideanSpace ℝ (Fin (k + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp : Fin (k + 1) → ℝ)
  invFun w := (w.ofLp 0, WithLp.toLp 2 (fun i => w.ofLp i.succ))
  left_inv p := by
    rcases p with ⟨t, v⟩
    simp
  right_inv w := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

theorem consE_dist (k : ℕ) (p q : ℝ × EuclideanSpace ℝ (Fin k)) :
    dist (consE k p) (consE k q) ^ 2 = (p.1 - q.1) ^ 2 + dist p.2 q.2 ^ 2 := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), Fin.sum_univ_succ]
  simp [consE, Real.dist_eq, sq_abs]

theorem step {X Y : Type} (d : X → X → ℝ) (d' : Y → Y → ℝ) (k : ℕ)
    (e : ConePt Y ≃ EuclideanSpace ℝ (Fin k) × ConePt X)
    (he : ∀ p q : ConePt Y, coneDist d' p q =
      Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist d (e p).2 (e q).2 ^ 2)) :
    ∃ e' : ConePt (SuspPt Y) ≃ EuclideanSpace ℝ (Fin (k + 1)) × ConePt X,
      ∀ p q : ConePt (SuspPt Y), coneDist (suspDist d') p q =
        Real.sqrt (dist (e' p).1 (e' q).1 ^ 2 + coneDist d (e' p).2 (e' q).2 ^ 2) := by
  refine ⟨⟨fun p => (consE k ((fwd p).1, (e (fwd p).2).1), (e (fwd p).2).2),
    fun w => bwd (((consE k).symm w.1).1, e.symm (((consE k).symm w.1).2, w.2)),
    fun p => ?_, fun w => ?_⟩, ?_⟩
  · simp [bwd_fwd]
  · simp [fwd_bwd]
  · intro p q
    change coneDist (suspDist d') p q =
      Real.sqrt (dist (consE k ((fwd p).1, (e (fwd p).2).1))
        (consE k ((fwd q).1, (e (fwd q).2).1)) ^ 2 +
        coneDist d (e (fwd p).2).2 (e (fwd q).2).2 ^ 2)
    rw [fwd_dist, he, consE_dist,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    ring

theorem gen (X : Type) (d : X → X → ℝ) : ∀ k : ℕ,
    ∃ e : ConePt (IterSusp k X) ≃ EuclideanSpace ℝ (Fin k) × ConePt X,
      ∀ p q : ConePt (IterSusp k X),
        coneDist (iterSuspDist k d) p q =
          Real.sqrt (dist (e p).1 (e q).1 ^ 2 + coneDist d (e p).2 (e q).2 ^ 2) := by
  intro k
  induction k with
  | zero =>
    refine ⟨⟨fun p => (0, p), fun p => p.2, fun p => rfl,
      fun p => Prod.ext (Subsingleton.elim _ _) rfl⟩, ?_⟩
    intro p q
    change coneDist d p q =
      Real.sqrt (dist (0 : EuclideanSpace ℝ (Fin 0)) 0 ^ 2 + coneDist d p q ^ 2)
    rw [dist_self, show (0 : ℝ) ^ 2 + coneDist d p q ^ 2 = coneDist d p q ^ 2 by ring,
      Real.sqrt_sq (coneDist_nonneg d p q)]
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    exact step d (iterSuspDist k d) k e he

end Mo500323

theorem OMA.solution : type_of% @OMA.S_mo_500323.main := by
  intro k X _
  exact Mo500323.gen X dist k
