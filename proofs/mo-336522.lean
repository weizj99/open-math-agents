import OMAStatements.S_mo_336522

-- Problem: Iterated polyhedron face twisting
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_336522.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped RealInnerProductSpace
open OMA.S_mo_336522

namespace TT336522

/-- `τ = 1/√3`. -/
noncomputable def τ : ℝ := Real.sqrt 3 / 3

lemma τ_pos : 0 < τ := by unfold τ; positivity

lemma τ_sq : τ * τ = 1 / 3 := by
  unfold τ
  have h := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith

lemma cos_eq : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

lemma sin_eq : Real.sin (2 * Real.pi / 3) = 3 / 2 * τ := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]; unfold τ; ring

noncomputable def pt (x y z : ℝ) : E3 := !₂[x, y, z]

lemma pt0 (x y z : ℝ) : (pt x y z) 0 = x := rfl
lemma pt1 (x y z : ℝ) : (pt x y z) 1 = y := rfl
lemma pt2 (x y z : ℝ) : (pt x y z) 2 = z := rfl

lemma ext3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma inner3 (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The truncated tetrahedron as an intersection of eight half-spaces. -/
def Hs : Set E3 := {x | x 0 + x 1 + x 2 ≤ 5 ∧ -3 ≤ x 0 + x 1 + x 2 ∧
  x 0 - x 1 - x 2 ≤ 5 ∧ -3 ≤ x 0 - x 1 - x 2 ∧
  -x 0 + x 1 - x 2 ≤ 5 ∧ -3 ≤ -x 0 + x 1 - x 2 ∧
  -x 0 - x 1 + x 2 ≤ 5 ∧ -3 ≤ -x 0 - x 1 + x 2}

lemma mem_Hs (x : E3) : x ∈ Hs ↔ (x 0 + x 1 + x 2 ≤ 5 ∧ -3 ≤ x 0 + x 1 + x 2 ∧
  x 0 - x 1 - x 2 ≤ 5 ∧ -3 ≤ x 0 - x 1 - x 2 ∧
  -x 0 + x 1 - x 2 ≤ 5 ∧ -3 ≤ -x 0 + x 1 - x 2 ∧
  -x 0 - x 1 + x 2 ≤ 5 ∧ -3 ≤ -x 0 - x 1 + x 2) := Iff.rfl

/-- Its open interior part. -/
def Us : Set E3 := {x | x 0 + x 1 + x 2 < 5 ∧ -3 < x 0 + x 1 + x 2 ∧
  x 0 - x 1 - x 2 < 5 ∧ -3 < x 0 - x 1 - x 2 ∧
  -x 0 + x 1 - x 2 < 5 ∧ -3 < -x 0 + x 1 - x 2 ∧
  -x 0 - x 1 + x 2 < 5 ∧ -3 < -x 0 - x 1 + x 2}

lemma mem_Us (x : E3) : x ∈ Us ↔ (x 0 + x 1 + x 2 < 5 ∧ -3 < x 0 + x 1 + x 2 ∧
  x 0 - x 1 - x 2 < 5 ∧ -3 < x 0 - x 1 - x 2 ∧
  -x 0 + x 1 - x 2 < 5 ∧ -3 < -x 0 + x 1 - x 2 ∧
  -x 0 - x 1 + x 2 < 5 ∧ -3 < -x 0 - x 1 + x 2) := Iff.rfl

lemma Us_sub : Us ⊆ Hs := by
  intro x hx
  rw [mem_Us] at hx
  rw [mem_Hs]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx
  exact ⟨h1.le, h2.le, h3.le, h4.le, h5.le, h6.le, h7.le, h8.le⟩

lemma isOpen_Us : IsOpen Us := by
  have c1 : Continuous fun x : E3 => x 0 + x 1 + x 2 := by fun_prop
  have c2 : Continuous fun x : E3 => x 0 - x 1 - x 2 := by fun_prop
  have c3 : Continuous fun x : E3 => -x 0 + x 1 - x 2 := by fun_prop
  have c4 : Continuous fun x : E3 => -x 0 - x 1 + x 2 := by fun_prop
  unfold Us
  exact (isOpen_lt c1 continuous_const).and <| (isOpen_lt continuous_const c1).and <|
    (isOpen_lt c2 continuous_const).and <| (isOpen_lt continuous_const c2).and <|
    (isOpen_lt c3 continuous_const).and <| (isOpen_lt continuous_const c3).and <|
    (isOpen_lt c4 continuous_const).and (isOpen_lt continuous_const c4)

lemma zero_mem_Us : (0 : E3) ∈ Us := by
  rw [mem_Us]; simp only [PiLp.zero_apply]; norm_num

lemma zero_mem_Hs : (0 : E3) ∈ Hs := Us_sub zero_mem_Us

/-- The twelve vertices. -/
noncomputable def Vs : Set E3 := {pt 3 1 1, pt 1 3 1, pt 1 1 3, pt 3 (-1) (-1), pt 1 (-1) (-3),
  pt 1 (-3) (-1), pt (-1) 3 (-1), pt (-1) 1 (-3), pt (-3) 1 (-1), pt (-1) (-1) 3,
  pt (-1) (-3) 1, pt (-3) (-1) 1}

lemma Vs_sub : Vs ⊆ Hs := by
  intro v hv
  simp only [Vs, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [mem_Hs]; simp only [pt0, pt1, pt2]; norm_num)

lemma lin_le (s t p q b : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hp : p ≤ b)
    (hq : q ≤ b) : s * p + t * q ≤ b := by
  have e : b = s * b + t * b := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_nonneg hs (sub_nonneg.2 hp), mul_nonneg ht (sub_nonneg.2 hq)]

lemma convex_Hs : Convex ℝ Hs := by
  intro x hx y hy s t hs ht hst
  rw [mem_Hs] at hx hy ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hx
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [lin_le s t _ _ 5 hs ht hst a1 b1]
  · linarith [lin_le s t (-(x 0 + x 1 + x 2)) (-(y 0 + y 1 + y 2)) 3 hs ht hst (by linarith)
      (by linarith)]
  · linarith [lin_le s t _ _ 5 hs ht hst a3 b3]
  · linarith [lin_le s t (-(x 0 - x 1 - x 2)) (-(y 0 - y 1 - y 2)) 3 hs ht hst (by linarith)
      (by linarith)]
  · linarith [lin_le s t _ _ 5 hs ht hst a5 b5]
  · linarith [lin_le s t (-(-x 0 + x 1 - x 2)) (-(-y 0 + y 1 - y 2)) 3 hs ht hst (by linarith)
      (by linarith)]
  · linarith [lin_le s t _ _ 5 hs ht hst a7 b7]
  · linarith [lin_le s t (-(-x 0 - x 1 + x 2)) (-(-y 0 - y 1 + y 2)) 3 hs ht hst (by linarith)
      (by linarith)]

/-! ### The half-space description is contained in the hull of the vertices -/

lemma sorted_bd (a1 a2 a3 a4 l1 l2 l3 l4 : ℝ) (h12 : a2 ≤ a1) (h23 : a3 ≤ a2) (h24 : a4 ≤ a2)
    (p1 : 0 ≤ l1) (p3 : 0 ≤ l3) (p4 : 0 ≤ l4) (q1 : l1 ≤ 2 / 3) (hs : l1 + l2 + l3 + l4 = 1) :
    a1 * l1 + a2 * l2 + a3 * l3 + a4 * l4 ≤ 2 / 3 * a1 + 1 / 3 * a2 := by
  have e : l2 = 1 - l1 - l3 - l4 := by linarith
  subst e
  nlinarith [mul_nonneg (sub_nonneg.2 h23) p3, mul_nonneg (sub_nonneg.2 h24) p4,
    mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 q1)]

lemma key3 (a1 a2 a3 a4 l1 l2 l3 l4 S : ℝ) (t2 : a2 ≤ a1) (t3 : a3 ≤ a1) (t4 : a4 ≤ a1)
    (p1 : 0 ≤ l1) (p2 : 0 ≤ l2) (p3 : 0 ≤ l3) (p4 : 0 ≤ l4) (q1 : l1 ≤ 2 / 3)
    (hs : l1 + l2 + l3 + l4 = 1) (hS : S = a1 * l1 + a2 * l2 + a3 * l3 + a4 * l4)
    (h12 : 2 / 3 * a1 + 1 / 3 * a2 < S) (h13 : 2 / 3 * a1 + 1 / 3 * a3 < S)
    (h14 : 2 / 3 * a1 + 1 / 3 * a4 < S) : False := by
  rcases le_total a2 a3 with c | c <;> rcases le_total a2 a4 with d | d <;>
  rcases le_total a3 a4 with e | e <;>
  first
  | linarith [sorted_bd a1 a2 a3 a4 l1 l2 l3 l4 t2 (by linarith) (by linarith)
      p1 p3 p4 q1 hs]
  | linarith [sorted_bd a1 a3 a2 a4 l1 l3 l2 l4 t3 (by linarith) (by linarith)
      p1 p2 p4 q1 (by linarith)]
  | linarith [sorted_bd a1 a4 a2 a3 l1 l4 l2 l3 t4 (by linarith) (by linarith)
      p1 p2 p3 q1 (by linarith)]

lemma key (a1 a2 a3 a4 l1 l2 l3 l4 S : ℝ) (p1 : 0 ≤ l1) (p2 : 0 ≤ l2) (p3 : 0 ≤ l3)
    (p4 : 0 ≤ l4) (q1 : l1 ≤ 2 / 3) (q2 : l2 ≤ 2 / 3) (q3 : l3 ≤ 2 / 3) (q4 : l4 ≤ 2 / 3)
    (hs : l1 + l2 + l3 + l4 = 1) (hS : S = a1 * l1 + a2 * l2 + a3 * l3 + a4 * l4)
    (h12 : 2 / 3 * a1 + 1 / 3 * a2 < S) (h13 : 2 / 3 * a1 + 1 / 3 * a3 < S)
    (h14 : 2 / 3 * a1 + 1 / 3 * a4 < S) (h21 : 2 / 3 * a2 + 1 / 3 * a1 < S)
    (h23 : 2 / 3 * a2 + 1 / 3 * a3 < S) (h24 : 2 / 3 * a2 + 1 / 3 * a4 < S)
    (h31 : 2 / 3 * a3 + 1 / 3 * a1 < S) (h32 : 2 / 3 * a3 + 1 / 3 * a2 < S)
    (h34 : 2 / 3 * a3 + 1 / 3 * a4 < S) (h41 : 2 / 3 * a4 + 1 / 3 * a1 < S)
    (h42 : 2 / 3 * a4 + 1 / 3 * a2 < S) (h43 : 2 / 3 * a4 + 1 / 3 * a3 < S) : False := by
  rcases le_total a1 a2 with c12 | c12
  · rcases le_total a3 a4 with c34 | c34
    · rcases le_total a2 a4 with c | c
      · exact key3 a4 a1 a2 a3 l4 l1 l2 l3 S (by linarith) (by linarith) (by linarith)
          p4 p1 p2 p3 q4 (by linarith) (by rw [hS]; ring) h41 h42 h43
      · exact key3 a2 a1 a3 a4 l2 l1 l3 l4 S (by linarith) (by linarith) (by linarith)
          p2 p1 p3 p4 q2 (by linarith) (by rw [hS]; ring) h21 h23 h24
    · rcases le_total a2 a3 with c | c
      · exact key3 a3 a1 a2 a4 l3 l1 l2 l4 S (by linarith) (by linarith) (by linarith)
          p3 p1 p2 p4 q3 (by linarith) (by rw [hS]; ring) h31 h32 h34
      · exact key3 a2 a1 a3 a4 l2 l1 l3 l4 S (by linarith) (by linarith) (by linarith)
          p2 p1 p3 p4 q2 (by linarith) (by rw [hS]; ring) h21 h23 h24
  · rcases le_total a3 a4 with c34 | c34
    · rcases le_total a1 a4 with c | c
      · exact key3 a4 a1 a2 a3 l4 l1 l2 l3 S (by linarith) (by linarith) (by linarith)
          p4 p1 p2 p3 q4 (by linarith) (by rw [hS]; ring) h41 h42 h43
      · exact key3 a1 a2 a3 a4 l1 l2 l3 l4 S (by linarith) (by linarith) (by linarith)
          p1 p2 p3 p4 q1 hs hS h12 h13 h14
    · rcases le_total a1 a3 with c | c
      · exact key3 a3 a1 a2 a4 l3 l1 l2 l4 S (by linarith) (by linarith) (by linarith)
          p3 p1 p2 p4 q3 (by linarith) (by rw [hS]; ring) h31 h32 h34
      · exact key3 a1 a2 a3 a4 l1 l2 l3 l4 S (by linarith) (by linarith) (by linarith)
          p1 p2 p3 p4 q1 hs hS h12 h13 h14

lemma Hs_sub : Hs ⊆ convexHull ℝ Vs := by
  intro x hx
  by_contra hxn
  have hfin : Vs.Finite := by unfold Vs; exact Set.toFinite _
  obtain ⟨f, s, hf, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ Vs)
    (hfin.isClosed_convexHull ℝ) hxn
  obtain ⟨w, hw⟩ : ∃ w : E3, w = (InnerProductSpace.toDual ℝ E3).symm f := ⟨_, rfl⟩
  have hfw : ∀ y, f y = w 0 * y 0 + w 1 * y 1 + w 2 * y 2 := by
    intro y; rw [← inner3, hw, InnerProductSpace.toDual_symm_apply]
  have hv : ∀ v ∈ Vs, f v < f x := fun v hv => lt_trans (hf v (subset_convexHull ℝ Vs hv)) hfx
  rw [mem_Hs] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx
  have e1 := hv (pt 3 1 1) (by simp [Vs])
  have e2 := hv (pt 1 3 1) (by simp [Vs])
  have e3 := hv (pt 1 1 3) (by simp [Vs])
  have e4 := hv (pt 3 (-1) (-1)) (by simp [Vs])
  have e5 := hv (pt 1 (-1) (-3)) (by simp [Vs])
  have e6 := hv (pt 1 (-3) (-1)) (by simp [Vs])
  have e7 := hv (pt (-1) 3 (-1)) (by simp [Vs])
  have e8 := hv (pt (-1) 1 (-3)) (by simp [Vs])
  have e9 := hv (pt (-3) 1 (-1)) (by simp [Vs])
  have e10 := hv (pt (-1) (-1) 3) (by simp [Vs])
  have e11 := hv (pt (-1) (-3) 1) (by simp [Vs])
  have e12 := hv (pt (-3) (-1) 1) (by simp [Vs])
  simp only [hfw, pt0, pt1, pt2] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  refine key (w 0 + w 1 + w 2) (w 0 - w 1 - w 2) (-w 0 + w 1 - w 2) (-w 0 - w 1 + w 2)
    ((x 0 + x 1 + x 2 + 3) / 12) ((x 0 - x 1 - x 2 + 3) / 12) ((-x 0 + x 1 - x 2 + 3) / 12)
    ((-x 0 - x 1 + x 2 + 3) / 12) ((w 0 * x 0 + w 1 * x 1 + w 2 * x 2) / 3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals linarith

lemma P_eq : convexHull ℝ Vs = Hs :=
  Set.Subset.antisymm (convexHull_min Vs_sub convex_Hs) Hs_sub

/-! ### Faces and normals -/

noncomputable def nrm (a b c : ℝ) : E3 := pt (a * τ) (b * τ) (c * τ)

lemma inner_nrm (y : E3) (a b c : ℝ) :
    ⟪y, nrm a b c⟫ = τ * (a * y 0 + b * y 1 + c * y 2) := by
  rw [inner3]; simp only [nrm, pt0, pt1, pt2]; ring

lemma mem_face_of (x : E3) (a b c : ℝ) (hx : x ∈ Hs)
    (h : ∀ y ∈ Hs, a * y 0 + b * y 1 + c * y 2 ≤ a * x 0 + b * x 1 + c * x 2) :
    x ∈ face Hs (nrm a b c) := by
  refine ⟨hx, fun y hy => ?_⟩
  rw [inner_nrm, inner_nrm]
  exact mul_le_mul_of_nonneg_left (h y hy) τ_pos.le

lemma face_le {x y : E3} {a b c : ℝ} (hx : x ∈ face Hs (nrm a b c)) (hy : y ∈ Hs) :
    a * y 0 + b * y 1 + c * y 2 ≤ a * x 0 + b * x 1 + c * x 2 := by
  have h := hx.2 y hy
  rw [inner_nrm, inner_nrm] at h
  exact le_of_mul_le_mul_left h τ_pos

lemma norm_nrm (a b c : ℝ) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    ‖nrm a b c‖ = 1 := by
  have h := real_inner_self_eq_norm_sq (nrm a b c)
  rw [inner3] at h
  simp only [nrm, pt0, pt1, pt2] at h
  have h1 : ‖pt (a * τ) (b * τ) (c * τ)‖ ^ 2 = 1 := by
    rw [← h]
    linear_combination 3 * τ_sq + τ * τ * ha + τ * τ * hb + τ * τ * hc
  have h2 := norm_nonneg (pt (a * τ) (b * τ) (c * τ))
  show ‖pt (a * τ) (b * τ) (c * τ)‖ = 1
  nlinarith

lemma col_det {p q r : E3} (h : Collinear ℝ ({p, q, r} : Set E3)) :
    (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨s, hs⟩ := hv q (by simp)
  obtain ⟨t, ht⟩ := hv r (by simp)
  have q0 : q 0 = s * v 0 + p 0 := by
    have := congrArg (fun z : E3 => z 0) hs; simpa using this
  have q1 : q 1 = s * v 1 + p 1 := by
    have := congrArg (fun z : E3 => z 1) hs; simpa using this
  have r0 : r 0 = t * v 0 + p 0 := by
    have := congrArg (fun z : E3 => z 0) ht; simpa using this
  have r1 : r 1 = t * v 1 + p 1 := by
    have := congrArg (fun z : E3 => z 1) ht; simpa using this
  rw [q0, q1, r0, r1]; ring

lemma fn_of (a b c : ℝ) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (p q r : E3)
    (hp : p ∈ face Hs (nrm a b c)) (hq : q ∈ face Hs (nrm a b c))
    (hr : r ∈ face Hs (nrm a b c))
    (hdet : (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) ≠ 0) :
    IsFaceNormal Hs (nrm a b c) := by
  refine ⟨norm_nrm a b c ha hb hc, fun hcol => hdet ?_⟩
  have hc3 : Collinear ℝ ({p, q, r} : Set E3) := hcol.subset (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  exact col_det hc3

lemma le5 (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (habc : a * b * c = 1) (y : E3) (hy : y ∈ Hs) : a * y 0 + b * y 1 + c * y 2 ≤ 5 := by
  rw [mem_Hs] at hy
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hy
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    linarith

lemma tri_fn (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (habc : a * b * c = 1) : IsFaceNormal Hs (nrm a b c) := by
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb2 : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have m1 : pt (3 * a) b c ∈ Hs := by
    rw [mem_Hs]; simp only [pt0, pt1, pt2]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first
      | (exfalso; norm_num at habc; done)
      | norm_num
  have m2 : pt a (3 * b) c ∈ Hs := by
    rw [mem_Hs]; simp only [pt0, pt1, pt2]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first
      | (exfalso; norm_num at habc; done)
      | norm_num
  have m3 : pt a b (3 * c) ∈ Hs := by
    rw [mem_Hs]; simp only [pt0, pt1, pt2]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first
      | (exfalso; norm_num at habc; done)
      | norm_num
  refine fn_of a b c ha2 hb2 hc2 (pt (3 * a) b c) (pt a (3 * b) c) (pt a b (3 * c))
    (mem_face_of _ _ _ _ m1 fun y hy => ?_) (mem_face_of _ _ _ _ m2 fun y hy => ?_)
    (mem_face_of _ _ _ _ m3 fun y hy => ?_) ?_
  · have := le5 a b c ha hb hc habc y hy
    simp only [pt0, pt1, pt2]; nlinarith
  · have := le5 a b c ha hb hc habc y hy
    simp only [pt0, pt1, pt2]; nlinarith
  · have := le5 a b c ha hb hc habc y hy
    simp only [pt0, pt1, pt2]; nlinarith
  · simp only [pt0, pt1, pt2]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

lemma cover_pt (x : E3) (hx : x ∈ Hs) (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (habc : a * b * c = 1) (h5 : a * x 0 + b * x 1 + c * x 2 = 5) :
    x ∈ ⋃ (u : E3) (_ : IsFaceNormal Hs u), face Hs u :=
  Set.mem_iUnion₂.2 ⟨nrm a b c, tri_fn a b c ha hb hc habc,
    mem_face_of _ _ _ _ hx fun y hy => by rw [h5]; exact le5 a b c ha hb hc habc y hy⟩

lemma cover : Vs ⊆ ⋃ (u : E3) (_ : IsFaceNormal Hs u), face Hs u := by
  intro v hv
  have hvH := Vs_sub hv
  simp only [Vs, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_pt _ hvH 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)
  · exact cover_pt _ hvH (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [pt0, pt1, pt2]; norm_num)

/-! ### The rotation by `2π/3` about a facet normal is a signed coordinate permutation -/

lemma rot0 (u v : E3) (θ : ℝ) : (rotAxis u θ v) 0 = Real.cos θ * v 0 +
    Real.sin θ * (u 1 * v 2 - u 2 * v 1) +
    (1 - Real.cos θ) * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 0 := by
  unfold rotAxis cross
  rw [inner3]
  simp [cross_apply]

lemma rot1 (u v : E3) (θ : ℝ) : (rotAxis u θ v) 1 = Real.cos θ * v 1 +
    Real.sin θ * (u 2 * v 0 - u 0 * v 2) +
    (1 - Real.cos θ) * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 1 := by
  unfold rotAxis cross
  rw [inner3]
  simp [cross_apply]

lemma rot2 (u v : E3) (θ : ℝ) : (rotAxis u θ v) 2 = Real.cos θ * v 2 +
    Real.sin θ * (u 0 * v 1 - u 1 * v 0) +
    (1 - Real.cos θ) * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 2 := by
  unfold rotAxis cross
  rw [inner3]
  simp [cross_apply]

noncomputable def G (a b c : ℝ) (v : E3) : E3 :=
  pt (((a * b - c) * v 1 + (a * c + b) * v 2) / 2)
    (((a * b + c) * v 0 + (b * c - a) * v 2) / 2)
    (((a * c - b) * v 0 + (b * c + a) * v 1) / 2)

lemma rot_formula (a b c : ℝ) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (v : E3) :
    rotAxis (nrm a b c) (2 * Real.pi / 3) v = G a b c v := by
  apply ext3
  · rw [rot0, cos_eq, sin_eq]
    simp only [nrm, G, pt0, pt1, pt2]
    linear_combination (3 / 2 * ((b * v 2 - c * v 1) + a * (a * v 0 + b * v 1 + c * v 2))) * τ_sq
      + (v 0 / 2) * ha
  · rw [rot1, cos_eq, sin_eq]
    simp only [nrm, G, pt0, pt1, pt2]
    linear_combination (3 / 2 * ((c * v 0 - a * v 2) + b * (a * v 0 + b * v 1 + c * v 2))) * τ_sq
      + (v 1 / 2) * hb
  · rw [rot2, cos_eq, sin_eq]
    simp only [nrm, G, pt0, pt1, pt2]
    linear_combination (3 / 2 * ((a * v 1 - b * v 0) + c * (a * v 0 + b * v 1 + c * v 2))) * τ_sq
      + (v 2 / 2) * hc

lemma G_Hs (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (x : E3) (hx : x ∈ Hs) : G a b c x ∈ Hs := by
  rw [mem_Hs] at hx ⊢
  simp only [G, pt0, pt1, pt2]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hx
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)

lemma G_inner (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (x : E3) : a * (G a b c x) 0 + b * (G a b c x) 1 + c * (G a b c x) 2 =
      a * x 0 + b * x 1 + c * x 2 := by
  simp only [G, pt0, pt1, pt2]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> ring

lemma G_cube (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (x : E3) : G a b c (G a b c (G a b c x)) = x := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    (apply ext3 <;> simp only [G, pt0, pt1, pt2] <;> ring)

lemma G_sub (a b c : ℝ) (x y : E3) : G a b c (x - y) = G a b c x - G a b c y := by
  apply ext3 <;> simp only [G, pt0, pt1, pt2, PiLp.sub_apply] <;> ring

lemma G_iso (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    Isometry (G a b c) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, G, pt0, pt1, pt2]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> ring

lemma face_image (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : G a b c '' face Hs (nrm a b c) = face Hs (nrm a b c) := by
  have step : ∀ x ∈ face Hs (nrm a b c), G a b c x ∈ face Hs (nrm a b c) := fun x hx =>
    mem_face_of _ _ _ _ (G_Hs a b c ha hb hc x hx.1) fun y hy => by
      rw [G_inner a b c ha hb hc]; exact face_le hx hy
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact step x hx
  · intro x hx
    exact ⟨G a b c (G a b c x), step _ (step _ hx), G_cube a b c ha hb hc x⟩

lemma rot_face (cen : Set E3 → E3) (hcen : IsCentreRule cen) (hpoly : IsConvexPolyhedron Hs)
    (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1)
    (hfn : IsFaceNormal Hs (nrm a b c)) :
    rotAbout (cen (face Hs (nrm a b c))) (nrm a b c) (2 * Real.pi / 3) '' face Hs (nrm a b c)
      = face Hs (nrm a b c) := by
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hb2 : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hfix := hcen Hs (nrm a b c) hpoly hfn (G a b c) (G_iso a b c ha hb hc)
    (face_image a b c ha hb hc)
  have hrot : ∀ x, rotAbout (cen (face Hs (nrm a b c))) (nrm a b c) (2 * Real.pi / 3) x
      = G a b c x := by
    intro x
    unfold rotAbout
    rw [rot_formula a b c ha2 hb2 hc2, G_sub, hfix]
    abel
  rw [Set.image_congr fun x _ => hrot x]
  exact face_image a b c ha hb hc

/-! ### Classification of the face normals -/

lemma no_max (u : E3) (hu : u ≠ 0) (m : E3) (hm : m ∈ Us) :
    ∃ y ∈ Hs, ⟪m, u⟫ < ⟪y, u⟫ := by
  have hc : Continuous (fun t : ℝ => m + t • u) := by fun_prop
  have ho := isOpen_Us.preimage hc
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => m + t • u) ⁻¹' Us := by
    simpa using hm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho 0 h0
  have ht : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  refine ⟨m + (ε / 2) • u, Us_sub (hball ht), ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 hu
  have : 0 < ε / 2 * ‖u‖ ^ 2 := by positivity
  linarith

lemma exists_tight (u : E3) (hu : u ≠ 0) :
    (∀ x ∈ face Hs u, x 0 + x 1 + x 2 = 5) ∨ (∀ x ∈ face Hs u, x 0 + x 1 + x 2 = -3) ∨
    (∀ x ∈ face Hs u, x 0 - x 1 - x 2 = 5) ∨ (∀ x ∈ face Hs u, x 0 - x 1 - x 2 = -3) ∨
    (∀ x ∈ face Hs u, -x 0 + x 1 - x 2 = 5) ∨ (∀ x ∈ face Hs u, -x 0 + x 1 - x 2 = -3) ∨
    (∀ x ∈ face Hs u, -x 0 - x 1 + x 2 = 5) ∨ (∀ x ∈ face Hs u, -x 0 - x 1 + x 2 = -3) := by
  by_contra hcon
  simp only [not_or, not_forall] at hcon
  obtain ⟨⟨p1, hp1, n1⟩, ⟨p2, hp2, n2⟩, ⟨p3, hp3, n3⟩, ⟨p4, hp4, n4⟩, ⟨p5, hp5, n5⟩,
    ⟨p6, hp6, n6⟩, ⟨p7, hp7, n7⟩, ⟨p8, hp8, n8⟩⟩ := hcon
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := (mem_Hs p1).1 hp1.1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := (mem_Hs p2).1 hp2.1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := (mem_Hs p3).1 hp3.1
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := (mem_Hs p4).1 hp4.1
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := (mem_Hs p5).1 hp5.1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := (mem_Hs p6).1 hp6.1
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := (mem_Hs p7).1 hp7.1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := (mem_Hs p8).1 hp8.1
  have s1 := lt_of_le_of_ne a1 n1
  have s2 := lt_of_le_of_ne b2 (Ne.symm n2)
  have s3 := lt_of_le_of_ne c3 n3
  have s4 := lt_of_le_of_ne d4 (Ne.symm n4)
  have s5 := lt_of_le_of_ne e5 n5
  have s6 := lt_of_le_of_ne f6 (Ne.symm n6)
  have s7 := lt_of_le_of_ne g7 n7
  have s8 := lt_of_le_of_ne k8 (Ne.symm n8)
  have hm : (1 / 8 : ℝ) • (p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8) ∈ Us := by
    rw [mem_Us]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  obtain ⟨y, hy, hlt⟩ := no_max u hu _ hm
  have t1 := hp1.2 y hy
  have t2 := hp2.2 y hy
  have t3 := hp3.2 y hy
  have t4 := hp4.2 y hy
  have t5 := hp5.2 y hy
  have t6 := hp6.2 y hy
  have t7 := hp7.2 y hy
  have t8 := hp8.2 y hy
  rw [real_inner_smul_left] at hlt
  simp only [inner_add_left] at hlt
  linarith

lemma line_alg (a b c u0 u1 u2 d0 d1 d2 : ℝ) (h1 : a * d0 + b * d1 + c * d2 = 0)
    (h2 : u0 * d0 + u1 * d1 + u2 * d2 = 0) :
    (d0 * (b * u2 - c * u1) + d1 * (c * u0 - a * u2) + d2 * (a * u1 - b * u0)) *
        (b * u2 - c * u1) =
      d0 * ((b * u2 - c * u1) ^ 2 + (c * u0 - a * u2) ^ 2 + (a * u1 - b * u0) ^ 2) ∧
    (d0 * (b * u2 - c * u1) + d1 * (c * u0 - a * u2) + d2 * (a * u1 - b * u0)) *
        (c * u0 - a * u2) =
      d1 * ((b * u2 - c * u1) ^ 2 + (c * u0 - a * u2) ^ 2 + (a * u1 - b * u0) ^ 2) ∧
    (d0 * (b * u2 - c * u1) + d1 * (c * u0 - a * u2) + d2 * (a * u1 - b * u0)) *
        (a * u1 - b * u0) =
      d2 * ((b * u2 - c * u1) ^ 2 + (c * u0 - a * u2) ^ 2 + (a * u1 - b * u0) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-((c * u0 - a * u2) * c - (a * u1 - b * u0) * b)) * h2
      + ((c * u0 - a * u2) * u2 - (a * u1 - b * u0) * u1) * h1
  · linear_combination (-((a * u1 - b * u0) * a - (b * u2 - c * u1) * c)) * h2
      + ((a * u1 - b * u0) * u0 - (b * u2 - c * u1) * u2) * h1
  · linear_combination (-((b * u2 - c * u1) * b - (c * u0 - a * u2) * a)) * h2
      + ((b * u2 - c * u1) * u1 - (c * u0 - a * u2) * u0) * h1

lemma dir_of_tight (u : E3) (hu : IsFaceNormal Hs u) (a b c : ℝ) (ha : a * a = 1)
    (hb : b * b = 1) (hc : c * c = 1) (bd : ℝ) (hbd : 0 < bd)
    (ht : ∀ x ∈ face Hs u, a * x 0 + b * x 1 + c * x 2 = bd) : u = nrm a b c := by
  obtain ⟨hn, hnc⟩ := hu
  have hne : (face Hs u).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hnc
    exact hnc (collinear_empty ℝ E3)
  obtain ⟨p0, hp0⟩ := hne
  have hw : b * u 2 - c * u 1 = 0 ∧ c * u 0 - a * u 2 = 0 ∧ a * u 1 - b * u 0 = 0 := by
    by_contra hw
    apply hnc
    rw [collinear_iff_of_mem hp0]
    refine ⟨pt (b * u 2 - c * u 1) (c * u 0 - a * u 2) (a * u 1 - b * u 0), fun p hp => ?_⟩
    have h1 : a * (p 0 - p0 0) + b * (p 1 - p0 1) + c * (p 2 - p0 2) = 0 := by
      linarith [ht p hp, ht p0 hp0]
    have h2 : u 0 * (p 0 - p0 0) + u 1 * (p 1 - p0 1) + u 2 * (p 2 - p0 2) = 0 := by
      have e1 := hp.2 p0 hp0.1
      have e2 := hp0.2 p hp.1
      rw [inner3, inner3] at e1 e2
      linarith
    have hW : (b * u 2 - c * u 1) ^ 2 + (c * u 0 - a * u 2) ^ 2 + (a * u 1 - b * u 0) ^ 2 ≠ 0 := by
      intro h0
      apply hw
      have z1 : (b * u 2 - c * u 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (b * u 2 - c * u 1), sq_nonneg (c * u 0 - a * u 2),
          sq_nonneg (a * u 1 - b * u 0)]
      have z2 : (c * u 0 - a * u 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (b * u 2 - c * u 1), sq_nonneg (c * u 0 - a * u 2),
          sq_nonneg (a * u 1 - b * u 0)]
      have z3 : (a * u 1 - b * u 0) ^ 2 = 0 := by
        nlinarith [sq_nonneg (b * u 2 - c * u 1), sq_nonneg (c * u 0 - a * u 2),
          sq_nonneg (a * u 1 - b * u 0)]
      exact ⟨pow_eq_zero_iff (two_ne_zero) |>.1 z1, pow_eq_zero_iff (two_ne_zero) |>.1 z2,
        pow_eq_zero_iff (two_ne_zero) |>.1 z3⟩
    obtain ⟨l0, l1, l2⟩ := line_alg a b c (u 0) (u 1) (u 2) (p 0 - p0 0) (p 1 - p0 1)
      (p 2 - p0 2) h1 h2
    refine ⟨((p 0 - p0 0) * (b * u 2 - c * u 1) + (p 1 - p0 1) * (c * u 0 - a * u 2) +
      (p 2 - p0 2) * (a * u 1 - b * u 0)) /
      ((b * u 2 - c * u 1) ^ 2 + (c * u 0 - a * u 2) ^ 2 + (a * u 1 - b * u 0) ^ 2), ?_⟩
    apply ext3
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt0]
      rw [div_mul_eq_mul_div, l0, mul_div_assoc, div_self hW]; ring
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt1]
      rw [div_mul_eq_mul_div, l1, mul_div_assoc, div_self hW]; ring
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2]
      rw [div_mul_eq_mul_div, l2, mul_div_assoc, div_self hW]; ring
  obtain ⟨w0, w1, w2⟩ := hw
  obtain ⟨t, ht0⟩ : ∃ t : ℝ, t = a * u 0 := ⟨_, rfl⟩
  have e0 : u 0 = a * t := by rw [ht0]; linear_combination (-(u 0)) * ha
  have e1 : u 1 = b * t := by rw [ht0]; linear_combination (-(u 1)) * ha + a * w2
  have e2 : u 2 = c * t := by rw [ht0]; linear_combination (-(u 2)) * ha - a * w1
  have hnorm : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [inner3, hn] at h
    linarith
  have ht3 : 3 * t ^ 2 = 1 := by
    have h := hnorm
    rw [e0, e1, e2] at h
    linear_combination h - t ^ 2 * ha - t ^ 2 * hb - t ^ 2 * hc
  have htn : 0 ≤ t := by
    have e := hp0.2 0 zero_mem_Hs
    rw [inner3, inner3] at e
    simp only [PiLp.zero_apply, zero_mul, add_zero] at e
    have hb0 := ht p0 hp0
    rw [e0, e1, e2] at e
    have h : 0 ≤ t * bd := by rw [← hb0]; linarith
    exact nonneg_of_mul_nonneg_left h hbd
  have htτ : t = τ := by
    have h : (t - τ) * (t + τ) = 0 := by linear_combination (1 / 3) * ht3 - τ_sq
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · linarith [τ_pos]
  apply ext3
  · simp only [nrm, pt0]; rw [e0, htτ]
  · simp only [nrm, pt1]; rw [e1, htτ]
  · simp only [nrm, pt2]; rw [e2, htτ]

lemma classify (u : E3) (hu : IsFaceNormal Hs u) :
    ∃ a b c : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧ u = nrm a b c := by
  have hu0 : u ≠ 0 := by
    intro h; have := hu.1; rw [h, norm_zero] at this; norm_num at this
  rcases exists_tight u hu0 with h | h | h | h | h | h | h | h
  · exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num,
      dir_of_tight u hu 1 1 1 (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num)
        fun x hx => by linarith [h x hx]⟩
  · exact ⟨-1, -1, -1, by norm_num, by norm_num, by norm_num,
      dir_of_tight u hu (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) 3 (by norm_num)
        fun x hx => by linarith [h x hx]⟩
  · exact ⟨1, -1, -1, by norm_num, by norm_num, by norm_num,
      dir_of_tight u hu 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num)
        fun x hx => by linarith [h x hx]⟩
  · exact ⟨-1, 1, 1, by norm_num, by norm_num, by norm_num,
      dir_of_tight u hu (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) 3 (by norm_num)
        fun x hx => by linarith [h x hx]⟩
  · exact ⟨-1, 1, -1, by norm_num, by norm_num, by norm_num,
      dir_of_tight u hu (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num)
        fun x hx => by linarith [h x hx]⟩
  · exact ⟨1, -1, 1, by norm_num, by norm_num, by norm_num,
      dir_of_tight u hu 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) 3 (by norm_num)
        fun x hx => by linarith [h x hx]⟩
  · exact ⟨-1, -1, 1, by norm_num, by norm_num, by norm_num,
      dir_of_tight u hu (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num)
        fun x hx => by linarith [h x hx]⟩
  · exact ⟨1, 1, -1, by norm_num, by norm_num, by norm_num,
      dir_of_tight u hu 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) 3 (by norm_num)
        fun x hx => by linarith [h x hx]⟩

/-! ### The polyhedron, the twist, and the hexagonal face -/

lemma poly : IsConvexPolyhedron Hs := by
  have hfin : Vs.Finite := by unfold Vs; exact Set.toFinite _
  refine ⟨hfin.toFinset, ?_, ⟨0, interior_maximal Us_sub isOpen_Us zero_mem_Us⟩⟩
  rw [Set.Finite.coe_toFinset]
  exact P_eq.symm

lemma twist_eq (cen : Set E3 → E3) (hcen : IsCentreRule cen) :
    twist cen (2 * Real.pi / 3) Hs = Hs := by
  unfold twist
  have h1 : (⋃ (u : E3) (_ : IsFaceNormal Hs u),
      rotAbout (cen (face Hs u)) u (2 * Real.pi / 3) '' face Hs u) =
      ⋃ (u : E3) (_ : IsFaceNormal Hs u), face Hs u := by
    apply Set.iUnion_congr; intro u
    apply Set.iUnion_congr; intro hu
    obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := classify u hu
    exact rot_face cen hcen poly a b c ha hb hc hu
  rw [h1]
  apply Set.Subset.antisymm
  · exact convexHull_min (Set.iUnion₂_subset fun u _ => fun x hx => hx.1) convex_Hs
  · exact Hs_sub.trans (convexHull_mono cover)

lemma tight2 (s t A B M : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (hA : A ≤ M)
    (hB : B ≤ M) (h : s * A + t * B = M) : A = M ∧ B = M := by
  have h1 : s * (M - A) + t * (M - B) = 0 := by linear_combination M * hst - h
  have n1 := mul_nonneg hs.le (sub_nonneg.2 hA)
  have n2 := mul_nonneg ht.le (sub_nonneg.2 hB)
  have z1 : s * (M - A) = 0 := by linarith
  have z2 : t * (M - B) = 0 := by linarith
  rcases mul_eq_zero.1 z1 with h | h
  · exact absurd h hs.ne'
  rcases mul_eq_zero.1 z2 with h' | h'
  · exact absurd h' ht.ne'
  exact ⟨by linarith, by linarith⟩

lemma ext_pt (F : Set E3) (p : E3) (hp : p ∈ F) (α β γ : E3 → ℝ)
    (hα : ∀ (s t : ℝ) (x y : E3), α (s • x + t • y) = s * α x + t * α y)
    (hβ : ∀ (s t : ℝ) (x y : E3), β (s • x + t • y) = s * β x + t * β y)
    (hγ : ∀ (s t : ℝ) (x y : E3), γ (s • x + t • y) = s * γ x + t * γ y)
    (bα : ∀ x ∈ F, α x ≤ α p) (bβ : ∀ x ∈ F, β x ≤ β p) (bγ : ∀ x ∈ F, γ x ≤ γ p)
    (det : ∀ x ∈ F, α x = α p → β x = β p → γ x = γ p → x = p) :
    p ∈ Set.extremePoints ℝ F := by
  rw [mem_extremePoints]
  refine ⟨hp, fun x1 hx1 x2 hx2 hseg => ?_⟩
  obtain ⟨s, t, hs, ht, hst, hE⟩ := hseg
  have tα := tight2 s t (α x1) (α x2) (α p) hs ht hst (bα x1 hx1) (bα x2 hx2)
    (by rw [← hα, hE])
  have tβ := tight2 s t (β x1) (β x2) (β p) hs ht hst (bβ x1 hx1) (bβ x2 hx2)
    (by rw [← hβ, hE])
  have tγ := tight2 s t (γ x1) (γ x2) (γ p) hs ht hst (bγ x1 hx1) (bγ x2 hx2)
    (by rw [← hγ, hE])
  exact ⟨det x1 hx1 tα.1 tβ.1 tγ.1, det x2 hx2 tα.2 tβ.2 tγ.2⟩

lemma pigeon {α : Type*} (a b c A B C D : α) (hA : A ∈ ({a, b, c} : Set α))
    (hB : B ∈ ({a, b, c} : Set α)) (hC : C ∈ ({a, b, c} : Set α))
    (hD : D ∈ ({a, b, c} : Set α)) (h1 : A ≠ B) (h2 : A ≠ C) (h3 : A ≠ D) (h4 : B ≠ C)
    (h5 : B ≠ D) (h6 : C ≠ D) : False := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB hC hD
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl <;> simp_all

lemma hex_mem (x : E3) (hx : x ∈ Hs) (h : x 0 + x 1 + x 2 = -3) :
    x ∈ face Hs (nrm (-1) (-1) (-1)) := by
  refine mem_face_of _ _ _ _ hx fun y hy => ?_
  rw [mem_Hs] at hy
  linarith [hy.2.1]

lemma hex_fn : IsFaceNormal Hs (nrm (-1) (-1) (-1)) := by
  refine fn_of (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (pt 1 (-1) (-3))
    (pt (-1) 1 (-3)) (pt 1 (-3) (-1)) (hex_mem _ (Vs_sub (by simp [Vs])) ?_)
    (hex_mem _ (Vs_sub (by simp [Vs])) ?_) (hex_mem _ (Vs_sub (by simp [Vs])) ?_) ?_
  all_goals simp only [pt0, pt1, pt2]; norm_num

lemma hex_sub (x : E3) (hx : x ∈ face Hs (nrm (-1) (-1) (-1))) :
    x ∈ Hs ∧ x 0 + x 1 + x 2 = -3 := by
  refine ⟨hx.1, ?_⟩
  have h := face_le hx (Vs_sub (show pt 1 (-1) (-3) ∈ Vs by simp [Vs]))
  simp only [pt0, pt1, pt2] at h
  have h2 := ((mem_Hs x).1 hx.1).2.1
  linarith

lemma not_delta : ¬ IsDeltahedron Hs := by
  intro hD
  obtain ⟨a, b, c, hF, -, -⟩ := hD _ hex_fn
  have hA : pt 1 (-1) (-3) ∈ face Hs (nrm (-1) (-1) (-1)) :=
    hex_mem _ (Vs_sub (by simp [Vs])) (by simp only [pt0, pt1, pt2]; norm_num)
  have hB : pt (-1) 1 (-3) ∈ face Hs (nrm (-1) (-1) (-1)) :=
    hex_mem _ (Vs_sub (by simp [Vs])) (by simp only [pt0, pt1, pt2]; norm_num)
  have hC : pt 1 (-3) (-1) ∈ face Hs (nrm (-1) (-1) (-1)) :=
    hex_mem _ (Vs_sub (by simp [Vs])) (by simp only [pt0, pt1, pt2]; norm_num)
  have hD' : pt (-1) (-3) 1 ∈ face Hs (nrm (-1) (-1) (-1)) :=
    hex_mem _ (Vs_sub (by simp [Vs])) (by simp only [pt0, pt1, pt2]; norm_num)
  have eA : pt 1 (-1) (-3) ∈ Set.extremePoints ℝ (face Hs (nrm (-1) (-1) (-1))) := by
    refine ext_pt _ _ hA (fun x => x 0 - x 1 - x 2) (fun x => -(-x 0 - x 1 + x 2))
      (fun x => -(x 0 + x 1 + x 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx e1 e2 e3
      simp only [pt0, pt1, pt2] at e1 e2 e3
      apply ext3 <;> simp only [pt0, pt1, pt2] <;> linarith
  have eB : pt (-1) 1 (-3) ∈ Set.extremePoints ℝ (face Hs (nrm (-1) (-1) (-1))) := by
    refine ext_pt _ _ hB (fun x => -x 0 + x 1 - x 2) (fun x => -(-x 0 - x 1 + x 2))
      (fun x => -(x 0 + x 1 + x 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx e1 e2 e3
      simp only [pt0, pt1, pt2] at e1 e2 e3
      apply ext3 <;> simp only [pt0, pt1, pt2] <;> linarith
  have eC : pt 1 (-3) (-1) ∈ Set.extremePoints ℝ (face Hs (nrm (-1) (-1) (-1))) := by
    refine ext_pt _ _ hC (fun x => x 0 - x 1 - x 2) (fun x => -(-x 0 + x 1 - x 2))
      (fun x => -(x 0 + x 1 + x 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx e1 e2 e3
      simp only [pt0, pt1, pt2] at e1 e2 e3
      apply ext3 <;> simp only [pt0, pt1, pt2] <;> linarith
  have eD : pt (-1) (-3) 1 ∈ Set.extremePoints ℝ (face Hs (nrm (-1) (-1) (-1))) := by
    refine ext_pt _ _ hD' (fun x => -x 0 - x 1 + x 2) (fun x => -(-x 0 + x 1 - x 2))
      (fun x => -(x 0 + x 1 + x 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro s t x y; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (mem_Hs x).1 hx.1
      simp only [pt0, pt1, pt2]; linarith
    · intro x hx e1 e2 e3
      simp only [pt0, pt1, pt2] at e1 e2 e3
      apply ext3 <;> simp only [pt0, pt1, pt2] <;> linarith
  rw [hF] at eA eB eC eD
  have ne : ∀ x y z x' y' z' : ℝ, (x ≠ x' ∨ y ≠ y') → pt x y z ≠ pt x' y' z' := by
    intro x y z x' y' z' h e
    have e0 := congrArg (fun p : E3 => p 0) e
    have e1 := congrArg (fun p : E3 => p 1) e
    simp only [pt0, pt1] at e0 e1
    rcases h with h | h
    · exact h e0
    · exact h e1
  exact pigeon a b c _ _ _ _ (extremePoints_convexHull_subset eA)
    (extremePoints_convexHull_subset eB) (extremePoints_convexHull_subset eC)
    (extremePoints_convexHull_subset eD) (ne _ _ _ _ _ _ (by norm_num))
    (ne _ _ _ _ _ _ (by norm_num)) (ne _ _ _ _ _ _ (by norm_num))
    (ne _ _ _ _ _ _ (by norm_num)) (ne _ _ _ _ _ _ (by norm_num))
    (ne _ _ _ _ _ _ (by norm_num))

end TT336522

theorem OMA.solution : type_of% @OMA.S_mo_336522.main := by
  refine ⟨TT336522.Hs, TT336522.poly, TT336522.not_delta, fun cen hcen => ⟨1, le_rfl, ?_⟩⟩
  rw [Function.iterate_one, TT336522.twist_eq cen hcen]
  refine ⟨1, one_pos, AffineIsometryEquiv.refl ℝ OMA.S_mo_336522.E3, ?_, ?_⟩
  · simp
  · simp
