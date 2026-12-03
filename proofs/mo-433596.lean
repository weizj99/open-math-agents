import OMAStatements.S_mo_433596

-- Problem: Is the associated algebra of a quadratic filtered algebra again quadratic
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_433596.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

/-!
Counterexample (the same generator map is the quadratic presentation and the filtration).
k = ℚ, A = ℚ[x,y,z]/(g1,g2,g3), f = the quotient map, where
  g1 = xz + 2xy + 2x + 2y^2 - 2y,  g2 = yz + 2x^2 + xy + 4y - 4,  g3 = z - xy.
The three quadrics meet in seven rational points; their leading forms share the zero (0,0,1).
Every degree-2 relation of the associated graded algebra vanishes at (0,0,1), but z^3 is a
degree-3 relation and does not.
-/

namespace MO433596
open MvPolynomial

abbrev S := MvPolynomial (Fin 3) ℚ

noncomputable def g1 : S := X 0 * X 2 + 2 * (X 0 * X 1) + 2 * X 0 + 2 * X 1 ^ 2 - 2 * X 1
noncomputable def g2 : S := X 1 * X 2 + 2 * X 0 ^ 2 + X 0 * X 1 + 4 * X 1 - 4
noncomputable def g3 : S := X 2 - X 0 * X 1
noncomputable def I : Ideal S := Ideal.span {g1, g2, g3}
abbrev A := S ⧸ I
noncomputable def f : S →ₐ[ℚ] A := Ideal.Quotient.mkₐ ℚ I

/-- The lower-degree representative of z^3. -/
noncomputable def qq : S :=
  16 * X 0 ^ 2 - 8 * (X 0 * X 2) + 16 * X 0 + 48 * X 1 + 20 * X 2 - 48

def px : Fin 7 → ℚ := ![-1, -2, -2, -3, 0, 2, 2]
def py : Fin 7 → ℚ := ![2, -1, 2, -2, 1, -1, -2]
def pz : Fin 7 → ℚ := ![-2, 2, -4, 6, 0, -2, -4]
def pt (j : Fin 7) : Fin 3 → ℚ := ![px j, py j, pz j]
def e3 : Fin 3 → ℚ := ![0, 0, 1]
def lam : Fin 7 → ℚ := ![-10, -5, 5, 2, 10, -5, 3]
def wv (x : Fin 3 → ℚ) : Fin 7 → ℚ :=
  ![x 0 / 2 + x 1 / 2 + x 2 / 4, 2 * x 0 / 3 - x 1 - x 2 / 3, -(2 * x 0 / 3) - x 2 / 6,
    -(x 0 / 2) + x 1 / 2 + x 2 / 4, 0, 0, 0]

noncomputable def Lam (w : Fin 7 → ℚ) (p : S) : ℚ := ∑ j, w j * eval (pt j) p
def G (w : Fin 7 → ℚ) (a b c : ℕ) : ℚ := ∑ j, w j * (px j ^ a * py j ^ b * pz j ^ c)

lemma f_zero_iff (p : S) : f p = 0 ↔ p ∈ I := by
  unfold f
  rw [Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem

lemma f_eq_iff (p q : S) : f p = f q ↔ p - q ∈ I := by
  rw [← f_zero_iff, map_sub, sub_eq_zero]

lemma eval_I (j : Fin 7) {p : S} (hp : p ∈ I) : eval (pt j) p = 0 := by
  have h : I ≤ RingHom.ker (eval (pt j)) := by
    unfold I
    rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hg with rfl | rfl | rfl <;>
      (fin_cases j <;> simp [g1, g2, g3, pt, px, py, pz] <;> norm_num)
  exact (RingHom.mem_ker).mp (h hp)

lemma eval_eq_of_f {p q : S} (h : f p = f q) (j : Fin 7) :
    eval (pt j) p = eval (pt j) q := by
  have := eval_I j ((f_eq_iff p q).mp h)
  rw [map_sub] at this
  linarith

lemma Lam_congr (w : Fin 7 → ℚ) {p q : S} (h : f p = f q) : Lam w p = Lam w q := by
  unfold Lam
  exact Finset.sum_congr rfl (fun j _ => by rw [eval_eq_of_f h j])

lemma Lam_eq (w : Fin 7 → ℚ) (p : S) :
    Lam w p = ∑ d ∈ p.support, coeff d p * G w (d 0) (d 1) (d 2) := by
  unfold Lam G
  simp_rw [eval_eq', Fin.prod_univ_three, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp [pt]
  ring

lemma deg3 (d : Fin 3 →₀ ℕ) : (d.sum fun _ e => e) = d 0 + d 1 + d 2 := by
  have h2 := Finsupp.degree_eq_sum d
  rw [Fin.sum_univ_three] at h2
  rw [← h2]
  rfl

lemma hom_deg {p : S} {n : ℕ} (hp : p.IsHomogeneous n) {d : Fin 3 →₀ ℕ}
    (hd : d ∈ p.support) : d 0 + d 1 + d 2 = n := by
  have h1 := hp.degree_eq_sum_deg_support hd
  rw [← deg3]
  exact h1.symm

lemma G_lam_low (a b c : ℕ) (h : a + b + c ≤ 1) : G lam a b c = 0 := by
  have ha : a ≤ 1 := by omega
  have hb : b ≤ 1 := by omega
  have hc : c ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | omega
    | (simp [G, lam, px, py, pz, Fin.sum_univ_succ]; done)
    | (simp [G, lam, px, py, pz, Fin.sum_univ_succ]; norm_num)

lemma G_lam_two (a b c : ℕ) (h : a + b + c = 2) :
    G lam a b c = 120 * ((0 : ℚ) ^ a * 0 ^ b * 1 ^ c) := by
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 2 := by omega
  have hc : c ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | omega
    | (simp [G, lam, px, py, pz, Fin.sum_univ_succ]; done)
    | (simp [G, lam, px, py, pz, Fin.sum_univ_succ]; norm_num)

lemma G_wv_one (x : Fin 3 → ℚ) (a b c : ℕ) (h : a + b + c = 1) :
    G (wv x) a b c = x 0 ^ a * x 1 ^ b * x 2 ^ c := by
  have ha : a ≤ 1 := by omega
  have hb : b ≤ 1 := by omega
  have hc : c ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first
    | omega
    | (simp [G, wv, px, py, pz, Fin.sum_univ_succ]; ring)

lemma sum_wv (x : Fin 3 → ℚ) : ∑ j, wv x j = 0 := by
  simp [wv, Fin.sum_univ_succ]
  ring

/-- Degree-1 relations are trivial. -/
lemma rel_one (p : S) (h : OMA.S_mo_433596.rel f 1 p) : p = 0 := by
  obtain ⟨hp, q, hq, hfq⟩ := h
  obtain ⟨c, hc⟩ : ∃ c : ℚ, q = C c := by
    rcases hq with rfl | hq
    · exact ⟨0, by simp⟩
    · exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  subst hc
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  have h1 : eval x p = Lam (wv x) p := by
    rw [Lam_eq, eval_eq']
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [G_wv_one x _ _ _ (hom_deg hp hd), Fin.prod_univ_three]
  have h2 : Lam (wv x) (C c) = 0 := by
    unfold Lam
    simp only [eval_C]
    rw [← Finset.sum_mul, sum_wv, zero_mul]
  rw [h1, Lam_congr _ hfq, h2]

/-- Degree-2 relations vanish at the point (0,0,1). -/
lemma rel_two (p : S) (h : OMA.S_mo_433596.rel f 2 p) : eval e3 p = 0 := by
  obtain ⟨hp, q, hq, hfq⟩ := h
  have h1 : Lam lam p = 120 * eval e3 p := by
    rw [Lam_eq, eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [G_lam_two _ _ _ (hom_deg hp hd), Fin.prod_univ_three]
    simp [e3]
    ring
  have h2 : Lam lam q = 0 := by
    rw [Lam_eq]
    refine Finset.sum_eq_zero (fun d hd => ?_)
    rcases hq with rfl | hq
    · simp at hd
    · have h3 := le_totalDegree hd
      rw [deg3] at h3
      rw [G_lam_low _ _ _ (by omega), mul_zero]
  rw [Lam_congr _ hfq, h2] at h1
  linarith

lemma td_add {a b : S} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

lemma td_sub {a b : S} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

lemma td_mul {a b : S} (ha : a.totalDegree ≤ 1) (hb : b.totalDegree ≤ 1) :
    (a * b).totalDegree ≤ 2 :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

lemma td_sq {a : S} (ha : a.totalDegree ≤ 1) : (a ^ 2).totalDegree ≤ 2 := by
  rw [pow_two]
  exact td_mul ha ha

lemma td_X (i : Fin 3) (n : ℕ) : (X i : S).totalDegree ≤ n + 1 :=
  (totalDegree_X i).le.trans (Nat.le_add_left 1 n)

lemma td_num (n k : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : S).totalDegree ≤ k := by
  rw [← map_ofNat (C : ℚ →+* S) n, totalDegree_C]
  exact Nat.zero_le k

lemma td_nummul (n : ℕ) [n.AtLeastTwo] {a : S} {k : ℕ} (ha : a.totalDegree ≤ k) :
    (OfNat.ofNat n * a).totalDegree ≤ k := by
  have h := (totalDegree_mul (OfNat.ofNat n : S) a).trans (Nat.add_le_add (td_num n 0) ha)
  simpa using h

lemma td_g1 : g1.totalDegree ≤ 2 := by
  unfold g1
  exact td_sub (td_add (td_add (td_add (td_mul (td_X _ 0) (td_X _ 0)) (td_nummul 2 (td_mul (td_X _ 0) (td_X _ 0))))
    (td_nummul 2 (td_X 0 1))) (td_nummul 2 (td_sq (td_X _ 0)))) (td_nummul 2 (td_X 1 1))

lemma td_g2 : g2.totalDegree ≤ 2 := by
  unfold g2
  exact td_sub (td_add (td_add (td_add (td_mul (td_X _ 0) (td_X _ 0)) (td_nummul 2 (td_sq (td_X _ 0))))
    (td_mul (td_X _ 0) (td_X _ 0))) (td_nummul 4 (td_X 1 1))) (td_num 4 2)

lemma td_g3 : g3.totalDegree ≤ 2 := by
  unfold g3
  exact td_sub (td_X 2 1) (td_mul (td_X _ 0) (td_X _ 0))

lemma td_qq : qq.totalDegree ≤ 2 := by
  unfold qq
  exact td_sub (td_add (td_add (td_add (td_sub (td_nummul 16 (td_sq (td_X _ 0)))
    (td_nummul 8 (td_mul (td_X _ 0) (td_X _ 0)))) (td_nummul 16 (td_X 0 1))) (td_nummul 48 (td_X 1 1)))
    (td_nummul 20 (td_X 2 1))) (td_num 48 2)

lemma g1_mem : g1 ∈ I := Ideal.subset_span (by simp)
lemma g2_mem : g2 ∈ I := Ideal.subset_span (by simp)
lemma g3_mem : g3 ∈ I := Ideal.subset_span (by simp)

lemma cube_mem : (X 2 : S) ^ 3 - qq ∈ I := by
  have h : (X 2 : S) ^ 3 - qq =
      (-2 * X 0 ^ 2 + 4 * X 0 - X 2 - 4) * g1
      + (X 0 * X 2 + 2 * X 0 + 2 * X 1 - 12) * g2
      + (-4 * X 0 ^ 2 - 4 * (X 0 * X 1) + X 0 * X 2 + 18 * X 0 + 10 * X 1 + X 2 ^ 2 - 20)
        * g3 := by
    unfold qq g1 g2 g3
    ring
  rw [h]
  exact I.add_mem (I.add_mem (I.mul_mem_left _ g1_mem) (I.mul_mem_left _ g2_mem))
    (I.mul_mem_left _ g3_mem)

lemma rel_three : OMA.S_mo_433596.rel f 3 ((X 2 : S) ^ 3) := by
  refine ⟨?_, qq, Or.inr (lt_of_le_of_lt td_qq (by decide)), (f_eq_iff _ _).mpr cube_mem⟩
  have h := (isHomogeneous_X ℚ (2 : Fin 3)).pow 3
  simpa using h

lemma f_surj : Function.Surjective f := Ideal.Quotient.mkₐ_surjective ℚ I

lemma f_quadratic : OMA.S_mo_433596.quadratic ℚ A := by
  refine ⟨Fin 3, f, f_surj, le_antisymm ?_ ?_⟩
  · intro p hp
    have hpI : p ∈ I := (f_zero_iff p).mp ((RingHom.mem_ker).mp hp)
    have hsub : I ≤ Ideal.span {p : S | f p = 0 ∧ p.totalDegree ≤ 2} := by
      unfold I
      rw [Ideal.span_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      apply Ideal.subset_span
      rcases hg with rfl | rfl | rfl
      · exact ⟨(f_zero_iff _).mpr g1_mem, td_g1⟩
      · exact ⟨(f_zero_iff _).mpr g2_mem, td_g2⟩
      · exact ⟨(f_zero_iff _).mpr g3_mem, td_g3⟩
    exact hsub hpI
  · rw [Ideal.span_le]
    intro p hp
    exact (RingHom.mem_ker).mpr hp.1

end MO433596

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433596.main) := by
  intro h
  have hmem := h ℚ MO433596.A (Fin 3) MO433596.f_quadratic MO433596.f MO433596.f_surj
    MO433596.rel_one 3 ((X 2 : MO433596.S) ^ 3) MO433596.rel_three
  have hle : Ideal.span {q : MO433596.S | OMA.S_mo_433596.rel MO433596.f 2 q}
      ≤ RingHom.ker (eval MO433596.e3) := by
    rw [Ideal.span_le]
    intro q hq
    exact (RingHom.mem_ker).mpr (MO433596.rel_two q hq)
  have h0 := (RingHom.mem_ker).mp (hle hmem)
  simp [MO433596.e3] at h0
