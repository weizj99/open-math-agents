import OMAStatements.S_mo_397393

-- Problem: Number of involutions in finite reductive groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_397393.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo397393

open Matrix

section general

variable {K : Type} [Field K]

theorem det_eq (A : SpecialLinearGroup (Fin 2) K) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.det_coe
  rwa [Matrix.det_fin_two] at h

theorem cube_entries (A : SpecialLinearGroup (Fin 2) K) (i j : Fin 2) :
    (A ^ 3) i j = ((A : Matrix (Fin 2) (Fin 2) K) * (A * A)) i j := by
  rw [pow_three]
  rfl

/-- If `A ^ 3 = 1` and `A ≠ 1` in `SL₂(K)` then `tr A = -1`. -/
theorem trace_of_cube (A : SpecialLinearGroup (Fin 2) K) (hA : A ^ 3 = 1) (hne : A ≠ 1) :
    A 0 0 + A 1 1 = -1 := by
  have hdet := det_eq A
  have e00 := cube_entries A 0 0
  have e01 := cube_entries A 0 1
  have e10 := cube_entries A 1 0
  have e11 := cube_entries A 1 1
  rw [hA] at e00 e01 e10 e11
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  have r00 : ((A 0 0 + A 1 1) ^ 2 - 1) * A 0 0 - (A 0 0 + A 1 1) = 1 := by
    linear_combination -e00 + (2 * A 0 0 + A 1 1) * hdet
  have r01 : ((A 0 0 + A 1 1) ^ 2 - 1) * A 0 1 = 0 := by
    linear_combination -e01 + A 0 1 * hdet
  have r10 : ((A 0 0 + A 1 1) ^ 2 - 1) * A 1 0 = 0 := by
    linear_combination -e10 + A 1 0 * hdet
  have r11 : ((A 0 0 + A 1 1) ^ 2 - 1) * A 1 1 - (A 0 0 + A 1 1) = 1 := by
    linear_combination -e11 + (2 * A 1 1 + A 0 0) * hdet
  by_contra ht
  have ht' : A 0 0 + A 1 1 + 1 ≠ 0 := fun h0 => ht (by linear_combination h0)
  have h2 : A 0 0 + A 1 1 = 2 := by
    have h : (A 0 0 + A 1 1 + 1) ^ 2 * (A 0 0 + A 1 1 - 2) = 0 := by
      linear_combination r00 + r11
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (pow_ne_zero 2 ht')
    · linear_combination h
  have h3 : (3 : K) ≠ 0 := fun h0 => ht' (by linear_combination h2 + h0)
  have ha : A 0 0 = 1 := by
    have h : (3 : K) * (A 0 0 - 1) = 0 := by
      linear_combination r00 - ((A 0 0 + A 1 1 + 2) * A 0 0 - 1) * h2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h h3
    · linear_combination h
  have hd : A 1 1 = 1 := by
    have h : (3 : K) * (A 1 1 - 1) = 0 := by
      linear_combination r11 - ((A 0 0 + A 1 1 + 2) * A 1 1 - 1) * h2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h h3
    · linear_combination h
  have hb : A 0 1 = 0 := by
    have h : (3 : K) * A 0 1 = 0 := by
      linear_combination r01 - (A 0 0 + A 1 1 + 2) * A 0 1 * h2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h h3
    · exact h
  have hc : A 1 0 = 0 := by
    have h : (3 : K) * A 1 0 = 0 := by
      linear_combination r10 - (A 0 0 + A 1 1 + 2) * A 1 0 * h2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h h3
    · exact h
  apply hne
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

/-- If `tr A = -1` in `SL₂(K)` then `A ^ 3 = 1`. -/
theorem cube_of_trace (A : SpecialLinearGroup (Fin 2) K) (htr : A 0 0 + A 1 1 = -1) :
    A ^ 3 = 1 := by
  have hdet := det_eq A
  ext i j
  rw [cube_entries]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination ((A 0 0 + A 1 1 - 1) * A 0 0 - 1) * htr - (2 * A 0 0 + A 1 1) * hdet
  · linear_combination (A 0 0 + A 1 1 - 1) * A 0 1 * htr - A 0 1 * hdet
  · linear_combination (A 0 0 + A 1 1 - 1) * A 1 0 * htr - A 1 0 * hdet
  · linear_combination ((A 0 0 + A 1 1 - 1) * A 1 1 - 1) * htr - (2 * A 1 1 + A 0 0) * hdet

/-- The trace `-1` matrix with first row `(a, b)`, `b ≠ 0`. -/
noncomputable def f (x : K × Kˣ) : SpecialLinearGroup (Fin 2) K :=
  ⟨!![x.1, (x.2 : K); -(x.1 ^ 2 + x.1 + 1) * ((x.2⁻¹ : Kˣ) : K), -1 - x.1], by
    rw [Matrix.det_fin_two_of]
    have h : (x.2 : K) * ((x.2⁻¹ : Kˣ) : K) = 1 := x.2.mul_inv
    linear_combination (x.1 ^ 2 + x.1 + 1) * h⟩

theorem f00 (x : K × Kˣ) : f x 0 0 = x.1 := rfl
theorem f01 (x : K × Kˣ) : f x 0 1 = (x.2 : K) := rfl
theorem f11 (x : K × Kˣ) : f x 1 1 = -1 - x.1 := rfl

theorem f_cube (x : K × Kˣ) : f x ^ 3 = 1 :=
  cube_of_trace (f x) (by rw [f00, f11]; ring)

theorem f_ne_one (x : K × Kˣ) : f x ≠ 1 := by
  intro h
  have h1 : f x 0 1 = (1 : SpecialLinearGroup (Fin 2) K) 0 1 := by rw [h]
  rw [f01] at h1
  simp at h1

theorem f_inj : Function.Injective (f (K := K)) := by
  intro x y h
  have h0 : f x 0 0 = f y 0 0 := by rw [h]
  have h1 : f x 0 1 = f y 0 1 := by rw [h]
  rw [f00, f00] at h0
  rw [f01, f01] at h1
  exact Prod.ext h0 (Units.ext h1)

theorem mem_range (A : SpecialLinearGroup (Fin 2) K) (hA : A ^ 3 = 1) (hne : A ≠ 1)
    (hb : A 0 1 ≠ 0) : A ∈ Set.range (f (K := K)) := by
  have hdet := det_eq A
  have htr := trace_of_cube A hA hne
  refine ⟨(A 0 0, Units.mk0 (A 0 1) hb), ?_⟩
  have hbc : -(A 0 0 ^ 2 + A 0 0 + 1) = A 1 0 * A 0 1 := by
    linear_combination hdet - A 0 0 * htr
  have h10 : -(A 0 0 ^ 2 + A 0 0 + 1) * (A 0 1)⁻¹ = A 1 0 := by
    rw [hbc, mul_assoc, mul_inv_cancel₀ hb, mul_one]
  have h11 : -1 - A 0 0 = A 1 1 := by linear_combination -htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h10 | exact h11

theorem root_of_zero (A : SpecialLinearGroup (Fin 2) K) (hA : A ^ 3 = 1) (hne : A ≠ 1)
    (hb : A 0 1 = 0) : A 0 0 ^ 2 + A 0 0 + 1 = 0 := by
  have hdet := det_eq A
  have htr := trace_of_cube A hA hne
  rw [hb] at hdet
  linear_combination -hdet + A 0 0 * htr



theorem ncard_range [Finite K] : (Set.range (f (K := K))).ncard = Nat.card K * (Nat.card K - 1) := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ f_inj, Set.ncard_univ, Nat.card_prod,
    Nat.card_units]

theorem count_noroot [Finite K] (hno : ∀ a : K, a ^ 2 + a + 1 ≠ 0) :
    Nat.card {A : SpecialLinearGroup (Fin 2) K // A ^ 3 = 1}
      = Nat.card K * (Nat.card K - 1) + 1 := by
  have hS : {A : SpecialLinearGroup (Fin 2) K | A ^ 3 = 1} = insert 1 (Set.range f) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · intro hA
      by_cases hne : A = 1
      · exact Or.inl hne
      · right
        by_cases hb : A 0 1 = 0
        · exact absurd (root_of_zero A hA hne hb) (hno _)
        · exact mem_range A hA hne hb
    · rintro (h | ⟨x, rfl⟩)
      · rw [h, one_pow]
      · exact f_cube x
  have h1 : Nat.card {A : SpecialLinearGroup (Fin 2) K // A ^ 3 = 1}
      = {A : SpecialLinearGroup (Fin 2) K | A ^ 3 = 1}.ncard :=
    rfl
  rw [h1, hS, Set.ncard_insert_of_notMem, ncard_range]
  rintro ⟨x, hx⟩
  exact f_ne_one x hx

theorem count_root [Finite K] (h3 : (3 : K) ≠ 0) (w : K) (hw : w ^ 2 + w + 1 = 0) :
    Nat.card K * (Nat.card K - 1) + 2
      ≤ Nat.card {A : SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} := by
  let D : SpecialLinearGroup (Fin 2) K :=
    ⟨!![w, 0; 0, -1 - w], by
      rw [Matrix.det_fin_two_of]
      linear_combination -hw⟩
  have hD00 : D 0 0 = w := rfl
  have hD01 : D 0 1 = 0 := rfl
  have hD11 : D 1 1 = -1 - w := rfl
  have hDc : D ^ 3 = 1 := cube_of_trace D (by rw [hD00, hD11]; ring)
  have hD1 : D ≠ 1 := by
    intro h
    have h0 : D 0 0 = (1 : SpecialLinearGroup (Fin 2) K) 0 0 := by rw [h]
    rw [hD00] at h0
    simp at h0
    apply h3
    rw [h0] at hw
    linear_combination hw
  have hDr : D ∉ Set.range (f (K := K)) := by
    rintro ⟨x, hx⟩
    have h0 : f x 0 1 = D 0 1 := by rw [hx]
    rw [f01, hD01] at h0
    exact x.2.ne_zero h0
  have h1r : (1 : SpecialLinearGroup (Fin 2) K) ∉ insert D (Set.range (f (K := K))) := by
    rintro (h | ⟨x, hx⟩)
    · exact hD1 h.symm
    · exact f_ne_one x hx
  have hsub : insert 1 (insert D (Set.range (f (K := K))))
      ⊆ {A : SpecialLinearGroup (Fin 2) K | A ^ 3 = 1} := by
    rintro A (h | h | ⟨x, rfl⟩)
    · rw [h]; exact one_pow 3
    · rw [h]; exact hDc
    · exact f_cube x
  have h1 : Nat.card {A : SpecialLinearGroup (Fin 2) K // A ^ 3 = 1}
      = {A : SpecialLinearGroup (Fin 2) K | A ^ 3 = 1}.ncard :=
    rfl
  rw [h1]
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem h1r, Set.ncard_insert_of_notMem hDr, ncard_range] at h2
  exact h2

end general

section zmod

variable (p : ℕ) [Fact p.Prime]

theorem three_ne_zero_zmod (hp : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_three).1 h')

theorem noroot_zmod (hp : p % 3 = 2) (a : ZMod p) : a ^ 2 + a + 1 ≠ 0 := by
  intro h
  have hp3 : p ≠ 3 := by rintro rfl; omega
  have h3 := three_ne_zero_zmod p hp3
  have hcube : a ^ 3 = 1 := by linear_combination (a - 1) * h
  have ha1 : a ≠ 1 := by
    rintro rfl
    apply h3
    linear_combination h
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hcube
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf a = 3 := orderOf_eq_prime hcube ha1
  have hdvd : orderOf a ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  rw [hord] at hdvd
  have hpos := (Fact.out : p.Prime).pos
  omega

theorem root_zmod (hp : p % 3 = 1) : ∃ w : ZMod p, w ^ 2 + w + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpos := (Fact.out : p.Prime).pos
  have hdvd : 3 ∣ Nat.card (ZMod p)ˣ := by
    rw [Nat.card_units, Nat.card_zmod]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 3 hdvd
  have hu3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by
    rintro rfl
    simp at hu
  have hv3 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have hv1 : (u : ZMod p) - 1 ≠ 0 := by
    intro h
    apply hu1
    apply Units.ext
    rw [Units.val_one]
    linear_combination h
  refine ⟨(u : ZMod p), ?_⟩
  have h : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
    linear_combination hv3
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hv1
  · exact h

end zmod

theorem unit_two : IsUnit (2 : ZMod 3) := ⟨⟨2, 2, by decide, by decide⟩, rfl⟩

theorem mod_of_cast (p r : ℕ) (hr : r < 3) (h : (p : ZMod 3) = (r : ZMod 3)) : p % 3 = r := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [h]
  exact Nat.mod_eq_of_lt hr

end Mo397393

open Mo397393 in
theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  rintro ⟨P, N, h⟩
  have key2 : ∀ p : ℕ, p.Prime → N < p → p % 3 = 2 →
      P.eval (p : ℝ) = (p : ℝ) ^ 2 - p + 1 := by
    intro p hp hN h3
    have := Fact.mk hp
    have hK := h (ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hN)
    rw [count_noroot (noroot_zmod p h3), Nat.card_zmod, ZMod.card] at hK
    rw [← hK]
    push_cast [Nat.cast_pred hp.pos]
    ring
  have key1 : ∀ p : ℕ, p.Prime → N < p → p % 3 = 1 →
      (p : ℝ) ^ 2 - p + 2 ≤ P.eval (p : ℝ) := by
    intro p hp hN h3
    have := Fact.mk hp
    have hK := h (ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hN)
    rw [ZMod.card] at hK
    rw [← hK]
    obtain ⟨w, hw⟩ := root_zmod p h3
    have hp3 : p ≠ 3 := by rintro rfl; omega
    have hc := count_root (three_ne_zero_zmod p hp3) w hw
    rw [Nat.card_zmod] at hc
    have hc' : ((p * (p - 1) + 2 : ℕ) : ℝ)
        ≤ (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} : ℝ) :=
      Nat.cast_le.2 hc
    push_cast [Nat.cast_pred hp.pos] at hc'
    linarith
  -- P = X^2 - X + 1
  have hP : P - (Polynomial.X ^ 2 - Polynomial.X + 1) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf := ((Nat.infinite_setOfPred_prime_and_eq_mod (q := 3) (a := 2) unit_two).sdiff
      (Set.finite_Iic N)).image (f := fun n : ℕ => (n : ℝ)) Nat.cast_injective.injOn
    refine hinf.mono ?_
    rintro _ ⟨p, ⟨⟨hp, hmod⟩, hN⟩, rfl⟩
    have hN' : N < p := not_le.1 hN
    have h3 : p % 3 = 2 := mod_of_cast p 2 (by norm_num) (by exact_mod_cast hmod)
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [key2 p hp hN' h3]
    ring
  have hP' : P = Polynomial.X ^ 2 - Polynomial.X + 1 := sub_eq_zero.1 hP
  have unit_one : IsUnit (1 : ZMod 3) := isUnit_one
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit_one N
  have h3 : p % 3 = 1 := mod_of_cast p 1 (by norm_num) (by exact_mod_cast hmod)
  have h1 := key1 p hp hpN h3
  rw [hP'] at h1
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h1
  linarith
