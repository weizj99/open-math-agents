import OMAStatements.S_mo_316975

-- Problem: Does $G$ act 2-transitively on its Bruhat-Tits building?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_316975.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

/-!
Refutation at `p = 2`, `K = ℚ_[2]`, `n = 3`: `X = X' = O^3`, `Y = box (1,1,8)`,
`Y' = box (1,8,8)`. Same types, same scalar distance, different Weyl-chamber-valued
distance, so no element of `SL_3` carries the first pair to the second.
-/

namespace Mo316975

open OMA.S_mo_316975

theorem mem_box (c v : Fin 3 → ℚ_[2]) :
    v ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c ↔
      ∃ x : Fin 3 → ℚ_[2], (∀ i, ‖x i‖ ≤ 1) ∧ ∀ j, v j = x j * c j := by
  unfold box
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, fun j => ?_⟩
    simp [Finset.sum_apply, Pi.single_apply]
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    funext j
    rw [h j]
    simp [Finset.sum_apply, Pi.single_apply]

theorem single_mem (c : Fin 3 → ℚ_[2]) (j : Fin 3) (hc : c j = 1) :
    (Pi.single j 1 : Fin 3 → ℚ_[2]) ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c := by
  rw [mem_box]
  refine ⟨Pi.single j 1, fun i => ?_, fun k => ?_⟩
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · by_cases h : k = j
    · subst h
      simp [hc]
    · simp [Pi.single_eq_of_ne h]

theorem box_le (c v : Fin 3 → ℚ_[2]) (hc : ∀ i, ‖c i‖ ≤ 1)
    (hv : v ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c) : ∀ i, ‖v i‖ ≤ 1 := by
  rw [mem_box] at hv
  obtain ⟨x, hx, hxv⟩ := hv
  intro i
  rw [hxv i, norm_mul]
  exact mul_le_one₀ (hx i) (norm_nonneg _) (hc i)

theorem col_of_mem (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) (s : ℚ_[2]) (c c' : Fin 3 → ℚ_[2])
    (j : Fin 3) (hj : (Pi.single j 1 : Fin 3 → ℚ_[2]) ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c')
    (h : g.mulVec '' box (Pi.basisFun ℚ_[2] (Fin 3)) c' =
      (fun v => s • v) '' box (Pi.basisFun ℚ_[2] (Fin 3)) c) :
    ∀ i, ∃ t : ℚ_[2], ‖t‖ ≤ 1 ∧ g i j = s * (t * c i) := by
  have hm : g.mulVec (Pi.single j 1) ∈
      (fun v => s • v) '' box (Pi.basisFun ℚ_[2] (Fin 3)) c := by
    rw [← h]
    exact Set.mem_image_of_mem _ hj
  obtain ⟨w, hw, hwe⟩ := hm
  rw [mem_box] at hw
  obtain ⟨x, hx, hxw⟩ := hw
  intro i
  refine ⟨x i, hx i, ?_⟩
  have h1 := congrFun hwe i
  rw [← hxw i]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1.symm

theorem preimage_of_mem (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) (s : ℚ_[2]) (c c' v : Fin 3 → ℚ_[2])
    (hv : v ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c)
    (h : g.mulVec '' box (Pi.basisFun ℚ_[2] (Fin 3)) c' =
      (fun v => s • v) '' box (Pi.basisFun ℚ_[2] (Fin 3)) c) :
    ∃ y, y ∈ box (Pi.basisFun ℚ_[2] (Fin 3)) c' ∧ g.mulVec y = s • v := by
  have hm : s • v ∈ (fun v => s • v) '' box (Pi.basisFun ℚ_[2] (Fin 3)) c := ⟨v, hv, rfl⟩
  rw [← h] at hm
  obtain ⟨y, hy, hye⟩ := hm
  exact ⟨y, hy, hye⟩

theorem nsix (B : ℝ) (t1 t2 t3 t4 t5 t6 : ℚ_[2]) (h1 : ‖t1‖ ≤ B) (h2 : ‖t2‖ ≤ B)
    (h3 : ‖t3‖ ≤ B) (h4 : ‖t4‖ ≤ B) (h5 : ‖t5‖ ≤ B) (h6 : ‖t6‖ ≤ B) :
    ‖t1 - t2 - t3 + t4 + t5 - t6‖ ≤ B := by
  have add : ∀ x y : ℚ_[2], ‖x‖ ≤ B → ‖y‖ ≤ B → ‖x + y‖ ≤ B := fun x y hx hy =>
    (Padic.nonarchimedean x y).trans (max_le hx hy)
  have sub : ∀ x y : ℚ_[2], ‖x‖ ≤ B → ‖y‖ ≤ B → ‖x - y‖ ≤ B := fun x y hx hy => by
    rw [sub_eq_add_neg]
    exact add _ _ hx (by rwa [norm_neg])
  exact sub _ _ (add _ _ (add _ _ (sub _ _ (sub _ _ h1 h2) h3) h4) h5) h6

theorem prod3 (x y z : ℚ_[2]) (a b c : ℝ) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hz : ‖z‖ ≤ c) :
    ‖x * y * z‖ ≤ a * b * c := by
  have ha := (norm_nonneg x).trans hx
  have hb := (norm_nonneg y).trans hy
  rw [norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul hx hy (norm_nonneg _) ha) hz (norm_nonneg _) (mul_nonneg ha hb)

/-- A `3 × 3` matrix with entries of norm `≤ 1` whose lower-left `2 × 2` block has entries
of norm `≤ d` has determinant of norm `≤ d`. -/
theorem det_bound (A : Matrix (Fin 3) (Fin 3) ℚ_[2]) (d : ℝ) (h : ∀ i j, ‖A i j‖ ≤ 1)
    (h10 : ‖A 1 0‖ ≤ d) (h11 : ‖A 1 1‖ ≤ d) (h20 : ‖A 2 0‖ ≤ d) (h21 : ‖A 2 1‖ ≤ d) :
    ‖A.det‖ ≤ d := by
  rw [Matrix.det_fin_three]
  apply nsix
  · simpa using prod3 _ _ _ _ _ _ (h 0 0) h11 (h 2 2)
  · simpa using prod3 _ _ _ _ _ _ (h 0 0) (h 1 2) h21
  · simpa using prod3 _ _ _ _ _ _ (h 0 1) h10 (h 2 2)
  · simpa using prod3 _ _ _ _ _ _ (h 0 1) (h 1 2) h20
  · simpa using prod3 _ _ _ _ _ _ (h 0 2) h10 (h 2 1)
  · simpa using prod3 _ _ _ _ _ _ (h 0 2) h11 (h 2 0)

theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  have h := Padic.norm_p (p := 2)
  simpa using h

theorem norm_eight : ‖(8 : ℚ_[2])‖ = 1 / 8 := by
  have h : (8 : ℚ_[2]) = 2 ^ 3 := by norm_num
  rw [h, norm_pow, norm_two]
  norm_num

theorem key (g : Matrix (Fin 3) (Fin 3) ℚ_[2]) (hdet : g.det = 1) (a b : ℚ_[2])
    (hX : g.mulVec '' box (Pi.basisFun ℚ_[2] (Fin 3)) 1 =
      (fun v => a • v) '' box (Pi.basisFun ℚ_[2] (Fin 3)) 1)
    (hY : g.mulVec '' box (Pi.basisFun ℚ_[2] (Fin 3)) ![1, 1, 8] =
      (fun v => b • v) '' box (Pi.basisFun ℚ_[2] (Fin 3)) ![1, 8, 8]) : False := by
  have hone : ∀ i : Fin 3, ‖(1 : Fin 3 → ℚ_[2]) i‖ ≤ 1 := fun i => by simp
  have hcY : ∀ i : Fin 3, ‖(![1, 1, 8] : Fin 3 → ℚ_[2]) i‖ ≤ 1 := by
    intro i
    fin_cases i
    · simp
    · simp
    · change ‖(8 : ℚ_[2])‖ ≤ 1
      rw [norm_eight]
      norm_num
  -- `‖a‖ ≤ 1`
  have ha : ‖a‖ ≤ 1 := by
    choose M' hMmem hMeq using fun j : Fin 3 =>
      preimage_of_mem g a 1 1 (Pi.single j 1) (single_mem 1 j rfl) hX
    have hmul : g * Matrix.of (fun i j => M' j i) = a • (1 : Matrix (Fin 3) (Fin 3) ℚ_[2]) := by
      ext i j
      have t2 : ∑ k, g i k * M' j k = (a • (Pi.single j 1 : Fin 3 → ℚ_[2])) i :=
        congrFun (hMeq j) i
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply]
      rw [t2]
      simp [Matrix.one_apply, Pi.single_apply]
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet, one_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
    have hM1 : ‖(Matrix.of (fun i j => M' j i) : Matrix (Fin 3) (Fin 3) ℚ_[2]).det‖ ≤ 1 :=
      det_bound _ 1 (fun i j => box_le 1 _ hone (hMmem j) i)
        (box_le 1 _ hone (hMmem 0) 1) (box_le 1 _ hone (hMmem 1) 1)
        (box_le 1 _ hone (hMmem 0) 2) (box_le 1 _ hone (hMmem 1) 2)
    rw [hd, norm_pow] at hM1
    simp only [Fintype.card_fin] at hM1
    by_contra hcon
    have := one_lt_pow₀ (lt_of_not_ge hcon) (n := 3) (by norm_num)
    linarith
  -- all entries of `g` are integral
  have h1 : ∀ i j, ‖g i j‖ ≤ 1 := by
    intro i j
    obtain ⟨t, ht, he⟩ := col_of_mem g a 1 1 j (single_mem 1 j rfl) hX i
    rw [he, norm_mul, norm_mul]
    simp only [Pi.one_apply, norm_one, mul_one]
    exact mul_le_one₀ ha (norm_nonneg _) ht
  -- `‖b‖ ≤ 1`
  have hb : ‖b‖ ≤ 1 := by
    obtain ⟨y, hy, hye⟩ := preimage_of_mem g b ![1, 8, 8] ![1, 1, 8] (Pi.single 0 1)
      (single_mem _ 0 rfl) hY
    have hy1 := box_le _ y hcY hy
    have t2 : ∑ k, g 0 k * y k = (b • (Pi.single 0 1 : Fin 3 → ℚ_[2])) 0 := congrFun hye 0
    rw [Fin.sum_univ_three] at t2
    have t3 : b = g 0 0 * y 0 + g 0 1 * y 1 + g 0 2 * y 2 := by
      rw [t2]
      simp
    have hterm : ∀ k, ‖g 0 k * y k‖ ≤ 1 := fun k => by
      rw [norm_mul]
      exact mul_le_one₀ (h1 0 k) (norm_nonneg _) (hy1 k)
    rw [t3]
    exact (Padic.nonarchimedean _ _).trans
      (max_le ((Padic.nonarchimedean _ _).trans (max_le (hterm 0) (hterm 1))) (hterm 2))
  -- the lower-left block is divisible by 8
  have hsmall : ∀ (i j : Fin 3) (c8 : (![1, 8, 8] : Fin 3 → ℚ_[2]) i = 8)
      (c1 : (![1, 1, 8] : Fin 3 → ℚ_[2]) j = 1), ‖g i j‖ ≤ 1 / 8 := by
    intro i j c8 c1
    obtain ⟨t, ht, he⟩ := col_of_mem g b ![1, 8, 8] ![1, 1, 8] j (single_mem _ j c1) hY i
    rw [he, c8, norm_mul, norm_mul, norm_eight]
    have := mul_le_one₀ hb (norm_nonneg t) ht
    nlinarith [norm_nonneg b, norm_nonneg t]
  have hfin := det_bound g (1 / 8) h1 (hsmall 1 0 rfl rfl) (hsmall 1 1 rfl rfl)
    (hsmall 2 0 rfl rfl) (hsmall 2 1 rfl rfl)
  rw [hdet, norm_one] at hfin
  norm_num at hfin

theorem c1_ne : ∀ i : Fin 3, (![1, 1, 8] : Fin 3 → ℚ_[2]) i ≠ 0 := by
  intro i
  fin_cases i <;> simp

theorem c2_ne : ∀ i : Fin 3, (![1, 8, 8] : Fin 3 → ℚ_[2]) i ≠ 0 := by
  intro i
  fin_cases i <;> simp

end Mo316975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316975.main) := by
  intro h
  have hXY : OMA.S_mo_316975.SameType (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) 1)
      (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) ![1, 1, 8]) := by
    refine ⟨Pi.basisFun ℚ_[2] (Fin 3), ![1, 1, 8], Mo316975.c1_ne, rfl, rfl, 2, by norm_num, ?_⟩
    rw [← norm_pow, Fin.prod_univ_three]
    change ‖(1 : ℚ_[2]) * 1 * 8‖ = ‖(2 : ℚ_[2]) ^ 3‖
    norm_num
  have hXX : OMA.S_mo_316975.SameType (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) 1)
      (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) 1) := by
    refine ⟨Pi.basisFun ℚ_[2] (Fin 3), 1, fun i => by simp, rfl, rfl, 1, one_ne_zero, ?_⟩
    simp
  have hXY' : OMA.S_mo_316975.SameType (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) 1)
      (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) ![1, 8, 8]) := by
    refine ⟨Pi.basisFun ℚ_[2] (Fin 3), ![1, 8, 8], Mo316975.c2_ne, rfl, rfl, 4, by norm_num, ?_⟩
    rw [← norm_pow, Fin.prod_univ_three]
    change ‖(1 : ℚ_[2]) * 8 * 8‖ = ‖(4 : ℚ_[2]) ^ 3‖
    norm_num
  have hD : ∃ r : ℝ,
      OMA.S_mo_316975.SqDist (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) 1)
        (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) ![1, 1, 8]) r ∧
      OMA.S_mo_316975.SqDist (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) 1)
        (OMA.S_mo_316975.box (Pi.basisFun ℚ_[2] (Fin 3)) ![1, 8, 8]) r := by
    refine ⟨_, ⟨Pi.basisFun ℚ_[2] (Fin 3), ![1, 1, 8], Mo316975.c1_ne, rfl, rfl, rfl⟩,
      ⟨Pi.basisFun ℚ_[2] (Fin 3), ![1, 8, 8], Mo316975.c2_ne, rfl, rfl, ?_⟩⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, norm_one, Real.log_one]
    ring
  obtain ⟨g, a, b, -, -, hX, hY⟩ := h 2 ℚ_[2] 3 (by norm_num) _ _ _ _ hXY hXX hXY' hD
  exact Mo316975.key g.1 g.2 a b hX hY
