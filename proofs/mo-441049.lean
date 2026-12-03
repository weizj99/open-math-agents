import OMAStatements.S_mo_441049

-- Problem: A possible invariant associated to a compact group
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_441049.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo441049

open OMA.S_mo_441049 MeasureTheory Matrix MvPolynomial

/-! ### Part 1 -/

/-- An isometric involution of Euclidean space, different from the identity, that moves the
origin by less than `1`, moves some point of the unit ball by at least `1`. -/
theorem invol_far {n : ℕ} (T : Euclid n ≃ᵢ Euclid n) (hT2 : ∀ x, T (T x) = x)
    (hT : T ≠ 1) (h0 : dist (T 0) 0 < 1) :
    ∃ p : Euclid n, ‖p‖ ≤ 1 ∧ 1 ≤ dist (T p) p := by
  obtain ⟨y, hy⟩ : ∃ y, T y ≠ y := by
    by_contra hcon
    push_neg at hcon
    exact hT (IsometryEquiv.ext fun x => by simpa using hcon x)
  set A := T.toRealAffineIsometryEquiv with hA
  have hAT : ∀ x, A x = T x := fun x => by simp [hA]
  set v := y - T y with hv
  have hv0 : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hLv : A.linearIsometryEquiv v = -v := by
    have h := A.map_vsub y (T y)
    rw [hAT, hAT, hT2] at h
    simp only [vsub_eq_sub] at h
    rw [hv, h]
    abel
  set p := (‖v‖⁻¹) • v with hpdef
  have hp : ‖p‖ = 1 := by
    rw [hpdef, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)
  have hTp : T p = -p + T 0 := by
    have h := A.map_vadd (0 : Euclid n) p
    rw [hAT, hAT] at h
    simp only [vadd_eq_add, add_zero] at h
    rw [h, hpdef, map_smul, hLv, smul_neg]
  refine ⟨p, hp.le, ?_⟩
  rw [hTp, dist_eq_norm]
  have h1 : ‖T 0‖ < 1 := by simpa [dist_eq_norm] using h0
  have h2 : ‖(2 : ℝ) • p‖ ≤ ‖T 0‖ + ‖-p + T 0 - p‖ := by
    have h3 := norm_sub_le (T 0) (-p + T 0 - p)
    have e : T 0 - (-p + T 0 - p) = (2 : ℝ) • p := by
      rw [two_smul]
      abel
    rw [e] at h3
    exact h3
  rw [norm_smul, hp] at h2
  norm_num at h2
  linarith

theorem part1 : ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G], admitsAction G := by
  intro h
  have h1 := h (ℕ → ℤˣ)
  unfold admitsAction at h1
  obtain ⟨n, ρ, hinj, hcont, -⟩ := h1
  let g : ℕ → (ℕ → ℤˣ) := fun N => Pi.mulSingle N (-1)
  have hg : Filter.Tendsto g Filter.atTop (nhds 1) := by
    rw [tendsto_pi_nhds]
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_gt_atTop k] with N hN
    have hne : k ≠ N := ne_of_lt hN
    simp [g, Pi.mulSingle_eq_of_ne hne]
  have hev : ∀ᶠ a in nhds (1 : ℕ → ℤˣ),
      ∀ x ∈ Metric.closedBall (0 : Euclid n) 1, dist (ρ a x) x < 1 := by
    apply (isCompact_closedBall (0 : Euclid n) 1).eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun z : (ℕ → ℤˣ) × Euclid n => dist (ρ z.1 z.2) z.2) :=
      hcont.dist continuous_snd
    exact (hc.tendsto (1, x)).eventually
      (gt_mem_nhds (show dist (ρ (1, x).1 (1, x).2) (1, x).2 < 1 by simp))
  obtain ⟨N, hN⟩ := (hg.eventually hev).exists
  have hgN2 : g N * g N = 1 := by
    simp only [g]
    rw [← Pi.mulSingle_mul]
    simp
  have hgN1 : g N ≠ 1 := by
    intro hcon
    have h2 := congrFun hcon N
    simp only [g, Pi.mulSingle_eq_same, Pi.one_apply] at h2
    exact absurd h2 (by decide)
  have hρ2 : ρ (g N) * ρ (g N) = 1 := by rw [← map_mul, hgN2, map_one]
  have hT2 : ∀ x, ρ (g N) (ρ (g N) x) = x := by
    intro x
    have h2 := DFunLike.congr_fun hρ2 x
    simpa using h2
  have hT : ρ (g N) ≠ 1 := by
    intro hcon
    exact hgN1 (hinj (hcon.trans (map_one ρ).symm))
  have h0 : dist (ρ (g N) 0) 0 < 1 := hN 0 (by simp)
  obtain ⟨p, hp1, hp2⟩ := invol_far (ρ (g N)) hT2 hT h0
  have h3 := hN p (by simpa [Metric.mem_closedBall, dist_zero_right] using hp1)
  linarith

/-! ### Part 2 -/

theorem part2 (n : ℕ) : fullAverageZero n := by
  dsimp only [fullAverageZero]
  letI : MeasurableSpace (Matrix.orthogonalGroup (Fin n) ℝ) := borel _
  haveI : BorelSpace (Matrix.orthogonalGroup (Fin n) ℝ) := ⟨rfl⟩
  intro μ hμ _ x
  let m : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
  have h := integral_mul_left_eq_self (μ := μ)
    (fun g : Matrix.orthogonalGroup (Fin n) ℝ => x ⬝ᵥ ((g : Mat n) *ᵥ x)) m
  have h2 : ∀ g : Matrix.orthogonalGroup (Fin n) ℝ,
      x ⬝ᵥ (((m * g : Matrix.orthogonalGroup (Fin n) ℝ) : Mat n) *ᵥ x)
        = -(x ⬝ᵥ ((g : Mat n) *ᵥ x)) := by
    intro g
    simp [m, Matrix.neg_mulVec, dotProduct_neg]
  simp only [h2] at h
  rw [integral_neg] at h
  linarith

/-! ### Part 3 -/

theorem quad_one_mem (n : ℕ) : quad (1 : Mat n) ∈ finiteIdeal n := by
  classical
  apply Ideal.subset_span
  refine ⟨{1}, by simp, by simp, by simp, by simp⟩

theorem half_two (n : ℕ) : (C ((2 : ℝ)⁻¹) : Poly n) * 2 = 1 := by
  have hC2 : (C (2 : ℝ) : Poly n) = 2 := map_ofNat C 2
  rw [← hC2, ← C_mul]
  simp

theorem quad_invol_mem {n : ℕ} (R : Mat n) (hsym : Rᵀ = R) (hRR : R * R = 1) :
    quad R ∈ finiteIdeal n := by
  classical
  by_cases h1 : R = 1
  · rw [h1]
    exact quad_one_mem n
  · have hmem : C ((2 : ℝ)⁻¹) * (quad 1 + quad R) ∈ finiteIdeal n := by
      apply Ideal.subset_span
      refine ⟨{1, R}, by simp, ?_, ?_, ?_⟩
      · intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with hA | hA
        · rw [hA]; simp
        · rw [hA, hsym, hRR]
      · intro A hA B hB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB ⊢
        rcases hA with hA | hA <;> rcases hB with hB | hB <;> rw [hA, hB] <;> simp [hRR]
      · rw [Finset.card_pair (Ne.symm h1), Finset.sum_pair (Ne.symm h1)]
        norm_num
    have e : quad R = 2 * (C ((2 : ℝ)⁻¹) * (quad 1 + quad R)) - quad 1 := by
      linear_combination (-(quad 1 + quad R)) * half_two n
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hmem) (quad_one_mem n)

theorem refl_mem {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (h : c * ∑ a, u a * u a = 2) :
    C c * ((∑ a, C (u a) * X a) * (∑ a, C (u a) * X a)) ∈ finiteIdeal n := by
  set M : Mat n := Matrix.of (fun a b => c * (u a * u b)) with hM
  have hMM : M * M = M + M := by
    ext a b
    simp only [Matrix.mul_apply, hM, Matrix.of_apply, Matrix.add_apply]
    have h3 : ∀ x, c * (u a * u x) * (c * (u x * u b))
        = (c * (u a * u b)) * (c * (u x * u x)) := fun x => by ring
    simp only [h3]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h]
    ring
  have hMt : Mᵀ = M := by
    ext a b
    simp only [hM, Matrix.transpose_apply, Matrix.of_apply]
    ring
  have hsym : (1 - M)ᵀ = 1 - M := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hMt]
  have hRR : (1 - M) * (1 - M) = 1 := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hMM]
    abel
  have hq := quad_invol_mem (1 - M) hsym hRR
  have hquad : quad (1 : Mat n) - quad (1 - M)
      = C c * ((∑ a, C (u a) * X a) * (∑ a, C (u a) * X a)) := by
    unfold quad
    simp only [← Finset.sum_sub_distrib, ← sub_mul, ← C_sub, Matrix.sub_apply, sub_sub_cancel]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hM, Matrix.of_apply, C_mul]
    ring
  rw [← hquad]
  exact Ideal.sub_mem _ (quad_one_mem n) hq

theorem sum_single {n : ℕ} (k : Fin n) :
    (∑ a, C ((Pi.single k (1 : ℝ) : Fin n → ℝ) a) * X a : Poly n) = X k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

theorem sq_mem {n : ℕ} (k : Fin n) : (X k * X k : Poly n) ∈ finiteIdeal n := by
  have h := refl_mem (Pi.single k (1 : ℝ) : Fin n → ℝ) 2 (by
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp)
  rw [sum_single] at h
  have hC2 : (C (2 : ℝ) : Poly n) = 2 := map_ofNat C 2
  have e : (X k * X k : Poly n) = C ((2 : ℝ)⁻¹) * (C 2 * (X k * X k)) := by
    rw [hC2]
    linear_combination (-(X k * X k : Poly n)) * half_two n
  rw [e]
  exact Ideal.mul_mem_left _ _ h

theorem part3 (n : ℕ) :
    finiteIdeal n = Ideal.span {p | ∃ i j : Fin n, p = X i * X j} := by
  apply le_antisymm
  · unfold finiteIdeal
    rw [Ideal.span_le]
    rintro p ⟨s, -, -, -, rfl⟩
    apply Ideal.mul_mem_left
    apply Ideal.sum_mem
    intro A _
    unfold quad
    apply Ideal.sum_mem
    intro i _
    apply Ideal.sum_mem
    intro j _
    apply Ideal.mul_mem_left
    exact Ideal.subset_span ⟨i, j, rfl⟩
  · rw [Ideal.span_le]
    rintro p ⟨i, j, rfl⟩
    by_cases hij : i = j
    · subst hij
      exact sq_mem i
    · have hu : ∀ a, (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin n → ℝ) a
          * (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin n → ℝ) a
          = (if a = i then (1 : ℝ) else 0) + (if a = j then (1 : ℝ) else 0) := by
        intro a
        simp only [Pi.sub_apply, Pi.single_apply]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hij
        · norm_num
        · norm_num
        · norm_num
      have h := refl_mem (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin n → ℝ) 1 (by
        simp only [hu, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        norm_num)
      have hL : (∑ a, C ((Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : Fin n → ℝ) a) * X a
          : Poly n) = X i - X j := by
        simp only [Pi.sub_apply, C_sub, sub_mul, Finset.sum_sub_distrib, sum_single]
      rw [hL] at h
      have e : (X i * X j : Poly n) = C ((2 : ℝ)⁻¹) *
          (X i * X i + X j * X j - C 1 * ((X i - X j) * (X i - X j))) := by
        rw [C_1]
        linear_combination (-(X i * X j : Poly n)) * half_two n
      change (X i * X j : Poly n) ∈ finiteIdeal n
      rw [e]
      exact Ideal.mul_mem_left _ _
        (Ideal.sub_mem _ (Ideal.add_mem _ (sq_mem i) (sq_mem j)) h)

end Mo441049

theorem OMA.solution : type_of% @OMA.S_mo_441049.main :=
  ⟨Mo441049.part1, Mo441049.part2, Mo441049.part3⟩
