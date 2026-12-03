import OMAStatements.S_mo_342016

-- Problem: Algorithm to check a conjectural value for the rank of a large matrix
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_342016.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo342016

open Matrix OMA.S_mo_342016

lemma completion_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m k : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (d : Fin m → R) (U : Matrix (Fin n) (Fin k) R) :
    (completion A d U).map f = completion (A.map f) (fun i => f (d i)) (U.map f) := by
  simp [completion, Matrix.map_add, Matrix.map_mul, Matrix.transpose_map,
    Matrix.diagonal_map (map_zero f)]

lemma det_map' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (M.map f).det = f M.det :=
  (RingHom.map_det f M).symm

lemma rank_add_le' {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℚ) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  have hle : LinearMap.range (X + Y).mulVecLin ≤
      LinearMap.range X.mulVecLin ⊔ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma dot_gram {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℚ) (v : Fin n → ℚ) :
    v ⬝ᵥ (X *ᵥ (X.transpose *ᵥ v)) = (X.transpose *ᵥ v) ⬝ᵥ (X.transpose *ᵥ v) := by
  rw [mulVec_transpose]
  exact dotProduct_mulVec v X _

/-- A nonsingular completion forces `r ≤ rank A`. -/
lemma rank_ge {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (hr : r ≤ n)
    (U : Matrix (Fin n) (Fin (n - r)) ℤ) (d : Fin m → ℤ)
    (h : (completion A d U).det ≠ 0) :
    r ≤ (A.map (Int.castRingHom ℚ)).rank := by
  have hdet : ((completion A d U).map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [det_map']
    simpa using h
  have hunit : IsUnit ((completion A d U).map (Int.castRingHom ℚ)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact hdet.isUnit
  have hrank : ((completion A d U).map (Int.castRingHom ℚ)).rank = n := by
    simpa using Matrix.rank_of_isUnit _ hunit
  rw [completion_map] at hrank
  unfold completion at hrank
  have h1 := rank_add_le'
    (A.map (Int.castRingHom ℚ) * diagonal (fun i => (Int.castRingHom ℚ) (d i)) *
      (A.map (Int.castRingHom ℚ)).transpose)
    (U.map (Int.castRingHom ℚ) * (U.map (Int.castRingHom ℚ)).transpose)
  have h2 : (A.map (Int.castRingHom ℚ) * diagonal (fun i => (Int.castRingHom ℚ) (d i)) *
      (A.map (Int.castRingHom ℚ)).transpose).rank ≤ (A.map (Int.castRingHom ℚ)).rank := by
    rw [Matrix.mul_assoc]
    exact Matrix.rank_mul_le_left _ _
  have h3 : (U.map (Int.castRingHom ℚ) * (U.map (Int.castRingHom ℚ)).transpose).rank
      ≤ n - r :=
    (Matrix.rank_mul_le_left _ _).trans
      (by simpa using Matrix.rank_le_width (U.map (Int.castRingHom ℚ)))
  omega

lemma dot_self_nonneg {k : ℕ} (w : Fin k → ℚ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))

lemma dot_self_eq_zero {k : ℕ} (w : Fin k → ℚ) (h : w ⬝ᵥ w = 0) : w = 0 := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (w i))).1 h i
    (Finset.mem_univ i)
  simpa using this

lemma clear_den {ι : Type*} [Fintype ι] (g : ι → ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = (N : ℚ) * g i := by
  classical
  refine ⟨∏ i, (g i).den, Finset.prod_ne_zero_iff.2 (fun i _ => (g i).den_nz), ?_⟩
  intro i
  obtain ⟨k, hk⟩ : (g i).den ∣ ∏ i, (g i).den :=
    Finset.dvd_prod_of_mem (fun i => (g i).den) (Finset.mem_univ i)
  refine ⟨(k : ℤ) * (g i).num, ?_⟩
  have h := Rat.mul_den_eq_num (g i)
  rw [hk]
  push_cast
  rw [← h]
  ring

/-- If `rank A = r`, some integer `U` makes `A Aᵀ + U Uᵀ` nonsingular. -/
lemma exists_U {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (hrank : (A.map (Int.castRingHom ℚ)).rank = r) :
    ∃ U : Matrix (Fin n) (Fin (n - r)) ℤ,
      (completion A (fun _ => 1) U).det ≠ 0 := by
  classical
  have hfin : Module.finrank ℚ
      (LinearMap.ker ((A.map (Int.castRingHom ℚ)).transpose.mulVecLin)) = n - r := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      ((A.map (Int.castRingHom ℚ)).transpose.mulVecLin)
    have h2 : Module.finrank ℚ
        (LinearMap.range ((A.map (Int.castRingHom ℚ)).transpose.mulVecLin)) = r := by
      have h3 : ((A.map (Int.castRingHom ℚ)).transpose).rank = r := by
        rw [Matrix.rank_transpose]; exact hrank
      exact h3
    rw [h2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    omega
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin (n - r)) ℚ
      (LinearMap.ker ((A.map (Int.castRingHom ℚ)).transpose.mulVecLin))) :=
    ⟨Module.finBasisOfFinrankEq ℚ _ hfin⟩
  obtain ⟨N, hN0, hint⟩ := clear_den
    (fun q : Fin n × Fin (n - r) => ((b q.2 : _) : Fin n → ℚ) q.1)
  choose U0 hU0 using hint
  refine ⟨Matrix.of (fun i j => U0 (i, j)), ?_⟩
  intro hdet
  have hdetQ : ((completion A (fun _ => 1) (Matrix.of (fun i j => U0 (i, j)))).map
      (Int.castRingHom ℚ)).det = 0 := by
    rw [det_map', hdet]; simp
  rw [completion_map] at hdetQ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetQ
  generalize hAQ : A.map (Int.castRingHom ℚ) = AQ at *
  generalize hUQ : (Matrix.of (fun i j => U0 (i, j))).map (Int.castRingHom ℚ) = UQ at *
  have hv' : AQ *ᵥ (AQ.transpose *ᵥ v) + UQ *ᵥ (UQ.transpose *ᵥ v) = 0 := by
    rw [← hv]
    simp [completion, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have key : (AQ.transpose *ᵥ v) ⬝ᵥ (AQ.transpose *ᵥ v)
      + (UQ.transpose *ᵥ v) ⬝ᵥ (UQ.transpose *ᵥ v) = 0 := by
    have h : v ⬝ᵥ (AQ *ᵥ (AQ.transpose *ᵥ v) + UQ *ᵥ (UQ.transpose *ᵥ v)) = v ⬝ᵥ 0 := by
      rw [hv']
    rw [dotProduct_add, dotProduct_zero, dot_gram, dot_gram] at h
    exact h
  have n1 := dot_self_nonneg (AQ.transpose *ᵥ v)
  have n2 := dot_self_nonneg (UQ.transpose *ᵥ v)
  have hA : AQ.transpose *ᵥ v = 0 := dot_self_eq_zero _ (by linarith)
  have hU : UQ.transpose *ᵥ v = 0 := dot_self_eq_zero _ (by linarith)
  have hvK : v ∈ LinearMap.ker (AQ.transpose.mulVecLin) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hA
  have hb : ∀ j, ((b j : _) : Fin n → ℚ) ⬝ᵥ v = 0 := by
    intro j
    have h := congrFun hU j
    rw [← hUQ] at h
    simp only [mulVec, dotProduct, transpose_apply, map_apply, of_apply, Pi.zero_apply] at h
    have h2 : (N : ℚ) * ∑ i, ((b j : _) : Fin n → ℚ) i * v i = 0 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h3 := hU0 (i, j)
      simp only [eq_intCast]
      rw [h3]
      ring
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hN0
    exact (mul_eq_zero.1 h2).resolve_left hN
  have hrep := b.sum_repr ⟨v, hvK⟩
  have hv2 : v = ∑ j, (b.repr ⟨v, hvK⟩ j) • ((b j : _) : Fin n → ℚ) := by
    have h := congrArg Subtype.val hrep
    have h' := Submodule.coe_sum (LinearMap.ker (AQ.transpose.mulVecLin))
      (fun j => b.repr ⟨v, hvK⟩ j • b j) Finset.univ
    simp only [Submodule.coe_smul] at h'
    exact h.symm.trans h'
  have gen : ∀ w : Fin n → ℚ,
      w = ∑ j, (b.repr ⟨v, hvK⟩ j) • ((b j : _) : Fin n → ℚ) → w ⬝ᵥ v = 0 := by
    rintro w rfl
    simp [sum_dotProduct, smul_dotProduct, hb]
  exact hv0 (dot_self_eq_zero v (gen v hv2))

/-- Krylov factorization of the shifted Hankel matrix. -/
lemma hankel_factor {K : Type*} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (u v : Fin n → K) :
    shiftedHankel B u v =
      (Matrix.of fun (i : Fin n) (a : Fin n) => (u ᵥ* B ^ (i : ℕ)) a) * B *
      (Matrix.of fun (a : Fin n) (j : Fin n) => (B ^ (j : ℕ) *ᵥ v) a) := by
  ext i j
  have hpow : B ^ ((i : ℕ) + (j : ℕ) + 1) = B ^ (i : ℕ) * B * B ^ (j : ℕ) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have h1 : ((Matrix.of fun (i : Fin n) (a : Fin n) => (u ᵥ* B ^ (i : ℕ)) a) * B *
      (Matrix.of fun (a : Fin n) (j : Fin n) => (B ^ (j : ℕ) *ᵥ v) a)) i j
      = ((u ᵥ* B ^ (i : ℕ)) ᵥ* B) ⬝ᵥ (B ^ (j : ℕ) *ᵥ v) := rfl
  rw [h1, vecMul_vecMul, ← dotProduct_mulVec, mulVec_mulVec, ← hpow]
  rfl

end Mo342016

open Matrix OMA.S_mo_342016 in
theorem OMA.solution : type_of% @OMA.S_mo_342016.main := by
  intro n m r A hr hrank
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hA
    obtain ⟨U, hU⟩ := Mo342016.exists_U A hA
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes
      ((completion A (fun _ => 1) U).det.natAbs + 1)
    refine ⟨U, fun _ => 1, p, hprime, ?_⟩
    intro hz
    rw [CharP.intCast_eq_zero_iff (ZMod p) p, Int.natCast_dvd] at hz
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hU) hz
    omega
  · rintro ⟨U, d, p, _, hne⟩
    have hdet : (completion A d U).det ≠ 0 := by
      intro h0; apply hne; rw [h0]; simp
    exact le_antisymm hrank (Mo342016.rank_ge A hr U d hdet)
  · intro U d p _ T u v hH
    rw [Mo342016.hankel_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at hH
    have hC : ((completion A d U).map (Int.castRingHom (ZMod p))).det ≠ 0 := by
      intro h0; apply hH; rw [h0]; simp
    have hdet : (completion A d U).det ≠ 0 := by
      intro h0; apply hC; rw [Mo342016.det_map', h0]; simp
    exact le_antisymm hrank (Mo342016.rank_ge A hr U d hdet)
