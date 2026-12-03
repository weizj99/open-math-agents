import OMAStatements.S_mo_30976

-- Problem: Condition number for Ellipsoid method matrix
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_30976.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO30976

open Matrix OMA.S_mo_30976

variable {n : ℕ}

/-- The scaling constant `n² / (n² - 1)`. -/
noncomputable def cc (n : ℕ) : ℝ := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)

/-- The contraction ratio `(n - 1) / (n + 1)`. -/
noncomputable def rr (n : ℕ) : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)

lemma cc_pos (hn : 2 ≤ n) : 0 < cc n := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold cc
  apply div_pos (by positivity)
  nlinarith

lemma rr_pos (hn : 2 ≤ n) : 0 < rr n := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold rr
  apply div_pos <;> linarith

lemma dot_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  simp only [dotProduct]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

lemma dot_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _)

/-- A real number is in the spectrum of a matrix iff it has an eigenvector. -/
lemma mem_spec_iff (S : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ S ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ S *ᵥ v = μ • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have key : ∀ v : Fin n → ℝ,
      (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) μ - S) *ᵥ v = μ • v - S *ᵥ v := by
    intro v
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [key, sub_eq_zero] at h
    exact ⟨v, hv, h.symm⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, by rw [key, h, sub_self]⟩

lemma herm_of_transpose {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) : S.IsHermitian := by
  show Sᴴ = S
  rw [conjTranspose_eq_transpose_of_trivial, hS]

lemma spec_nonempty (hn : 0 < n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    (spectrum ℝ S).Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [hS.spectrum_real_eq_range_eigenvalues]
  exact Set.range_nonempty _

/-- Rayleigh upper bound from a bound on the spectrum. -/
lemma rayleigh_upper {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {M : ℝ}
    (hM : ∀ μ ∈ spectrum ℝ S, μ ≤ M) (x : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ x) ≤ M * (x ⬝ᵥ x) := by
  have hB : (M • (1 : Matrix (Fin n) (Fin n) ℝ) - S).IsHermitian := by
    show (M • (1 : Matrix (Fin n) (Fin n) ℝ) - S)ᴴ = _
    rw [conjTranspose_sub, hS.eq, conjTranspose_smul, conjTranspose_one]
    simp
  have hP : (M • (1 : Matrix (Fin n) (Fin n) ℝ) - S).PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro i
    obtain ⟨v, hv, h⟩ := (mem_spec_iff _ _).mp (hB.eigenvalues_mem_spectrum_real i)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    have h2 : S *ᵥ v = (M - hB.eigenvalues i) • v := by
      rw [sub_smul, ← h]; abel
    have := hM _ ((mem_spec_iff _ _).mpr ⟨v, hv, h2⟩)
    show 0 ≤ hB.eigenvalues i
    linarith
  have := hP.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at this
  simp only [star_trivial, smul_eq_mul] at this
  linarith

/-- Rayleigh lower bound from a bound on the spectrum. -/
lemma rayleigh_lower {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {m : ℝ}
    (hm : ∀ μ ∈ spectrum ℝ S, m ≤ μ) (x : Fin n → ℝ) :
    m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) := by
  have hB : (S - m • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    show (S - m • (1 : Matrix (Fin n) (Fin n) ℝ))ᴴ = _
    rw [conjTranspose_sub, hS.eq, conjTranspose_smul, conjTranspose_one]
    simp
  have hP : (S - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [hB.posSemidef_iff_eigenvalues_nonneg]
    intro i
    obtain ⟨v, hv, h⟩ := (mem_spec_iff _ _).mp (hB.eigenvalues_mem_spectrum_real i)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    have h2 : S *ᵥ v = (m + hB.eigenvalues i) • v := by
      rw [add_smul, ← h]; abel
    have := hm _ ((mem_spec_iff _ _).mpr ⟨v, hv, h2⟩)
    show 0 ≤ hB.eigenvalues i
    linarith
  have := hP.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul] at this
  simp only [star_trivial, smul_eq_mul] at this
  linarith

/-- `S` is symmetric and its quadratic form lies between `m |x|²` and `M |x|²`. -/
def Bnd (S : Matrix (Fin n) (Fin n) ℝ) (m M : ℝ) : Prop :=
  Sᵀ = S ∧ ∀ x : Fin n → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (S *ᵥ x) ∧ x ⬝ᵥ (S *ᵥ x) ≤ M * (x ⬝ᵥ x)

lemma spec_bd {S : Matrix (Fin n) (Fin n) ℝ} {m M μ : ℝ} (h : Bnd S m M)
    (hμ : μ ∈ spectrum ℝ S) : m ≤ μ ∧ μ ≤ M := by
  obtain ⟨v, hv, hv2⟩ := (mem_spec_iff _ _).mp hμ
  have hb := h.2 v
  rw [hv2, dotProduct_smul, smul_eq_mul] at hb
  have hp := dot_pos hv
  exact ⟨le_of_mul_le_mul_right hb.1 hp, le_of_mul_le_mul_right hb.2 hp⟩

lemma cond_le (hn : 0 < n) {S : Matrix (Fin n) (Fin n) ℝ} {m M : ℝ} (h : Bnd S m M)
    (hm : 0 < m) : condNum S ≤ M / m := by
  obtain ⟨μ, hμ⟩ := spec_nonempty hn (herm_of_transpose h.1)
  have h1 : sSup (spectrum ℝ S) ≤ M := csSup_le ⟨μ, hμ⟩ (fun ν hν => (spec_bd h hν).2)
  have h2 : m ≤ sInf (spectrum ℝ S) := le_csInf ⟨μ, hμ⟩ (fun ν hν => (spec_bd h hν).1)
  have h3 : sInf (spectrum ℝ S) ≤ μ := csInf_le ⟨m, fun ν hν => (spec_bd h hν).1⟩ hμ
  have h4 : μ ≤ sSup (spectrum ℝ S) := le_csSup ⟨M, fun ν hν => (spec_bd h hν).2⟩ hμ
  unfold condNum
  exact div_le_div₀ (by linarith) h1 hm h2

lemma cond_eq {S : Matrix (Fin n) (Fin n) ℝ} {m M : ℝ} (h : Bnd S m M)
    (h1 : m ∈ spectrum ℝ S) (h2 : M ∈ spectrum ℝ S) : condNum S = M / m := by
  have e1 : sSup (spectrum ℝ S) = M :=
    le_antisymm (csSup_le ⟨M, h2⟩ (fun ν hν => (spec_bd h hν).2))
      (le_csSup ⟨M, fun ν hν => (spec_bd h hν).2⟩ h2)
  have e2 : sInf (spectrum ℝ S) = m :=
    le_antisymm (csInf_le ⟨m, fun ν hν => (spec_bd h hν).1⟩ h1)
      (le_csInf ⟨m, h1⟩ (fun ν hν => (spec_bd h hν).1))
  unfold condNum
  rw [e1, e2]

lemma sym_dot {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (x y : Fin n → ℝ) :
    x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) := by
  have h := vecMul_transpose S x
  rw [hS] at h
  rw [dotProduct_mulVec, h, dotProduct_comm]

lemma mid (S : Matrix (Fin n) (Fin n) ℝ) (a y : Fin n → ℝ) :
    (S * vecMulVec a a * S) *ᵥ y = (a ⬝ᵥ (S *ᵥ y)) • (S *ᵥ a) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec]
  simp [mulVec_smul]

lemma cut_mulVec (S : Matrix (Fin n) (Fin n) ℝ) (a y : Fin n → ℝ) :
    cutUpdate S a *ᵥ y = cc n • (S *ᵥ y -
      (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) • ((a ⬝ᵥ (S *ᵥ y)) • (S *ᵥ a))) := by
  unfold cutUpdate cc
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, mid]

lemma quad_cut {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (a x : Fin n → ℝ) :
    x ⬝ᵥ (cutUpdate S a *ᵥ x) = cc n * (x ⬝ᵥ (S *ᵥ x) -
      (2 / ((n : ℝ) + 1) / (a ⬝ᵥ (S *ᵥ a))) * (a ⬝ᵥ (S *ᵥ x)) ^ 2) := by
  rw [cut_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    sym_dot hS x a]
  simp only [smul_eq_mul]
  ring

lemma cut_transpose {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (a : Fin n → ℝ) :
    (cutUpdate S a)ᵀ = cutUpdate S a := by
  unfold cutUpdate
  simp [transpose_smul, transpose_sub, transpose_mul, transpose_vecMulVec, hS, Matrix.mul_assoc]

/-- Cauchy-Schwarz in the `S` inner product. -/
lemma cs {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S)
    (hpsd : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (S *ᵥ y)) (a x : Fin n → ℝ)
    (hp : 0 < a ⬝ᵥ (S *ᵥ a)) :
    (a ⬝ᵥ (S *ᵥ x)) ^ 2 ≤ a ⬝ᵥ (S *ᵥ a) * (x ⬝ᵥ (S *ᵥ x)) := by
  have h := hpsd ((a ⬝ᵥ (S *ᵥ a)) • x - (a ⬝ᵥ (S *ᵥ x)) • a)
  rw [mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, sym_dot hS x a] at h
  simp only [smul_eq_mul] at h
  have h2 : 0 ≤ a ⬝ᵥ (S *ᵥ a) *
      (a ⬝ᵥ (S *ᵥ a) * (x ⬝ᵥ (S *ᵥ x)) - (a ⬝ᵥ (S *ᵥ x)) ^ 2) := by
    nlinarith [h]
  have := nonneg_of_mul_nonneg_right h2 hp
  linarith

lemma bnd_step (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} {m M : ℝ} (h : Bnd S m M)
    (hm : 0 < m) {a : Fin n → ℝ} (ha : a ≠ 0) :
    Bnd (cutUpdate S a) (cc n * rr n * m) (cc n * M) := by
  obtain ⟨hS, hb⟩ := h
  refine ⟨cut_transpose hS a, fun x => ?_⟩
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := cc_pos hn
  have hr := rr_pos hn
  have hxx := dot_nonneg x
  have hpsd : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (S *ᵥ y) := fun y =>
    le_trans (mul_nonneg hm.le (dot_nonneg y)) (hb y).1
  have hp0 : 0 < a ⬝ᵥ (S *ᵥ a) := lt_of_lt_of_le (mul_pos hm (dot_pos ha)) (hb a).1
  have hcs := cs hS hpsd a x hp0
  have hbx := hb x
  rw [quad_cut hS]
  generalize a ⬝ᵥ (S *ᵥ a) = p at hp0 hcs ⊢
  generalize a ⬝ᵥ (S *ᵥ x) = q at hcs ⊢
  generalize x ⬝ᵥ (S *ᵥ x) = w at hcs hbx ⊢
  generalize x ⬝ᵥ x = xx at hxx hbx ⊢
  have hN1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have ht : (2 / ((n : ℝ) + 1) / p) * q ^ 2 = 2 / ((n : ℝ) + 1) * (q ^ 2 / p) := by
    field_simp
  have t0 : 0 ≤ q ^ 2 / p := by positivity
  have t1 : q ^ 2 / p ≤ w := by
    rw [div_le_iff₀ hp0]; linarith
  have hk : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hrr : rr n = 1 - 2 / ((n : ℝ) + 1) := by
    unfold rr; field_simp; ring
  rw [ht]
  constructor
  · have h3 : rr n * (m * xx) ≤ w - 2 / ((n : ℝ) + 1) * (q ^ 2 / p) := by
      have h1 : rr n * (m * xx) ≤ rr n * w := mul_le_mul_of_nonneg_left hbx.1 hr.le
      have h2 : 2 / ((n : ℝ) + 1) * (q ^ 2 / p) ≤ 2 / ((n : ℝ) + 1) * w :=
        mul_le_mul_of_nonneg_left t1 hk
      rw [hrr] at h1 ⊢
      linarith
    calc cc n * rr n * m * xx = cc n * (rr n * (m * xx)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hc.le
  · have h3 : w - 2 / ((n : ℝ) + 1) * (q ^ 2 / p) ≤ M * xx := by
      have := mul_nonneg hk t0
      linarith [hbx.2]
    calc cc n * (w - 2 / ((n : ℝ) + 1) * (q ^ 2 / p)) ≤ cc n * (M * xx) :=
          mul_le_mul_of_nonneg_left h3 hc.le
      _ = cc n * M * xx := by ring

lemma bnd_shape (hn : 2 ≤ n) {S₀ : Matrix (Fin n) (Fin n) ℝ} {m M : ℝ} (h : Bnd S₀ m M)
    (hm : 0 < m) (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    Bnd (shape S₀ a k) ((cc n * rr n) ^ k * m) (cc n ^ k * M) := by
  induction k with
  | zero => simpa [shape] using h
  | succ k ih =>
    have hpos : 0 < (cc n * rr n) ^ k * m :=
      mul_pos (pow_pos (mul_pos (cc_pos hn) (rr_pos hn)) k) hm
    have := bnd_step hn ih hpos (ha k)
    have e1 : (cc n * rr n) ^ (k + 1) * m = cc n * rr n * ((cc n * rr n) ^ k * m) := by ring
    have e2 : cc n ^ (k + 1) * M = cc n * (cc n ^ k * M) := by ring
    rw [e1, e2]
    exact this

lemma alg (c r m M : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) (hm : m ≠ 0) (k : ℕ) :
    c ^ k * M / ((c * r) ^ k * m) = (r⁻¹) ^ k * (M / m) := by
  rw [mul_pow, inv_pow]
  field_simp

lemma rr_inv (n : ℕ) : ((n : ℝ) + 1) / ((n : ℝ) - 1) = (rr n)⁻¹ := by
  unfold rr
  rw [inv_div]

theorem part1 (hn : 2 ≤ n) (S₀ : Matrix (Fin n) (Fin n) ℝ) (hS : S₀.PosDef)
    (a : ℕ → Fin n → ℝ) (ha : ∀ k, a k ≠ 0) (k : ℕ) :
    condNum (shape S₀ a k) ≤ (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k * condNum S₀ := by
  have hn0 : 0 < n := by omega
  have hH : S₀.IsHermitian := hS.isHermitian
  have hT : S₀ᵀ = S₀ := by
    have := hH.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hne := spec_nonempty hn0 hH
  have hfin : (spectrum ℝ S₀).Finite := by
    rw [hH.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have hB : Bnd S₀ (sInf (spectrum ℝ S₀)) (sSup (spectrum ℝ S₀)) :=
    ⟨hT, fun x => ⟨rayleigh_lower hH (fun μ hμ => csInf_le hfin.bddBelow hμ) x,
      rayleigh_upper hH (fun μ hμ => le_csSup hfin.bddAbove hμ) x⟩⟩
  have hm : 0 < sInf (spectrum ℝ S₀) := by
    have hmem := hne.csInf_mem hfin
    have hsub : spectrum ℝ S₀ ⊆ Set.range hH.eigenvalues :=
      hH.spectrum_real_eq_range_eigenvalues.le
    obtain ⟨i, hi⟩ := hsub hmem
    rw [← hi]
    exact hS.eigenvalues_pos i
  have hpos : 0 < (cc n * rr n) ^ k * sInf (spectrum ℝ S₀) :=
    mul_pos (pow_pos (mul_pos (cc_pos hn) (rr_pos hn)) k) hm
  have := cond_le hn0 (bnd_shape hn hB hm a ha k) hpos
  rw [alg _ _ _ _ (cc_pos hn).ne' (rr_pos hn).ne' hm.ne', ← rr_inv] at this
  exact this

lemma cut_eig_a (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ} {β : ℝ}
    (h : S *ᵥ a = β • a) (ha : a ≠ 0) (hβ : β ≠ 0) :
    cutUpdate S a *ᵥ a = (cc n * rr n * β) • a := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : a ⬝ᵥ (S *ᵥ a) ≠ 0 := by
    rw [h, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hβ (dot_pos ha).ne'
  rw [cut_mulVec]
  generalize a ⬝ᵥ (S *ᵥ a) = p at hp ⊢
  rw [h]
  have hN1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hN2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  unfold cc rr
  field_simp
  ring

lemma cut_eig_perp {S : Matrix (Fin n) (Fin n) ℝ} {a v : Fin n → ℝ} {α : ℝ}
    (h : S *ᵥ v = α • v) (hav : a ⬝ᵥ v = 0) :
    cutUpdate S a *ᵥ v = (cc n * α) • v := by
  rw [cut_mulVec, h, dotProduct_smul, hav]
  simp [smul_smul]

lemma exists_perp (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : a ≠ 0) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ a ⬝ᵥ v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨a j • Pi.single i 1 - a i • Pi.single j 1, ?_, ?_⟩
  · intro h0
    have := congrFun h0 j
    simp [hj] at this
    exact hi this
  · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
    simp only [smul_eq_mul, mul_one]
    ring

theorem part2 (hn : 2 ≤ n) (a₀ : Fin n → ℝ) (ha : a₀ ≠ 0) (k : ℕ) :
    condNum (shape 1 (fun _ => a₀) k) = (((n : ℝ) + 1) / ((n : ℝ) - 1)) ^ k := by
  have hc := cc_pos hn
  have hr := rr_pos hn
  have hB0 : Bnd (1 : Matrix (Fin n) (Fin n) ℝ) 1 1 :=
    ⟨transpose_one, fun x => by simp⟩
  have hB := bnd_shape hn hB0 one_pos (fun _ => a₀) (fun _ => ha) k
  have e1 : ∀ k : ℕ, shape 1 (fun _ => a₀) k *ᵥ a₀ = ((cc n * rr n) ^ k * 1) • a₀ := by
    intro k
    induction k with
    | zero => simp [shape]
    | succ k ih =>
      have hβ : (cc n * rr n) ^ k * 1 ≠ 0 := by positivity
      have := cut_eig_a hn ih ha hβ
      show cutUpdate (shape 1 (fun _ => a₀) k) a₀ *ᵥ a₀ = _
      rw [this]
      congr 1
      ring
  have e2 : ∀ (k : ℕ) (v : Fin n → ℝ), a₀ ⬝ᵥ v = 0 →
      shape 1 (fun _ => a₀) k *ᵥ v = (cc n ^ k * 1) • v := by
    intro k v hv
    induction k with
    | zero => simp [shape]
    | succ k ih =>
      have := cut_eig_perp (a := a₀) ih hv
      show cutUpdate (shape 1 (fun _ => a₀) k) a₀ *ᵥ v = _
      rw [this]
      congr 1
      ring
  obtain ⟨v, hv0, hv⟩ := exists_perp hn ha
  have := cond_eq hB ((mem_spec_iff _ _).mpr ⟨a₀, ha, e1 k⟩)
    ((mem_spec_iff _ _).mpr ⟨v, hv0, e2 k v hv⟩)
  rw [alg _ _ _ _ hc.ne' hr.ne' one_ne_zero, ← rr_inv] at this
  rw [this]
  simp

end MO30976

theorem OMA.solution : type_of% @OMA.S_mo_30976.main := by
  intro n hn
  exact ⟨fun S₀ hS a ha k => MO30976.part1 hn S₀ hS a ha k,
    fun a₀ ha k => MO30976.part2 hn a₀ ha k⟩
