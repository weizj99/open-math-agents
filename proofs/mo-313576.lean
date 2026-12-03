import OMAStatements.S_mo_313576

-- Problem: Is specializing to a birational morphism a generic property?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_313576.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace BirationalFamily

open Polynomial

/-- The polynomial `z X^d + X - y`. -/
noncomputable def fibrePoly (d : ℕ) (z y : ℂ) : ℂ[X] := C z * X ^ d + X - C y

lemma natDegree_fibrePoly {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    (fibrePoly d z y).natDegree = d := by
  unfold fibrePoly
  rw [add_sub_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_C_mul_X_pow d z hz
  · rw [natDegree_X_sub_C, natDegree_C_mul_X_pow d z hz]
    omega

lemma fibrePoly_ne_zero {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    fibrePoly d z y ≠ 0 := by
  intro h
  have h1 := natDegree_fibrePoly hd hz y
  rw [h, natDegree_zero] at h1
  omega

lemma fibre_eq {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    {x : ℂ | z * x ^ d + x = y} = ((fibrePoly d z y).roots.toFinset : Set ℂ) := by
  ext x
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots (fibrePoly_ne_zero hd hz y)]
  simp [fibrePoly, sub_eq_zero]

lemma fibre_ncard_le {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : z ≠ 0) (y : ℂ) :
    {x : ℂ | z * x ^ d + x = y}.ncard ≤ d := by
  rw [fibre_eq hd hz y, Set.ncard_coe_finset]
  calc (fibrePoly d z y).roots.toFinset.card
      ≤ Multiset.card (fibrePoly d z y).roots := Multiset.toFinset_card_le _
    _ ≤ (fibrePoly d z y).natDegree := card_roots' _
    _ = d := natDegree_fibrePoly hd hz y

lemma roots_nodup {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (fibrePoly d z 0).roots.Nodup := by
  have hne := fibrePoly_ne_zero hd hz 0
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra h
  have h1 : 1 < (fibrePoly d z 0).rootMultiplicity a := by omega
  obtain ⟨hr, hr'⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).mp h1
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : (k : ℂ) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  have e1 : z * a ^ (k + 1) + a = 0 := by
    simpa [fibrePoly, IsRoot.def] using hr
  have e2 : z * ((k + 1 : ℂ) * a ^ k) + 1 = 0 := by
    simpa [fibrePoly, IsRoot.def, derivative_X_pow] using hr'
  have e3 : (k : ℂ) * z * a ^ (k + 1) = 0 := by
    have : (k : ℂ) * z * a ^ (k + 1)
        = a * (z * ((k + 1 : ℂ) * a ^ k) + 1) - (z * a ^ (k + 1) + a) := by ring
    rw [this, e1, e2]; ring
  have ha : a = 0 := by
    rcases mul_eq_zero.mp e3 with h3 | h3
    · exact absurd h3 (mul_ne_zero hk hz)
    · exact pow_eq_zero_iff (by omega) |>.mp h3
  have hk0 : k ≠ 0 := by omega
  rw [ha, zero_pow hk0] at e2
  simp at e2

lemma fibre_zero_ncard {d : ℕ} (hd : 2 ≤ d) {z : ℂ} (hz : z ≠ 0) :
    {x : ℂ | z * x ^ d + x = 0}.ncard = d := by
  rw [fibre_eq hd hz 0, Set.ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (roots_nodup hd hz)]
  have hs := IsAlgClosed.splits (fibrePoly d z 0)
  rw [splits_iff_card_roots.mp hs]
  exact natDegree_fibrePoly hd hz 0

end BirationalFamily

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  refine ⟨?_, fun z hz => ⟨fun y => BirationalFamily.fibre_ncard_le hd hz y,
    BirationalFamily.fibre_zero_ncard hd hz⟩⟩
  have h : (fun x : ℂ => 0 * x ^ d + x) = id := by
    funext x
    simp
  rw [h]
  exact Function.bijective_id
