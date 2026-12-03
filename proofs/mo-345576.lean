import OMAStatements.S_mo_345576

-- Problem: Exactness of sequences preserved under resolution of singularities
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_345576.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo345576
open Polynomial OMA.S_mo_345576

theorem midExact_cone : MidExact Cone := by
  intro a b ha hb
  constructor
  · intro h
    have h1 : a = -(v ^ 2 * b) := by
      have h2 : u * (a + v ^ 2 * b) = 0 := by
        rw [← h]; simp only [w]; ring
      have hu : u ≠ 0 := X_ne_zero
      have h3 := (mul_eq_zero.mp h2).resolve_left hu
      linear_combination h3
    have hv : (v ^ 2 : Chart) = C (X ^ 2) := by simp [v]
    have hcoef : ∀ i, a.coeff i = -(X ^ 2 * b.coeff i) := by
      intro i
      rw [h1, coeff_neg, hv, coeff_C_mul]
    have hdeg : ∀ i, b.coeff i ≠ 0 → (b.coeff i).natDegree + 2 ≤ 2 * i := by
      intro i hi
      have h4 := ha i
      rw [hcoef, natDegree_neg, natDegree_mul (pow_ne_zero 2 X_ne_zero) hi,
        natDegree_X_pow] at h4
      omega
    have hb0 : b.coeff 0 = 0 := by
      by_contra h0
      have h5 := hdeg 0 h0
      omega
    have hbu : b = u * b.divX := by
      have h6 := divX_mul_X_add b
      rw [hb0, C_0, add_zero] at h6
      rw [u, mul_comm]
      exact h6.symm
    refine ⟨b.divX, ?_, ?_, hbu⟩
    · intro i
      rw [coeff_divX]
      by_cases hi : b.coeff (i + 1) = 0
      · simp [hi]
      · have h7 := hdeg _ hi
        omega
    · calc a = -(v ^ 2 * (u * b.divX)) := by rw [← hbu]; exact h1
        _ = -(w * b.divX) := by simp only [w]; ring
  · rintro ⟨c, _, rfl, rfl⟩
    ring

end Mo345576

open Polynomial OMA.S_mo_345576 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345576.main) := by
  intro h
  have h1 := h Mo345576.midExact_cone (-(v ^ 2)) 1 trivial trivial
  obtain ⟨c, _, _, hb⟩ := h1.mp (by simp only [w]; ring)
  have h2 := congrArg (fun p => p.coeff 0) hb
  simp [u] at h2
