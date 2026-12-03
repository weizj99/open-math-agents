import OMAStatements.S_mo_417331

-- Problem: Structure of the inverse of a Fredholm integral operator of the second kind
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_417331.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo417331
open MeasureTheory OMA.S_mo_417331

theorem energy_of_le {u v : ℕ → H} (C : ℝ) (hu : energy u)
    (h : ∀ i, ‖v i‖ ≤ C * ‖u i‖) : energy v := by
  unfold energy at *
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hu.mul_left (C ^ 2))
  have h0 : 0 ≤ ‖v i‖ := norm_nonneg _
  have h1 : ‖v i‖ ^ 2 ≤ (C * ‖u i‖) ^ 2 := pow_le_pow_left₀ h0 (h i) 2
  have h2 : (0 : ℝ) ≤ 1 + (i : ℝ) ^ 2 := by positivity
  calc (1 + (i : ℝ) ^ 2) * ‖v i‖ ^ 2 ≤ (1 + (i : ℝ) ^ 2) * (C * ‖u i‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = C ^ 2 * ((1 + (i : ℝ) ^ 2) * ‖u i‖ ^ 2) := by ring

end Mo417331

open MeasureTheory OMA.S_mo_417331 in
theorem OMA.solution : type_of% @OMA.S_mo_417331.main := by
  intro b _ r c K hr hc hK A hA
  obtain ⟨hK1, hK2⟩ := hK
  let B : H →L[ℝ] H := (A.symm : H →L[ℝ] H)
  let L : H →L[ℝ] H := B - ContinuousLinearMap.id ℝ H
  have hL : ∀ f, L f = A.symm f - f := fun f => rfl
  -- L = -A⁻¹ K
  have hL1 : ∀ f, L f = -(B (K f)) := by
    intro f
    have h1 : A.symm (A f) = f := A.symm_apply_apply f
    rw [hA f, map_add] at h1
    have h2 : B (K f) = f - A.symm f := by
      change A.symm (K f) = _
      rw [eq_sub_iff_add_eq, add_comm]; exact h1
    rw [hL, h2]; abel
  -- L = -K A⁻¹
  have hL2 : ∀ f, L f = -(K (B f)) := by
    intro f
    have h1 : A (A.symm f) = f := A.apply_symm_apply f
    rw [hA] at h1
    have h2 : K (B f) = f - A.symm f := by
      change K (A.symm f) = _
      nth_rewrite 2 [← h1]; abel
    rw [hL, h2]; abel
  have hs : ∀ i, ContinuousLinearMap.adjoint L (b i) = -(ContinuousLinearMap.adjoint B (r i)) := by
    intro i
    refine ext_inner_right ℝ (fun f => ?_)
    rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, hL2, inner_neg_right, hK1]
  refine ⟨fun i => ContinuousLinearMap.adjoint L (b i), fun j => L (b j), L, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Mo417331.energy_of_le ‖ContinuousLinearMap.adjoint B‖ hr (fun i => ?_)
    change ‖ContinuousLinearMap.adjoint L (b i)‖ ≤ _
    rw [hs, norm_neg]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine Mo417331.energy_of_le ‖B‖ hc (fun j => ?_)
    change ‖L (b j)‖ ≤ _
    rw [hL1, norm_neg, hK2]
    exact ContinuousLinearMap.le_opNorm _ _
  · intro i f
    exact (ContinuousLinearMap.adjoint_inner_left L f (b i)).symm
  · intro j; rfl
  · intro f; rw [hL]; abel
  · intro f
    have h := b.hasSum_repr (L f)
    rw [hL] at h
    have e : (fun i => inner ℝ (ContinuousLinearMap.adjoint L (b i)) f • b i)
        = fun i => b.repr (A.symm f - f) i • b i := by
      funext i
      rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_left, hL]
    rw [e]; exact h
