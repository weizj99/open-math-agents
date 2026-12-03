import OMAStatements.S_mo_363689

-- Problem: The action of a subgroup of the torsion group of elliptic curves on integral points?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_363689.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS363689

open WeierstrassCurve WeierstrassCurve.Affine

theorem ns (x y : ℚ) (he : y ^ 2 + x * y = x ^ 3 - x ^ 2 + 8 * x - 6)
    (hn : y ≠ 3 * x ^ 2 - 2 * x + 8 ∨ 2 * y + x ≠ 0) :
    OMA.S_mo_363689.W.toAffine.Nonsingular x y := by
  rw [Affine.nonsingular_iff']
  refine ⟨?_, ?_⟩
  · rw [Affine.equation_iff]
    simp only [OMA.S_mo_363689.W]
    linear_combination he
  · simp only [OMA.S_mo_363689.W]
    rcases hn with h | h
    · left
      intro h'
      apply h
      linear_combination h'
    · right
      intro h'
      apply h
      linear_combination h'

theorem addpt (x₁ y₁ x₂ y₂ x₃ y₃ l : ℚ)
    (h₁ : OMA.S_mo_363689.W.toAffine.Nonsingular x₁ y₁)
    (h₂ : OMA.S_mo_363689.W.toAffine.Nonsingular x₂ y₂)
    (h₃ : OMA.S_mo_363689.W.toAffine.Nonsingular x₃ y₃)
    (hx : x₁ ≠ x₂) (hl : l * (x₁ - x₂) = y₁ - y₂)
    (hx3 : x₃ = l ^ 2 + l + 1 - x₁ - x₂)
    (hy3 : y₃ = -(l * (x₃ - x₁) + y₁) - x₃) :
    Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
  have hs : OMA.S_mo_363689.W.toAffine.slope x₁ x₂ y₁ y₂ = l := by
    rw [Affine.slope_of_X_ne hx]
    have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp
    linear_combination -hl
  rw [Point.add_of_X_ne hx]
  simp only [Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hs]
  simp only [OMA.S_mo_363689.W]
  constructor
  · rw [hx3]; ring
  · rw [hy3, hx3]; ring

end LTS363689

theorem OMA.solution : type_of% @OMA.S_mo_363689.main := by
  refine ⟨?_, ?_⟩
  · simp only [OMA.S_mo_363689.W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  · have ht := LTS363689.ns (3 / 4) (-3 / 8) (by norm_num) (Or.inl (by norm_num))
    have h₁ := LTS363689.ns 1 1 (by norm_num) (Or.inl (by norm_num))
    have h₂ := LTS363689.ns 1 (-2) (by norm_num) (Or.inl (by norm_num))
    have h₃ := LTS363689.ns 35 188 (by norm_num) (Or.inl (by norm_num))
    have h₄ := LTS363689.ns 35 (-223) (by norm_num) (Or.inl (by norm_num))
    refine ⟨ht, h₁, h₂, h₃, h₄, ?_, ?_, ?_, ?_, ?_⟩
    · apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      simp only [WeierstrassCurve.Affine.negY, OMA.S_mo_363689.W]
      norm_num
    · exact LTS363689.addpt _ _ _ _ _ _ (11 / 2) ht h₁ h₄ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact LTS363689.addpt _ _ _ _ _ _ (-13 / 2) ht h₂ h₃ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact LTS363689.addpt _ _ _ _ _ _ (11 / 2) ht h₃ h₂ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · exact LTS363689.addpt _ _ _ _ _ _ (-13 / 2) ht h₄ h₁ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
