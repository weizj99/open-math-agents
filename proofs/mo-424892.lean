import OMAStatements.S_mo_424892

-- Problem: Gluing genus 0 Bessel curve to get genus 1 curve
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_424892.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo424892

open OMA.S_mo_424892

theorem part1 (b X Z w : ℂ) :
    fiber 0 b X Z w ↔ (X = 0 ∧ w^2 = Z+b) ∨ (Z = 0 ∧ w^2 = X+b) := by
  unfold fiber
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : X * Z = 0 := by rw [h1]; ring
    rcases mul_eq_zero.mp h1' with h | h
    · left; refine ⟨h, ?_⟩; rw [h2, h]; ring
    · right; refine ⟨h, ?_⟩; rw [h2, h]; ring
  · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
    · refine ⟨?_, ?_⟩
      · rw [h]; ring
      · rw [h2, h]; ring
    · refine ⟨?_, ?_⟩
      · rw [h]; ring
      · rw [h2, h]; ring

theorem part2 (b s v : ℂ) (hs : s ≠ 0) :
    (2*s*v)^2 = s+b ↔ v^2 = (s+b)/(4*s^2) := by
  have h4 : (4 * s^2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  rw [eq_div_iff h4]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem part3 (t b x y : ℂ) (hx : x ≠ 0) :
    fiber t b (t*x) (t/x) (x*y) ↔ y^2 = t/x^3 + b/x^2 + t/x := by
  unfold fiber
  have e1 : t * x * (t / x) = t^2 := by field_simp
  have e2 : t/x^3 + b/x^2 + t/x = (t * x + t / x + b) / x^2 := by field_simp; ring
  have hx2 : x^2 ≠ 0 := pow_ne_zero 2 hx
  rw [e2, eq_div_iff hx2]
  constructor
  · rintro ⟨_, h⟩; linear_combination h
  · intro h; exact ⟨e1, by linear_combination h⟩

theorem part4 (t b : ℂ) (ht : t ≠ 0) (X Z w : ℂ) (h : fiber t b X Z w) :
    ∃ x y : ℂ, x ≠ 0 ∧ X = t*x ∧ Z = t/x ∧ w = x*y := by
  obtain ⟨h1, _⟩ := h
  have hX : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact pow_ne_zero 2 ht h1.symm
  have hx : X / t ≠ 0 := div_ne_zero hX ht
  refine ⟨X / t, w / (X / t), hx, ?_, ?_, ?_⟩
  · field_simp
  · rw [eq_div_iff hx]
    field_simp
    linear_combination h1
  · field_simp

theorem part5 (t b : ℂ) (ht : t ≠ 0) (x y : ℂ) (hx : x ≠ 0) :
    y^2 = t/x^3 + b/x^2 + t/x ↔ (model t b).toAffine.Equation (t/x) (t*y) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [model]
  have hx3 : x^3 ≠ 0 := pow_ne_zero 3 hx
  have ht2 : t^2 ≠ 0 := pow_ne_zero 2 ht
  have e2 : t/x^3 + b/x^2 + t/x = (t + b * x + t * x^2) / x^3 := by field_simp
  have e3 : (t / x)^3 + b * (t / x)^2 + t^2 * (t / x) + 0
      = t^2 * ((t + b * x + t * x^2) / x^3) := by field_simp; ring
  rw [e2]
  constructor
  · intro h
    rw [e3, ← h]; ring
  · intro h
    rw [e3] at h
    have h' : t^2 * y^2 = t^2 * ((t + b * x + t * x^2) / x^3) := by
      linear_combination h
    exact mul_left_cancel₀ ht2 h'

theorem part6 (t b : ℂ) (ht : t ≠ 0) :
    (model t b).IsElliptic ↔ b^2 ≠ 4*t^2 := by
  have hΔ : (model t b).Δ = 16 * t^4 * (b^2 - 4*t^2) := by
    simp only [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have ht4 : (16 * t^4 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 ht)
  constructor
  · intro h heq
    have hu := h.isUnit
    rw [hΔ, heq, sub_self, mul_zero] at hu
    exact not_isUnit_zero hu
  · intro h
    refine ⟨?_⟩
    rw [hΔ, isUnit_iff_ne_zero]
    exact mul_ne_zero ht4 (sub_ne_zero.mpr h)

end Mo424892

theorem OMA.solution : type_of% @OMA.S_mo_424892.main := by
  intro b
  refine ⟨fun X Z w => Mo424892.part1 b X Z w, fun s v hs => Mo424892.part2 b s v hs, ?_⟩
  intro t ht
  exact ⟨fun x y hx => Mo424892.part3 t b x y hx, fun X Z w h => Mo424892.part4 t b ht X Z w h,
    fun x y hx => Mo424892.part5 t b ht x y hx, Mo424892.part6 t b ht⟩
