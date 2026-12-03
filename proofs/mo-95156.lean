import OMAStatements.S_mo_95156

-- Problem: Conditions for uniform limit of sets
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_95156.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO95156

open Filter
open scoped Topology NNReal

lemma fp (a b : ℝ≥0) (hab : a * b < 1) (φ ψ : ℂ → ℂ)
    (hφ : LipschitzWith a φ) (hψ : LipschitzWith b ψ) :
    ∃ x : ℂ, x = φ (ψ x) ∧
      ∀ v : ℂ × ℂ, (v.1 = φ v.2 ∧ v.2 = ψ v.1) ↔ v = (x, ψ x) := by
  have hc : ContractingWith (a * b) (φ ∘ ψ) := ⟨hab, hφ.comp hψ⟩
  refine ⟨ContractingWith.fixedPoint _ hc, (hc.fixedPoint_isFixedPt).symm, ?_⟩
  intro v
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : v.1 = ContractingWith.fixedPoint _ hc := by
      apply hc.fixedPoint_unique
      show φ (ψ v.1) = v.1
      rw [← h2, ← h1]
    refine Prod.ext h3 ?_
    show v.2 = ψ _
    rw [← h3]
    exact h2
  · rintro rfl
    exact ⟨(hc.fixedPoint_isFixedPt).symm, rfl⟩

end MO95156

open Filter Topology NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q f g F G a b hab hf hF hg hG hfF hgG hP hQ
  obtain ⟨x, hx, hu⟩ := MO95156.fp a b hab F G hF hG
  choose xs hxs hz using fun n => MO95156.fp a b hab (f n) (g n) (hf n) (hg n)
  refine ⟨(x, G x), fun n => (xs n, g n (xs n)), hu, ?_, ?_⟩
  · intro n v
    rw [hP n, hQ n]
    exact hz n v
  have habR : (a : ℝ) * b < 1 := by exact_mod_cast hab
  have h1ab : 0 < 1 - (a : ℝ) * b := by linarith
  have e1 : Tendsto (fun n => dist (g n x) (G x)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hgG.tendsto_at x)
  have e2 : Tendsto (fun n => dist (f n (G x)) (F (G x))) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (hfF.tendsto_at (G x))
  have key : ∀ n, dist (xs n) x ≤
      ((a : ℝ) * dist (g n x) (G x) + dist (f n (G x)) (F (G x))) / (1 - (a : ℝ) * b) := by
    intro n
    rw [le_div_iff₀ h1ab]
    have t1 : dist (xs n) x = dist (f n (g n (xs n))) (F (G x)) := by
      rw [← hxs n, ← hx]
    have t2 := dist_triangle4 (f n (g n (xs n))) (f n (g n x)) (f n (G x)) (F (G x))
    have t3 := (hf n).dist_le_mul (g n (xs n)) (g n x)
    have t4 := (hg n).dist_le_mul (xs n) x
    have t5 := (hf n).dist_le_mul (g n x) (G x)
    have t6 : (a : ℝ) * dist (g n (xs n)) (g n x) ≤ a * (b * dist (xs n) x) :=
      mul_le_mul_of_nonneg_left t4 a.coe_nonneg
    nlinarith
  have d1 : Tendsto (fun n => dist (xs n) x) atTop (𝓝 0) := by
    have hb := ((e1.const_mul (a : ℝ)).add e2).div_const (1 - (a : ℝ) * b)
    simp only [mul_zero, add_zero, zero_div] at hb
    exact squeeze_zero (fun n => dist_nonneg) key hb
  have d2 : Tendsto (fun n => dist (g n (xs n)) (G x)) atTop (𝓝 0) := by
    have hb := (d1.const_mul (b : ℝ)).add e1
    simp only [mul_zero, add_zero] at hb
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hb
    have t1 := dist_triangle (g n (xs n)) (g n x) (G x)
    have t2 := (hg n).dist_le_mul (xs n) x
    linarith
  exact (tendsto_iff_dist_tendsto_zero.mpr d1).prodMk_nhds (tendsto_iff_dist_tendsto_zero.mpr d2)
