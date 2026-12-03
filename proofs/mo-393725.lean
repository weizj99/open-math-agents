import OMAStatements.S_mo_393725

-- Problem: Möbius cross energy in $S^3$?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_393725.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo393725

open OMA.S_mo_393725

theorem scale_pos (x : V) : 0 < scale x := by
  unfold scale
  positivity

theorem scale_mul (x : V) : scale x * (1 + ‖x‖ ^ 2) = 2 := by
  unfold scale
  have h : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  field_simp

/-- The chordal identity: `2 (1 - ⟨lift x, lift y⟩) = scale x * scale y * ‖x - y‖²`. -/
theorem key (x y : V) :
    2 * (1 - Real.cos (arc (lift x) (lift y))) = scale x * scale y * ‖x - y‖ ^ 2 := by
  have hx := scale_mul x
  have hy := scale_mul y
  have hxp := scale_pos x
  have hyp := scale_pos y
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hin : inner ℝ (scale x • x) (scale y • y) = scale x * scale y * inner ℝ x y := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hcs : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have hcs1 := (abs_le.mp hcs).1
  have ht : inner ℝ (scale x • x) (scale y • y) + (1 - scale x) * (1 - scale y)
      = 1 - scale x * scale y * ‖x - y‖ ^ 2 / 2 := by
    rw [hin, hsub]
    have e1 : scale x * ‖x‖ ^ 2 = 2 - scale x := by linarith
    have e2 : scale y * ‖y‖ ^ 2 = 2 - scale y := by linarith
    have e3 : scale x * scale y * ‖x‖ ^ 2 = (2 - scale x) * scale y := by rw [← e1]; ring
    have e4 : scale x * scale y * ‖y‖ ^ 2 = scale x * (2 - scale y) := by rw [← e2]; ring
    linear_combination (1 / 2 : ℝ) * e3 + (1 / 2 : ℝ) * e4
  have hnn : 0 ≤ scale x * scale y * ‖x - y‖ ^ 2 := by positivity
  have hle : scale x * scale y * ‖x - y‖ ^ 2 ≤ 4 := by
    have h4 : (4 : ℝ) = scale x * scale y * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
      linear_combination (-(scale y * (1 + ‖y‖ ^ 2))) * hx - 2 * hy
    rw [h4]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hsub]
    nlinarith [sq_nonneg (1 - ‖x‖ * ‖y‖)]
  unfold arc lift
  simp only
  rw [ht, Real.cos_arccos (by linarith) (by linarith)]
  ring

theorem speed_lift (a : ℝ → V) (ha : ContDiff ℝ 1 a) (u : ℝ) :
    speed (lift ∘ a) u = scale (a u) * ‖deriv a u‖ := by
  have hdiff : Differentiable ℝ a := ha.differentiable (by simp)
  have hd : HasDerivAt a (deriv a u) u := (hdiff u).hasDerivAt
  have hN : HasDerivAt (fun s => ‖a s‖ ^ 2) (2 * inner ℝ (a u) (deriv a u)) u := hd.norm_sq
  have hne : (1 + ‖a u‖ ^ 2) ≠ 0 := by positivity
  have hsm := scale_mul (a u)
  have hσ : HasDerivAt (fun s => scale (a s))
      (-(scale (a u)) ^ 2 * inner ℝ (a u) (deriv a u)) u := by
    have h := (hasDerivAt_const u (2 : ℝ)).div (hN.const_add 1) hne
    show HasDerivAt (fun s => (2 : ℝ) / (1 + ‖a s‖ ^ 2))
      (-(2 / (1 + ‖a u‖ ^ 2)) ^ 2 * inner ℝ (a u) (deriv a u)) u
    exact h.congr_deriv (by field_simp <;> ring)
  have h1 : HasDerivAt (fun s => scale (a s) • a s)
      (scale (a u) • deriv a u + (-(scale (a u)) ^ 2 * inner ℝ (a u) (deriv a u)) • a u) u :=
    hσ.smul hd
  have h2 := hσ.const_sub 1
  have e1 : (fun s => ((lift ∘ a) s).1) = fun s => scale (a s) • a s := rfl
  have e2 : (fun s => ((lift ∘ a) s).2) = fun s => 1 - scale (a s) := rfl
  unfold speed
  rw [e1, e2, h1.deriv, h2.deriv]
  have hsq : ‖scale (a u) • deriv a u +
        (-(scale (a u)) ^ 2 * inner ℝ (a u) (deriv a u)) • a u‖ ^ 2 +
      (-(-(scale (a u)) ^ 2 * inner ℝ (a u) (deriv a u))) ^ 2
      = (scale (a u) * ‖deriv a u‖) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (a u) (deriv a u)]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    generalize inner ℝ (a u) (deriv a u) = I at *
    generalize ‖deriv a u‖ = D at *
    generalize ‖a u‖ ^ 2 = A at *
    generalize scale (a u) = σ at *
    linear_combination (σ ^ 3 * I ^ 2) * hsm
  rw [hsq, Real.sqrt_sq (mul_nonneg (scale_pos (a u)).le (norm_nonneg _))]

end Mo393725

theorem OMA.solution : type_of% @OMA.S_mo_393725.main := by
  intro a b _ _ ha hb _
  refine intervalIntegral.integral_congr fun u _ => ?_
  refine intervalIntegral.integral_congr fun v _ => ?_
  show _ = OMA.S_mo_393725.speed (OMA.S_mo_393725.lift ∘ a) u *
      OMA.S_mo_393725.speed (OMA.S_mo_393725.lift ∘ b) v /
      (2 * (1 - Real.cos (OMA.S_mo_393725.arc (OMA.S_mo_393725.lift (a u))
        (OMA.S_mo_393725.lift (b v)))))
  rw [Mo393725.speed_lift a ha, Mo393725.speed_lift b hb, Mo393725.key]
  have hpos : OMA.S_mo_393725.scale (a u) * OMA.S_mo_393725.scale (b v) ≠ 0 :=
    (mul_pos (Mo393725.scale_pos _) (Mo393725.scale_pos _)).ne'
  rw [show OMA.S_mo_393725.scale (a u) * ‖deriv a u‖ *
        (OMA.S_mo_393725.scale (b v) * ‖deriv b v‖)
      = OMA.S_mo_393725.scale (a u) * OMA.S_mo_393725.scale (b v) *
        (‖deriv a u‖ * ‖deriv b v‖) by ring, mul_div_mul_left _ _ hpos]
