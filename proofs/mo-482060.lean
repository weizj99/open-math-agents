import OMAStatements.S_mo_482060

-- Problem: Can an SDE be made to follow the flow lines of a vector field?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_482060.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo482060

open MeasureTheory ProbabilityTheory
open scoped NNReal
open OMA.S_mo_482060

lemma lip : LipschitzWith 1 V := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro p q
  simp only [V, NNReal.coe_one, one_mul, Prod.dist_eq, dist_self]
  exact max_le (le_trans dist_nonneg (le_max_left _ _)) (le_max_left _ _)

lemma curve_zero : curve 0 = 0 := by
  simp [curve, Prod.ext_iff]

lemma curve_deriv (s : ℝ) : HasDerivAt curve (V (curve s)) s := by
  have h1 : HasDerivAt (fun x : ℝ => x) (1 : ℝ) s := hasDerivAt_id s
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) s s := by
    have := ((hasDerivAt_id s).pow 2).div_const 2
    exact this.congr_deriv (by simp)
  exact h1.prodMk h2

lemma F_contDiff : ContDiff ℝ ⊤ (Function.uncurry F) := by
  have : Function.uncurry F = fun p : ℝ × ℝ => (p.2, (p.2 ^ 2 - p.1) / 2) := by
    funext p
    rfl
  rw [this]
  exact contDiff_snd.prodMk (((contDiff_snd.pow 2).sub contDiff_fst).div_const 2)

lemma F_w (t w : ℝ) : HasDerivAt (F t) ((1 : ℝ), w) w := by
  have h1 : HasDerivAt (fun x : ℝ => x) (1 : ℝ) w := hasDerivAt_id w
  have h2 : HasDerivAt (fun x : ℝ => (x ^ 2 - t) / 2) w w := by
    have := (((hasDerivAt_id w).pow 2).sub_const t).div_const 2
    exact this.congr_deriv (by simp)
  exact h1.prodMk h2

lemma F_t (t w : ℝ) : HasDerivAt (fun u => F u w) ((0 : ℝ), (-(1 / 2) : ℝ)) t := by
  have h1 : HasDerivAt (fun _ : ℝ => w) (0 : ℝ) t := hasDerivAt_const t w
  have h2 : HasDerivAt (fun u : ℝ => (w ^ 2 - u) / 2) (-(1 / 2) : ℝ) t := by
    have := ((hasDerivAt_id t).const_sub (w ^ 2)).div_const 2
    exact this.congr_deriv (by ring)
  exact h1.prodMk h2

lemma F_ww (t w : ℝ) : HasDerivAt (deriv (F t)) ((0 : ℝ), (1 : ℝ)) w := by
  have h : deriv (F t) = fun x : ℝ => ((1 : ℝ), x) := by
    funext x
    exact (F_w t x).deriv
  rw [h]
  exact (hasDerivAt_const w (1 : ℝ)).prodMk (hasDerivAt_id w)

lemma not_range (t w : ℝ) (ht : 0 < t) : F t w ∉ Set.range curve := by
  rintro ⟨s, hs⟩
  simp only [curve, F, Prod.mk.injEq] at hs
  obtain ⟨h1, h2⟩ := hs
  subst h1
  linarith

end Mo482060

open MeasureTheory ProbabilityTheory in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_482060.main := by
  refine ⟨Mo482060.lip, Mo482060.curve_zero, Mo482060.curve_deriv, Mo482060.F_contDiff, ?_, ?_⟩
  · intro t w
    refine ⟨?_, ?_⟩
    · exact Mo482060.F_w t w
    · rw [(Mo482060.F_t t w).deriv, (Mo482060.F_ww t w).deriv]
      ext <;> simp
  · intro Ω _ P _ W hW
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
    refine ⟨?_, ?_⟩
    · have h0' : W 0 ω = 0 := h0
      rw [h0']
      simp [OMA.S_mo_482060.F, OMA.S_mo_482060.curve]
    · intro t ht
      exact Mo482060.not_range _ _ (by exact_mod_cast ht)
