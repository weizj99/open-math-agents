import OMAStatements.S_mo_172342

-- Problem: Computing Reciprocal Gamma
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_172342.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo172342

open Complex

noncomputable def f : ℂ → ℂ := fun z => (Gamma z)⁻¹
noncomputable def d1 : ℂ → ℂ := deriv f
noncomputable def d2 : ℂ → ℂ := deriv d1
noncomputable def d3 : ℂ → ℂ := deriv d2

lemma f_diff : Differentiable ℂ f := Complex.differentiable_one_div_Gamma

lemma d1_diff : Differentiable ℂ d1 := f_diff.deriv

lemma d2_diff : Differentiable ℂ d2 := d1_diff.deriv

lemma hf (z : ℂ) : HasDerivAt f (d1 z) z := (f_diff z).hasDerivAt
lemma h1 (z : ℂ) : HasDerivAt d1 (d2 z) z := (d1_diff z).hasDerivAt
lemma h2 (z : ℂ) : HasDerivAt d2 (d3 z) z := (d2_diff z).hasDerivAt

lemma uniq {g h : ℂ → ℂ} (e : ∀ z, g z = h z) {g' h' z : ℂ}
    (hg : HasDerivAt g g' z) (hh : HasDerivAt h h' z) : g' = h' := by
  have : g = h := funext e
  subst this
  exact hg.unique hh

lemma pi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-! ### The functional equation `f z = z * f (z + 1)` and its derivatives -/

lemma A0 (z : ℂ) : f z = z * f (z + 1) :=
  Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z

lemma A1 (z : ℂ) : d1 z = f (z + 1) + z * d1 (z + 1) := by
  have h := uniq A0 (hf z) ((hasDerivAt_id' z).mul ((hf (z + 1)).comp_add_const z 1))
  beta_reduce at h
  linear_combination h

lemma A2 (z : ℂ) : d2 z = 2 * d1 (z + 1) + z * d2 (z + 1) := by
  have h := uniq A1 (h1 z) (((hf (z + 1)).comp_add_const z 1).add
    ((hasDerivAt_id' z).mul ((h1 (z + 1)).comp_add_const z 1)))
  beta_reduce at h
  linear_combination h

lemma A3 (z : ℂ) : d3 z = 3 * d2 (z + 1) + z * d3 (z + 1) := by
  have h := uniq A2 (h2 z) ((((h1 (z + 1)).comp_add_const z 1).const_mul 2).add
    ((hasDerivAt_id' z).mul ((h2 (z + 1)).comp_add_const z 1)))
  beta_reduce at h
  linear_combination h

/-! ### The reflection formula `f z * f (1 - z) = sin (π z) / π` and its derivatives -/

lemma B0 (z : ℂ) : f z * f (1 - z) = sin (Real.pi * z) / Real.pi := by
  unfold f
  rw [← mul_inv, Complex.Gamma_mul_Gamma_one_sub, inv_div]

lemma S0 (z : ℂ) : HasDerivAt (fun z : ℂ => sin (Real.pi * z) / Real.pi)
    (cos (Real.pi * z)) z := by
  have h := ((Complex.hasDerivAt_sin (Real.pi * z)).comp z
    ((hasDerivAt_id' z).const_mul (Real.pi : ℂ))).div_const (Real.pi : ℂ)
  refine h.congr_deriv ?_
  have := pi_ne
  field_simp

lemma S1 (z : ℂ) : HasDerivAt (fun z : ℂ => cos (Real.pi * z))
    (-(Real.pi * sin (Real.pi * z))) z := by
  have h := (Complex.hasDerivAt_cos (Real.pi * z)).comp z
    ((hasDerivAt_id' z).const_mul (Real.pi : ℂ))
  refine h.congr_deriv ?_
  ring

lemma S2 (z : ℂ) : HasDerivAt (fun z : ℂ => -(Real.pi * sin (Real.pi * z)))
    (-(Real.pi ^ 2 * cos (Real.pi * z))) z := by
  have h := ((((Complex.hasDerivAt_sin (Real.pi * z)).comp z
    ((hasDerivAt_id' z).const_mul (Real.pi : ℂ)))).const_mul (Real.pi : ℂ)).neg
  refine h.congr_deriv ?_
  ring

lemma B1 (z : ℂ) : d1 z * f (1 - z) - f z * d1 (1 - z) = cos (Real.pi * z) := by
  have h := uniq B0 ((hf z).mul ((hf (1 - z)).comp_const_sub 1 z)) (S0 z)
  beta_reduce at h
  linear_combination h

lemma B2 (z : ℂ) : d2 z * f (1 - z) - 2 * (d1 z * d1 (1 - z)) + f z * d2 (1 - z)
    = -(Real.pi * sin (Real.pi * z)) := by
  have h := uniq B1 (((h1 z).mul ((hf (1 - z)).comp_const_sub 1 z)).sub
    ((hf z).mul ((h1 (1 - z)).comp_const_sub 1 z))) (S1 z)
  beta_reduce at h
  linear_combination h

lemma B3 (z : ℂ) : d3 z * f (1 - z) - 3 * (d2 z * d1 (1 - z)) + 3 * (d1 z * d2 (1 - z))
    - f z * d3 (1 - z) = -(Real.pi ^ 2 * cos (Real.pi * z)) := by
  have h := uniq B2 ((((h2 z).mul ((hf (1 - z)).comp_const_sub 1 z)).sub
    ((((h1 z).mul ((h1 (1 - z)).comp_const_sub 1 z))).const_mul 2)).add
    ((hf z).mul ((h2 (1 - z)).comp_const_sub 1 z))) (S2 z)
  beta_reduce at h
  linear_combination h

/-! ### Values -/

lemma f_zero : f 0 = 0 := by simpa using A0 0

lemma f_one : f 1 = 1 := by simp [f, Complex.Gamma_one]

lemma d1_zero : d1 0 = 1 := by
  have h := A1 0
  simp only [zero_add, zero_mul, add_zero] at h
  rw [h, f_one]

lemma d1_one : d1 1 = (Real.eulerMascheroniConstant : ℂ) := by
  have h : HasDerivAt f (-(-(Real.eulerMascheroniConstant : ℂ)) / (Gamma 1) ^ 2) 1 :=
    Complex.hasDerivAt_Gamma_one.inv (by simp [Complex.Gamma_one])
  have h' := (hf 1).unique h
  rw [h', Complex.Gamma_one]
  simp

lemma d2_zero : d2 0 = 2 * (Real.eulerMascheroniConstant : ℂ) := by
  have h := A2 0
  simp only [zero_add, zero_mul, add_zero] at h
  rw [h, d1_one]

lemma d3_zero : d3 0 = 3 * d2 1 := by
  have h := A3 0
  simp only [zero_add, zero_mul, add_zero] at h
  exact h

lemma d2_one : d2 1 = (Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 6 := by
  have h := B3 0
  simp only [sub_zero, mul_zero, Complex.cos_zero, mul_one] at h
  rw [f_zero, f_one, d1_zero, d1_one, d2_zero, d3_zero] at h
  linear_combination h / 6

end Mo172342

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  have e0 : iteratedDeriv 0 (fun z : ℂ => (Complex.Gamma z)⁻¹) = Mo172342.f :=
    iteratedDeriv_zero
  have e1 : iteratedDeriv 1 (fun z : ℂ => (Complex.Gamma z)⁻¹) = Mo172342.d1 :=
    iteratedDeriv_one
  have e2 : iteratedDeriv 2 (fun z : ℂ => (Complex.Gamma z)⁻¹) = Mo172342.d2 := by
    rw [iteratedDeriv_succ, e1]; rfl
  have e3 : iteratedDeriv 3 (fun z : ℂ => (Complex.Gamma z)⁻¹) = Mo172342.d3 := by
    rw [iteratedDeriv_succ, e2]; rfl
  rw [e0, e1, e2, e3, Mo172342.f_zero, Mo172342.d1_zero, Mo172342.d2_zero,
    Mo172342.d3_zero, Mo172342.d2_one]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · norm_num [Nat.factorial]
  · norm_num [Nat.factorial]
    ring
