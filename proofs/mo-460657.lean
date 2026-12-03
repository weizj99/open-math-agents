import OMAStatements.S_mo_460657

-- Problem: An almost complex structure on $\Bbb S^n$ induces a cross product on $\Bbb R^{n+1}$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_460657.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

/-!
Disproof of mo-460657. On `S^2` take the standard structure `v ↦ x × v` conjugated by the
tangent shear `v ↦ v + ⟪e, v⟫ (x × e)`, `e = x × k`. The result is a polynomial (hence
smooth) almost complex structure that is not an isometry on tangent planes, while any
cross product satisfies `‖x × v‖ = ‖v‖` for unit `x ⟂ v`.
-/

namespace Mo460657

open scoped InnerProductSpace

/-- `⟪e, v⟫` with `e = x × k = (b, -a, 0)`. -/
def al (a b p q : ℝ) : ℝ := b * p - a * q

/-- `-⟪w, v⟫ + ⟪e, e⟫ ⟪e, v⟫` with `w = x × e = (a c, b c, -(a^2+b^2))`. -/
def be (a b c p q r : ℝ) : ℝ :=
  -(a * c * p + b * c * q - (a ^ 2 + b ^ 2) * r) + (a ^ 2 + b ^ 2) * (b * p - a * q)

def J0 (a b c p q r : ℝ) : ℝ := (b * r - c * q) + al a b p q * b + be a b c p q r * (a * c)
def J1 (a b c p q r : ℝ) : ℝ := (c * p - a * r) + al a b p q * (-a) + be a b c p q r * (b * c)
def J2 (a b c p q r : ℝ) : ℝ := (a * q - b * p) + be a b c p q r * (-(a ^ 2 + b ^ 2))

abbrev E3 := EuclideanSpace ℝ (Fin (2 + 1))

/-- The linear map `J x`. -/
def Jlin (x : E3) : E3 →ₗ[ℝ] E3 where
  toFun v := !₂[J0 (x 0) (x 1) (x 2) (v 0) (v 1) (v 2),
                J1 (x 0) (x 1) (x 2) (v 0) (v 1) (v 2),
                J2 (x 0) (x 1) (x 2) (v 0) (v 1) (v 2)]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [J0, J1, J2, al, be] <;> ring
  map_smul' t v := by
    ext i
    fin_cases i <;> simp [J0, J1, J2, al, be] <;> ring

/-- The counterexample field. -/
noncomputable def Jc (x : E3) : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap (Jlin x)

lemma Jc_apply0 (x v : E3) : Jc x v 0 = J0 (x 0) (x 1) (x 2) (v 0) (v 1) (v 2) := by
  simp [Jc, Jlin]

lemma Jc_apply1 (x v : E3) : Jc x v 1 = J1 (x 0) (x 1) (x 2) (v 0) (v 1) (v 2) := by
  simp [Jc, Jlin]

lemma Jc_apply2 (x v : E3) : Jc x v 2 = J2 (x 0) (x 1) (x 2) (v 0) (v 1) (v 2) := by
  simp [Jc, Jlin]

lemma coord_contDiff (n : WithTop ℕ∞) (i : Fin (2 + 1)) :
    ContDiff ℝ n (fun x : E3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma Jc_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n Jc := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_euclidean]
  have h0 := coord_contDiff n 0
  have h1 := coord_contDiff n 1
  have h2 := coord_contDiff n 2
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Jc_apply0, J0, al, be]
    fun_prop
  · simp only [Fin.mk_one, Jc_apply1, J1, al, be]
    fun_prop
  · simp only [Fin.reduceFinMk, Jc_apply2, J2, be]
    fun_prop

lemma inner3 (x v : E3) : ⟪x, v⟫_ℝ = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := by
  simp [inner, Fin.sum_univ_three]
  ring

lemma Jc_ac : OMA.S_mo_460657.IsAlmostComplexOnSphere 2 Jc := by
  intro x hx v hv
  have hN : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := inner3 x x
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hx] at h
    nlinarith [h]
  rw [inner3] at hv
  refine ⟨?_, ?_⟩
  · rw [inner3, Jc_apply0, Jc_apply1, Jc_apply2]
    simp only [J0, J1, J2, al, be]
    ring
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Jc_apply0, Jc_apply1, Jc_apply2, PiLp.neg_apply]
      linear_combination (norm := (simp only [J0, J1, J2, al, be]; ring1)) (x 0) * hv
        - (v 0 + al (x 0) (x 1) (v 0) (v 1) * (x 0 * x 2)
            + be (x 0) (x 1) (x 2) (v 0) (v 1) (v 2) * (x 1)
            + (x 0 ^ 2 + x 1 ^ 2) * be (x 0) (x 1) (x 2) (v 0) (v 1) (v 2) * (x 0 * x 2)) * hN
    · simp only [Fin.mk_one, Jc_apply0, Jc_apply1, Jc_apply2, PiLp.neg_apply]
      linear_combination (norm := (simp only [J0, J1, J2, al, be]; ring1)) (x 1) * hv
        - (v 1 + al (x 0) (x 1) (v 0) (v 1) * (x 1 * x 2)
            + be (x 0) (x 1) (x 2) (v 0) (v 1) (v 2) * (-(x 0))
            + (x 0 ^ 2 + x 1 ^ 2) * be (x 0) (x 1) (x 2) (v 0) (v 1) (v 2) * (x 1 * x 2)) * hN
    · simp only [Fin.reduceFinMk, Jc_apply0, Jc_apply1, Jc_apply2, PiLp.neg_apply]
      linear_combination (norm := (simp only [J0, J1, J2, al, be]; ring1)) (x 2) * hv
        - (v 2 + al (x 0) (x 1) (v 0) (v 1) * (-(x 0 ^ 2 + x 1 ^ 2))
            + (x 0 ^ 2 + x 1 ^ 2) * be (x 0) (x 1) (x 2) (v 0) (v 1) (v 2)
              * (-(x 0 ^ 2 + x 1 ^ 2))) * hN

lemma normsq3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  ring

end Mo460657

open Mo460657 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460657.main) := by
  intro h
  obtain ⟨c, ⟨-, -, hn⟩, hc⟩ := h 2 Jc (Jc_contDiff _) Jc_ac
  have hx : (!₂[1, 0, 0] : E3) ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h1 : ‖(!₂[1, 0, 0] : E3)‖ ^ 2 = 1 := by
      rw [normsq3]
      simp
    nlinarith [norm_nonneg (!₂[1, 0, 0] : E3)]
  have h1 := hc !₂[1, 0, 0] hx !₂[0, 1, 0] (by rw [inner3]; simp)
  have h2 := hn !₂[1, 0, 0] !₂[0, 1, 0]
  rw [h1, normsq3, normsq3, normsq3, inner3, Jc_apply0, Jc_apply1, Jc_apply2] at h2
  simp [J0, J1, J2, al, be] at h2
