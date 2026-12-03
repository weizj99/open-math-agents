import OMAStatements.S_mo_331201

-- Problem: Trying to understand why Eisenstein series is well defined
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_331201.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS331201

/-- Left translation by a rational point of `P` does not change `H`. -/
theorem H_invariant {G A : Type*} [Group G] [Group A] (i : G →* A)
    (P : Subgroup G) (B K : Subgroup A) (j : P →* B)
    (hj : ∀ p : P, (j p : A) = i p)
    (iw : ∀ a : A, ∃ b : B, ∃ k : K, a = (b : A) * k)
    {X : Type*} (χ : X → P →* ℚˣ) (normχ : X → B →* ℝ)
    (rat : ∀ c p, normχ c (j p) =
      (∏ w : NumberField.InfinitePlace ℚ, w (χ c p : ℚ) ^ w.mult) *
        ∏ᶠ w : NumberField.FinitePlace ℚ, w (χ c p : ℚ))
    (H : A → X → ℝ)
    (height : ∀ (b : B) (k : K) c, H ((b : A) * k) c = Real.log (normχ c b))
    (x : A) (p : P) (g : G) :
    H (i ((p : G) * g) * x) = H (i g * x) := by
  obtain ⟨b, k, hbk⟩ := iw (i g * x)
  funext c
  have h1 : i ((p : G) * g) * x = ((j p * b : B) : A) * k := by
    rw [map_mul, mul_assoc, hbk, Subgroup.coe_mul, hj, mul_assoc]
  have hne : ((χ c p : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  rw [h1, height, hbk, height, map_mul, rat, NumberField.prod_abs_eq_one hne, one_mul]

end LTS331201

theorem OMA.solution : type_of% @OMA.S_mo_331201.main := by
  intro G A _ _ i P B K j hj iw X χ normχ rat H height pairing x
  have key := LTS331201.H_invariant i P B K j hj iw χ normχ rat H height x
  refine ⟨Quotient.lift (fun g => Real.exp (pairing (H (i g * x)))) ?_, fun g => rfl, ?_⟩
  · intro a b hab
    have hab' : b * a⁻¹ ∈ P := QuotientGroup.rightRel_apply.mp hab
    have h : H (i (b * a⁻¹ * a) * x) = H (i a * x) := key ⟨b * a⁻¹, hab'⟩ a
    rw [inv_mul_cancel_right] at h
    exact (congrArg (fun t => Real.exp (pairing t)) h).symm
  · intro F hF
    funext q
    induction q using Quotient.inductionOn with
    | _ g => exact hF g
