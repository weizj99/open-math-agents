import OMAStatements.S_mo_270592

-- Problem: Is there an anti-commutator analog of Zassenhaus formula?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_270592.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo270592

open Finset

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

lemma mulLeft_pow_apply (A X : 𝔸) (m : ℕ) :
    ((LinearMap.mulLeft ℝ A) ^ m) X = A ^ m * X := by
  induction m generalizing X with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [pow_succ, mul_assoc]

lemma mulRight_pow_apply (A X : 𝔸) (m : ℕ) :
    ((LinearMap.mulRight ℝ A) ^ m) X = X * A ^ m := by
  induction m generalizing X with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp [pow_succ', mul_assoc]

lemma iter_eq (A B : 𝔸) (n : ℕ) :
    (fun X => X * A + A * X)^[n] B
      = ∑ k ∈ range (n + 1), (n.choose k : ℝ) • (A ^ k * B * A ^ (n - k)) := by
  have h1 : (fun X : 𝔸 => X * A + A * X)
      = ⇑(LinearMap.mulLeft ℝ A + LinearMap.mulRight ℝ A) := by
    funext X
    simp [add_comm]
  rw [h1, ← Module.End.pow_apply, (LinearMap.commute_mulLeft_right A A).add_pow,
    LinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [← nsmul_eq_mul', LinearMap.smul_apply, Module.End.mul_apply, mulLeft_pow_apply,
    mulRight_pow_apply, Nat.cast_smul_eq_nsmul, mul_assoc]

end Mo270592

theorem OMA.solution : type_of% @OMA.S_mo_270592.main := by
  intro 𝔸 _ _ _ A B
  set f : ℕ → 𝔸 := fun i => ((i.factorial : ℝ)⁻¹) • A ^ i with hf
  have hfn : Summable fun i => ‖f i‖ := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  have hfB : Summable fun i => ‖f i * B‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_mul_le _ _)
      (hfn.mul_right _)
  have hexp : NormedSpace.exp A = ∑' i, f i := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  have hterm : ∀ n, ((n.factorial : ℝ)⁻¹) • (fun X => X * A + A * X)^[n] B
      = ∑ k ∈ Finset.range (n + 1), (f k * B) * f (n - k) := by
    intro n
    rw [Mo270592.iter_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hf, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    have h2 : ((n.choose k : ℝ)) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    have a1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have a2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have a3 : (n.choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hk').ne'
    rw [← h2]
    field_simp
  have hsum : Summable fun n => ∑ k ∈ Finset.range (n + 1), (f k * B) * f (n - k) :=
    (summable_norm_sum_mul_range_of_summable_norm hfB hfn).of_norm
  have htsum := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hfB hfn
  rw [hfn.of_norm.tsum_mul_right] at htsum
  simp_rw [hterm]
  rw [hexp, htsum]
  exact hsum.hasSum
