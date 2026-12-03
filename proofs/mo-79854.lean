import OMAStatements.S_mo_79854

-- Problem: Random distance matrices
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_79854.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo79854

open MeasureTheory Filter
open scoped Topology

lemma pow_entry_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i j, A i j ≤ c) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ (k + 1)) i j ∧ (A ^ (k + 1)) i j ≤ (m : ℝ) ^ k * c ^ (k + 1) := by
  induction k with
  | zero => intro i j; simpa using ⟨h0 i j, h1 i j⟩
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    constructor
    · exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l).1 (h0 l j)
    · have hb : ∀ l ∈ (Finset.univ : Finset (Fin m)),
          (A ^ (k + 1)) i l * A l j ≤ (m : ℝ) ^ k * c ^ (k + 1) * c := fun l _ =>
        mul_le_mul (ih i l).2 (h1 l j) (h0 l j) ((ih i l).1.trans (ih i l).2)
      calc ∑ l, (A ^ (k + 1)) i l * A l j
          ≤ ∑ _l : Fin m, (m : ℝ) ^ k * c ^ (k + 1) * c := Finset.sum_le_sum hb
        _ = (m : ℝ) ^ (k + 1) * c ^ (k + 1 + 1) := by
          simp [Finset.sum_const]; ring

lemma trace_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i j, A i j ≤ c) (k : ℕ) :
    0 ≤ (A ^ (k + 1)).trace ∧ (A ^ (k + 1)).trace ≤ (m : ℝ) ^ (k + 1) * c ^ (k + 1) := by
  have h := pow_entry_bound A c h0 h1 k
  unfold Matrix.trace
  constructor
  · exact Finset.sum_nonneg fun i _ => (h i i).1
  · calc ∑ i, Matrix.diag (A ^ (k + 1)) i
        ≤ ∑ _i : Fin m, (m : ℝ) ^ k * c ^ (k + 1) :=
          Finset.sum_le_sum fun i _ => (h i i).2
      _ = (m : ℝ) ^ (k + 1) * c ^ (k + 1) := by
          simp [Finset.sum_const]; ring

end Mo79854

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p hint
  have key : ∀ (n : ℕ) (ω : Ω),
      0 ≤ ((OMA.S_mo_79854.scaled (sample ω) (n+1))^(p+1)).trace / ((n+1 : ℕ) : ℝ) ∧
      ((OMA.S_mo_79854.scaled (sample ω) (n+1))^(p+1)).trace / ((n+1 : ℕ) : ℝ)
        ≤ D ^ (p+1) / ((n+1 : ℕ) : ℝ) := by
    intro n ω
    have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
    have hb := Mo79854.trace_bound (OMA.S_mo_79854.scaled (sample ω) (n+1))
      (D / ((n+1 : ℕ) : ℝ))
      (fun i j => by unfold OMA.S_mo_79854.scaled; exact div_nonneg dist_nonneg hn.le)
      (fun i j => by
        unfold OMA.S_mo_79854.scaled
        exact div_le_div_of_nonneg_right (diam _ _) hn.le) p
    constructor
    · exact div_nonneg hb.1 hn.le
    · apply div_le_div_of_nonneg_right _ hn.le
      have e : ((n+1 : ℕ) : ℝ) ^ (p + 1) * (D / ((n+1 : ℕ) : ℝ)) ^ (p + 1) = D ^ (p+1) := by
        rw [← mul_pow, mul_div_cancel₀ _ hn.ne']
      rw [← e]
      exact hb.2
  have hlim : Filter.Tendsto (fun n : ℕ => D ^ (p+1) / ((n+1 : ℕ) : ℝ)) Filter.atTop
      (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (D ^ (p+1))).comp (Filter.tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    exact MeasureTheory.integral_nonneg fun ω => (key n ω).1
  · intro n
    have h := MeasureTheory.integral_mono (hint n)
      (MeasureTheory.integrable_const (D ^ (p+1) / ((n+1 : ℕ) : ℝ)))
      (fun ω => (key n ω).2)
    simpa using h
