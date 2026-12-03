import OMAStatements.S_mo_428037

-- Problem: Entropy of a sequence
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_428037.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Set.Card.Arithmetic

namespace FactorComplexity

open OMA.S_mo_428037

/-- The set of length-`k` words occurring in `σ`. -/
def words (σ : ℕ → Bool) (k : ℕ) : Set (Fin k → Bool) :=
  {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}

theorem f_eq (σ : ℕ → Bool) (k : ℕ) : f σ k = (words σ k).ncard := rfl

theorem f_pos (σ : ℕ → Bool) (k : ℕ) : 0 < f σ k := by
  rw [f_eq, Set.ncard_pos (Set.toFinite _)]
  exact ⟨fun i => σ (0 + i), 0, fun i => rfl⟩

/-- Submultiplicativity: a word of length `m + n` is determined by its prefix and suffix. -/
theorem f_add_le (σ : ℕ → Bool) (m n : ℕ) : f σ (m + n) ≤ f σ m * f σ n := by
  rw [f_eq, f_eq, f_eq, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn
    (fun w : Fin (m + n) → Bool => (fun i => w (Fin.castAdd n i), fun j => w (Fin.natAdd m j)))
    ?_ ?_ (Set.toFinite _)
  · rintro w ⟨n0, hw⟩
    refine ⟨⟨n0, fun i => ?_⟩, ⟨n0 + m, fun j => ?_⟩⟩
    · simp [hw]
    · simp [hw, Nat.add_assoc]
  · intro w _ w' _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext i
    induction i using Fin.addCases with
    | left i => exact congrFun h1 i
    | right j => exact congrFun h2 j

theorem subadditive_logb (σ : ℕ → Bool) :
    Subadditive (fun k : ℕ => Real.logb 2 (f σ k)) := by
  intro m n
  have hm : (0 : ℝ) < f σ m := by exact_mod_cast f_pos σ m
  have hn : (0 : ℝ) < f σ n := by exact_mod_cast f_pos σ n
  have hmn : (0 : ℝ) < f σ (m + n) := by exact_mod_cast f_pos σ (m + n)
  have hle : (f σ (m + n) : ℝ) ≤ f σ m * f σ n := by exact_mod_cast f_add_le σ m n
  calc Real.logb 2 (f σ (m + n)) ≤ Real.logb 2 (f σ m * f σ n) :=
        Real.logb_le_logb_of_le (by norm_num) hmn hle
    _ = Real.logb 2 (f σ m) + Real.logb 2 (f σ n) := Real.logb_mul hm.ne' hn.ne'

end FactorComplexity

theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  have hsub := FactorComplexity.subadditive_logb σ
  have hbdd : BddBelow (Set.range fun n : ℕ => Real.logb 2 (OMA.S_mo_428037.f σ n) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : (1 : ℝ) ≤ OMA.S_mo_428037.f σ n := by
      exact_mod_cast FactorComplexity.f_pos σ n
    exact div_nonneg (Real.logb_nonneg (by norm_num) h1) (Nat.cast_nonneg n)
  exact ⟨hsub.lim, hsub.tendsto_lim hbdd⟩
