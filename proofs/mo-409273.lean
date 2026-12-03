import OMAStatements.S_mo_409273

-- Problem: Birkhoff ergodic theorem for ergodic Markov processes
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_409273.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO409273
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_409273
open scoped ENNReal Topology

lemma past_zero {Ω M : Type*} (X : ℕ → Ω → M) (A : ℕ → Set M) :
    past X A 0 = univ := by
  ext w
  simp [past]

lemma past_succ {Ω M : Type*} (X : ℕ → Ω → M) (A : ℕ → Set M) (n : ℕ) :
    past X A (n + 1) = past X A n ∩ (X n) ⁻¹' (A n) := by
  ext w
  simp only [past, mem_setOf_eq, mem_inter_iff, mem_preimage]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h n (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact h1 i h
    · subst h
      exact h2

lemma measurableSet_past {Ω M : Type*} [MeasurableSpace M] (m : MeasurableSpace Ω)
    (X : ℕ → Ω → M) (A : ℕ → Set M) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ)
    (hX : ∀ i < n, Measurable[m] (X i)) : MeasurableSet[m] (past X A n) := by
  induction n with
  | zero => rw [past_zero]; exact MeasurableSet.univ
  | succ n ih =>
    rw [past_succ]
    exact (ih fun i hi => hX i (by omega)).inter (hX n (by omega) (hA n))

lemma key {M Ω : Type*} [MeasurableSpace M] [mΩ : MeasurableSpace Ω]
    (K : Kernel M M) (L : Kernel M Ω) [IsMarkovKernel L] (F : Filtration ℕ mΩ)
    (X : ℕ → Ω → M) (hX : ∀ n, Measurable[F n] (X n))
    (hstart : ∀ x, ∀ᵐ w ∂L x, X 0 w = x)
    (hmarkov : ∀ x n (B : Set Ω), MeasurableSet[F n] B → ∀ g : M → ℝ≥0∞, Measurable g →
      (∫⁻ w in B, g (X (n+1) w) ∂L x) = ∫⁻ w in B, (∫⁻ y, g y ∂K (X n w)) ∂L x)
    (A : ℕ → Set M) (hA : ∀ i, MeasurableSet (A i)) :
    ∀ n (g : M → ℝ≥0∞), Measurable g → ∀ x,
      ∫⁻ w in past X A n, g (X n w) ∂L x = backward K A n g x := by
  have hXm : ∀ i, Measurable (X i) := fun i => (hX i).mono (F.le i) le_rfl
  intro n
  induction n with
  | zero =>
    intro g hg x
    rw [past_zero, Measure.restrict_univ]
    have h1 : ∫⁻ w, g (X 0 w) ∂L x = ∫⁻ _w, g x ∂L x :=
      lintegral_congr_ae ((hstart x).mono fun w hw => by simp only [hw])
    rw [h1]
    simp [backward]
  | succ n ih =>
    intro g hg x
    have hFn : MeasurableSet[F n] (past X A (n + 1)) :=
      measurableSet_past (F n) X A hA (n + 1) fun i hi =>
        (hX i).mono (F.mono (by omega)) le_rfl
    rw [hmarkov x n _ hFn g hg]
    have hg' : Measurable ((A n).indicator (fun x => ∫⁻ y, g y ∂K x)) :=
      (hg.lintegral_kernel).indicator (hA n)
    have hb : backward K A (n + 1) g = backward K A n
        ((A n).indicator (fun x => ∫⁻ y, g y ∂K x)) := rfl
    rw [hb, ← ih _ hg' x, past_succ]
    have hP : MeasurableSet (past X A n) :=
      measurableSet_past mΩ X A hA n fun i _ => hXm i
    have hPI : MeasurableSet (past X A n ∩ (X n) ⁻¹' (A n)) := hP.inter (hXm n (hA n))
    rw [← lintegral_indicator hPI, ← lintegral_indicator hP]
    refine lintegral_congr fun w => ?_
    by_cases h1 : w ∈ past X A n
    · by_cases h2 : X n w ∈ A n
      · have : w ∈ past X A n ∩ (X n) ⁻¹' (A n) := ⟨h1, h2⟩
        simp [indicator_of_mem, this, h1, h2]
      · have : w ∉ past X A n ∩ (X n) ⁻¹' (A n) := fun h => h2 h.2
        simp [indicator_of_notMem, indicator_of_mem, this, h1, h2]
    · have : w ∉ past X A n ∩ (X n) ⁻¹' (A n) := fun h => h1 h.1
      simp [indicator_of_notMem, this, h1]

end MO409273

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_409273 in
theorem OMA.solution : type_of% @OMA.S_mo_409273.main := by
  intro M Ω _ _ _ _ _ mΩ μ _ K _ hstat herg L _ F X hX hstart hmarkov Q _ hcan f hf hQ
  have hXm : ∀ i, Measurable (X i) := fun i => (hX i).mono (F.le i) le_rfl
  have hφ : Measurable (fun w (i : ℕ) => X i w) := measurable_pi_lambda _ hXm
  have hprob : IsProbabilityMeasure (μ.bind L) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ L.measurable.aemeasurable]
    simp
  have hν : IsProbabilityMeasure ((μ.bind L).map (fun w (i : ℕ) => X i w)) :=
    Measure.isProbabilityMeasure_map hφ.aemeasurable
  have heq := hcan _ hν (by
    intro A hA n
    have hPc : MeasurableSet (past (fun i (p : ℕ → M) => p i) A n) :=
      MO409273.measurableSet_past _ _ A hA n fun i _ => measurable_pi_apply i
    have hP : MeasurableSet (past X A n) :=
      MO409273.measurableSet_past mΩ X A hA n fun i _ => hXm i
    have hpre : (fun w (i : ℕ) => X i w) ⁻¹' (past (fun i (p : ℕ → M) => p i) A n)
        = past X A n := rfl
    rw [Measure.map_apply hφ hPc, hpre, Measure.bind_apply hP L.measurable.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [← MO409273.key K L F X hX hstart hmarkov A hA n (fun _ => 1) measurable_const x]
    simp)
  rw [← heq] at hQ
  exact ae_of_ae_map hφ.aemeasurable hQ
