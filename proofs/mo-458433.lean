import OMAStatements.S_mo_458433

-- Problem: Distribution of waiting time conditioned on a fixed time length
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_458433.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Fab458433
open OMA.S_mo_458433

theorem tick_zero_of_lt (pA pB : ℝ) :
    ∀ (n : ℕ) (b : Bool) (c : ℕ), n < c → tickMass pA pB n b c = 0 := by
  intro n
  induction n with
  | zero =>
    intro b c h
    cases c with
    | zero => omega
    | succ c => simp [tickMass]
  | succ n ih =>
    intro b c h
    cases c with
    | zero => omega
    | succ c =>
      rw [tickMass, ih b (c + 1) (by omega), ih (!b) c (by omega)]
      ring

theorem tick_sum (pA pB : ℝ) :
    ∀ (n : ℕ) (b : Bool), ∑ c ∈ Finset.range (n + 1), tickMass pA pB n b c = 1 := by
  intro n
  induction n with
  | zero => intro b; simp [tickMass]
  | succ n ih =>
    intro b
    rw [Finset.sum_range_succ']
    simp only [tickMass]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih (!b)]
    have h1 := ih b
    rw [Finset.sum_range_succ'] at h1
    have h2 : ∑ c ∈ Finset.range (n + 1), tickMass pA pB n b (c + 1) =
        ∑ c ∈ Finset.range n, tickMass pA pB n b (c + 1) := by
      rw [Finset.sum_range_succ, tick_zero_of_lt pA pB n b (n + 1) (by omega), add_zero]
    rw [h2]
    linear_combination (1 - chance pA pB b) * h1

theorem run_def (pA pB : ℝ) (c : ℕ) (b : Bool) (f : ℕ) :
    runMass pA pB (c + 1) b f = chance pA pB b * ∑ j ∈ Finset.range (f + 1),
        (1 - chance pA pB b) ^ j * runMass pA pB c (!b) (f - j) := by
  rw [runMass]

theorem run_succ (pA pB : ℝ) (c : ℕ) (b : Bool) (f : ℕ) :
    runMass pA pB (c + 1) b (f + 1) =
      (1 - chance pA pB b) * runMass pA pB (c + 1) b f +
        chance pA pB b * runMass pA pB c (!b) (f + 1) := by
  have h : ∑ j ∈ Finset.range (f + 1),
        (1 - chance pA pB b) ^ (j + 1) * runMass pA pB c (!b) (f + 1 - (j + 1)) =
      (1 - chance pA pB b) * ∑ j ∈ Finset.range (f + 1),
        (1 - chance pA pB b) ^ j * runMass pA pB c (!b) (f - j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_sub_add_right]
    ring
  rw [run_def pA pB c b (f + 1), run_def pA pB c b f, Finset.sum_range_succ', h]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  ring

theorem tick_eq_run (pA pB : ℝ) :
    ∀ (n : ℕ) (b : Bool) (c : ℕ), c ≤ n →
      tickMass pA pB n b c = runMass pA pB c b (n - c) := by
  intro n
  induction n with
  | zero =>
    intro b c h
    have hc : c = 0 := by omega
    subst hc
    simp [tickMass, runMass]
  | succ n ih =>
    intro b c h
    cases c with
    | zero =>
      rw [tickMass, ih b 0 (by omega)]
      simp only [runMass, Nat.sub_zero]
      rw [pow_succ]
      ring
    | succ c =>
      rw [tickMass]
      rcases Nat.lt_or_ge c n with hlt | hge
      · obtain ⟨f, hf⟩ : ∃ f, n = c + 1 + f := ⟨n - (c + 1), by omega⟩
        rw [ih b (c + 1) (by omega), ih (!b) c (by omega)]
        have e1 : n - (c + 1) = f := by omega
        have e2 : n - c = f + 1 := by omega
        have e3 : n + 1 - (c + 1) = f + 1 := by omega
        rw [e1, e2, e3, run_succ]
      · have hc : c = n := by omega
        rw [tick_zero_of_lt pA pB n b (c + 1) (by omega), ih (!b) c (by omega)]
        have e2 : n - c = 0 := by omega
        have e3 : n + 1 - (c + 1) = 0 := by omega
        rw [e2, e3, run_def]
        simp

theorem tick_bd (pA pB : ℝ) (hA : 0 ≤ pA ∧ pA ≤ 1) (hB : 0 ≤ pB ∧ pB ≤ 1) :
    ∀ (n : ℕ) (b : Bool) (c : ℕ),
      0 ≤ tickMass pA pB n b c ∧ tickMass pA pB n b c ≤ 1 := by
  have hch : ∀ b, 0 ≤ chance pA pB b ∧ chance pA pB b ≤ 1 := by
    intro b
    cases b
    · simpa [chance] using hB
    · simpa [chance] using hA
  intro n
  induction n with
  | zero =>
    intro b c
    cases c <;> simp [tickMass]
  | succ n ih =>
    intro b c
    obtain ⟨h0, h1⟩ := hch b
    have h1n : 0 ≤ 1 - chance pA pB b := by linarith
    cases c with
    | zero =>
      rw [tickMass]
      obtain ⟨a0, a1⟩ := ih b 0
      have := mul_nonneg h1n a0
      have := mul_le_mul_of_nonneg_left a1 h1n
      constructor <;> linarith
    | succ c =>
      rw [tickMass]
      obtain ⟨a0, a1⟩ := ih b (c + 1)
      obtain ⟨b0, b1⟩ := ih (!b) c
      have := mul_nonneg h1n a0
      have := mul_le_mul_of_nonneg_left a1 h1n
      have := mul_nonneg h0 b0
      have := mul_le_mul_of_nonneg_left b1 h0
      constructor <;> linarith

theorem part1 (R rate T : ℝ) (hR : R ≠ 0) :
    ∑' n : ℕ, poissonMass R T n * (1 - rate / R) ^ n = Real.exp (-(rate * T)) := by
  have h : ∀ n : ℕ, poissonMass R T n * (1 - rate / R) ^ n =
      Real.exp (-(R * T)) * ((R * T - rate * T) ^ n / (n.factorial : ℝ)) := by
    intro n
    have e : R * T - rate * T = R * T * (1 - rate / R) := by field_simp
    rw [e, mul_pow, poissonMass]
    ring
  have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (R * T - rate * T)
  rw [← Real.exp_eq_exp_ℝ] at hs
  simp_rw [h]
  rw [tsum_mul_left, hs.tsum_eq, ← Real.exp_add]
  congr 1
  ring

theorem part3 (rateA rateB T : ℝ) (a b : ℕ) (hA : 0 < rateA) (hB : 0 < rateB) (hT : 0 ≤ T) :
    Summable (jointTerm rateA rateB T a b) ∧
      (∑' n : ℕ, jointTerm rateA rateB T a b n) =
        if a = b ∨ a = b + 1 then
          ∑' n : ℕ, if a + b ≤ n then
            poissonMass (rateA + rateB) T n *
              runMass (rateA / (rateA + rateB)) (rateB / (rateA + rateB)) (a + b) true
                (n - (a + b))
          else 0
        else 0 := by
  by_cases hab : a = b ∨ a = b + 1
  · have hR : 0 < rateA + rateB := by linarith
    have hpA : 0 ≤ rateA / (rateA + rateB) ∧ rateA / (rateA + rateB) ≤ 1 :=
      ⟨div_nonneg hA.le hR.le, (div_le_one hR).2 (by linarith)⟩
    have hpB : 0 ≤ rateB / (rateA + rateB) ∧ rateB / (rateA + rateB) ≤ 1 :=
      ⟨div_nonneg hB.le hR.le, (div_le_one hR).2 (by linarith)⟩
    have hjt : ∀ n, jointTerm rateA rateB T a b n =
        poissonMass (rateA + rateB) T n *
          tickMass (rateA / (rateA + rateB)) (rateB / (rateA + rateB)) n true (a + b) := by
      intro n
      simp only [jointTerm, if_pos hab]
    have hpn : ∀ n, 0 ≤ poissonMass (rateA + rateB) T n := by
      intro n
      unfold poissonMass
      positivity
    constructor
    · have hsum : Summable (fun n : ℕ => poissonMass (rateA + rateB) T n) := by
        have h0 := (Real.summable_pow_div_factorial ((rateA + rateB) * T)).mul_left
          (Real.exp (-((rateA + rateB) * T)))
        refine h0.congr ?_
        intro n
        simp only [poissonMass]
        ring
      refine Summable.of_nonneg_of_le ?_ ?_ hsum
      · intro n
        rw [hjt]
        exact mul_nonneg (hpn n) (tick_bd _ _ hpA hpB n true (a + b)).1
      · intro n
        rw [hjt]
        have := mul_le_mul_of_nonneg_left (tick_bd _ _ hpA hpB n true (a + b)).2 (hpn n)
        linarith
    · rw [if_pos hab]
      apply tsum_congr
      intro n
      rw [hjt]
      by_cases h : a + b ≤ n
      · rw [if_pos h, tick_eq_run _ _ _ _ _ h]
      · rw [if_neg h, tick_zero_of_lt _ _ _ _ _ (by omega), mul_zero]
  · have hjt : ∀ n, jointTerm rateA rateB T a b n = 0 := by
      intro n
      simp only [jointTerm, if_neg hab]
    have hfun : jointTerm rateA rateB T a b = fun _ => 0 := funext hjt
    rw [hfun, if_neg hab]
    exact ⟨summable_zero, tsum_zero⟩

end Fab458433

theorem OMA.solution : type_of% @OMA.S_mo_458433.main := by
  refine ⟨fun R rate T hR => Fab458433.part1 R rate T hR,
    fun pA pB n isA => Fab458433.tick_sum pA pB n isA, ?_⟩
  intro rateA rateB T a b hA hB hT
  exact Fab458433.part3 rateA rateB T a b hA hB hT
