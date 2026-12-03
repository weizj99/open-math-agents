import OMAStatements.S_mo_318806

-- Problem: Are there any continuous-time stochastic processes in which transition probabilities are discontinuous functions over time?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_318806.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace ResetSwitch

/-- Identity before/after the reset time 1, the uniform matrix across it. -/
noncomputable def P (s t : ℝ) (i j : Bool) : ℝ :=
  if s < 1 ∧ 1 ≤ t then 1 / 2 else if i = j then 1 else 0

theorem P_cross {s t : ℝ} (h1 : s < 1) (h2 : 1 ≤ t) (i j : Bool) : P s t i j = 1 / 2 := by
  unfold P; rw [if_pos ⟨h1, h2⟩]

theorem P_id {s t : ℝ} (h : ¬ (s < 1 ∧ 1 ≤ t)) (i j : Bool) :
    P s t i j = if i = j then 1 else 0 := by
  unfold P; rw [if_neg h]

theorem ck (s u t : ℝ) (hsu : s ≤ u) (hut : u ≤ t) (i j : Bool) :
    P s t i j = ∑ k : Bool, P s u i k * P u t k j := by
  rw [Fintype.sum_bool]
  by_cases hs : s < 1
  · by_cases ht : 1 ≤ t
    · rw [P_cross hs ht]
      by_cases hu : u < 1
      · have h : ¬ (s < 1 ∧ 1 ≤ u) := fun h => by linarith [h.2]
        rw [P_id h, P_id h, P_cross hu ht, P_cross hu ht]
        cases i <;> simp
      · have hu' : 1 ≤ u := not_lt.mp hu
        have h : ¬ (u < 1 ∧ 1 ≤ t) := fun h => hu h.1
        rw [P_cross hs hu', P_cross hs hu', P_id h, P_id h]
        cases j <;> simp
    · have h1 : ¬ (s < 1 ∧ 1 ≤ t) := fun h => ht h.2
      have h2 : ¬ (s < 1 ∧ 1 ≤ u) := fun h => ht (le_trans h.2 hut)
      have h3 : ¬ (u < 1 ∧ 1 ≤ t) := fun h => ht h.2
      rw [P_id h1, P_id h2, P_id h2, P_id h3, P_id h3]
      cases i <;> cases j <;> simp
  · have h1 : ¬ (s < 1 ∧ 1 ≤ t) := fun h => hs h.1
    have h2 : ¬ (s < 1 ∧ 1 ≤ u) := fun h => hs h.1
    have h3 : ¬ (u < 1 ∧ 1 ≤ t) := fun h => hs (lt_of_le_of_lt hsu h.1)
    rw [P_id h1, P_id h2, P_id h2, P_id h3, P_id h3]
    cases i <;> cases j <;> simp

theorem not_cont : ¬ ContinuousAt (fun t => P 0 t false true) 1 := by
  intro h
  rw [Metric.continuousAt_iff] at h
  obtain ⟨δ, hδ, hd⟩ := h (1 / 4) (by norm_num)
  have h1 : dist (1 - δ / 2) (1 : ℝ) < δ := by
    rw [Real.dist_eq]
    have : (1 - δ / 2 - 1 : ℝ) = -(δ / 2) := by ring
    rw [this, abs_neg, abs_of_pos (by linarith)]
    linarith
  have h2 := hd h1
  have e1 : P 0 (1 - δ / 2) false true = 0 := by
    rw [P_id (fun h => by linarith [h.2])]; simp
  have e2 : P 0 1 false true = 1 / 2 := P_cross (by norm_num) le_rfl _ _
  simp only [e1, e2, Real.dist_eq] at h2
  norm_num at h2

end ResetSwitch

theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  refine ⟨ResetSwitch.P, ?_, ?_, ?_, ?_, ResetSwitch.not_cont⟩
  · intro s t _ i j
    unfold ResetSwitch.P
    split_ifs <;> norm_num
  · intro s t _ i
    rw [Fintype.sum_bool]
    by_cases h : s < 1 ∧ 1 ≤ t
    · rw [ResetSwitch.P_cross h.1 h.2, ResetSwitch.P_cross h.1 h.2]; norm_num
    · rw [ResetSwitch.P_id h, ResetSwitch.P_id h]
      cases i <;> simp
  · intro t i j
    exact ResetSwitch.P_id (fun h => by linarith [h.1, h.2]) i j
  · intro s u t hsu hut i j
    exact ResetSwitch.ck s u t hsu hut i j
