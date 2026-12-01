import OMAStatements.S_mo_96347

-- Problem: mo-96347
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_96347.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open OMA.S_mo_96347

namespace MO96347

lemma sum_scale (c : ℝ) (xs : List ℝ) : (xs.map (c * ·)).sum = c * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

lemma entropy_append (xs ys : List ℝ) :
    entropy (xs ++ ys) = entropy xs + entropy ys := by
  induction xs with
  | nil => simp [entropy]
  | cons x xs ih => simp only [List.cons_append, entropy, ih, add_assoc]

lemma entropy_scale (c : ℝ) (hc : 0 < c) (xs : List ℝ)
    (hxs : ∀ x ∈ xs, 0 < x) :
    entropy (xs.map (c * ·)) = c * entropy xs - c * Real.log c * xs.sum := by
  induction xs with
  | nil => simp [entropy]
  | cons x xs ih =>
      have hx : 0 < x := hxs x List.mem_cons_self
      have ht : ∀ y ∈ xs, 0 < y := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, entropy, List.sum_cons]
      rw [Real.log_mul hc.ne' hx.ne', ih ht]
      ring

lemma weights_pos (p : ℝ) (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    ∀ x ∈ weights p n, 0 < x := by
  induction n with
  | zero =>
      intro x hx
      simp only [weights, List.mem_singleton] at hx
      subst x
      exact zero_lt_one
  | succ n ih =>
      intro x hx
      rw [weights] at hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact mul_pos (sub_pos.mpr hp') (ih y hy)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact mul_pos hp (ih y hy)

end MO96347

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
      obtain ⟨hmass, hent⟩ := ih
      have hpos := MO96347.weights_pos p hp hp' n
      constructor
      · rw [weights, List.sum_append, MO96347.sum_scale, MO96347.sum_scale, hmass]
        ring
      · rw [weights, MO96347.entropy_append,
            MO96347.entropy_scale (1 - p) (sub_pos.mpr hp') _ hpos,
            MO96347.entropy_scale p hp _ hpos, hmass, hent, Nat.cast_succ]
        ring
