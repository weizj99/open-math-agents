import OMAStatements.S_mo_224713

-- Problem: Zeros of the series $\phi(s, a) = \sum_{n \geq 0} e^{-an}(n + 1)^{-s}$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_224713.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Aux224713

theorem norm_term (a : ℝ) (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ‖(Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s)‖ ≤ Real.exp (-a) ^ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n)]
  have h2 : Real.exp (-a * n) = Real.exp (-a) ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2]
  have h3 : ((n + 1 : ℕ) : ℝ) ^ (-s).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    · rw [Complex.neg_re]; linarith
  have h4 : 0 ≤ Real.exp (-a) ^ n := by positivity
  calc Real.exp (-a) ^ n * ((n + 1 : ℕ) : ℝ) ^ (-s).re
      ≤ Real.exp (-a) ^ n * 1 := mul_le_mul_of_nonneg_left h3 h4
    _ = Real.exp (-a) ^ n := mul_one _

end Aux224713

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  set f : ℕ → ℂ := fun n : ℕ => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s) with hf
  have hr0 : 0 < Real.exp (-a) := Real.exp_pos _
  have hr1 : Real.exp (-a) < 1 := by
    have h := Real.exp_lt_exp.2 (show -a < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hgeo : Summable (fun n : ℕ => Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one hr0.le hr1
  have hnorm : ∀ n, ‖f n‖ ≤ Real.exp (-a) ^ n := fun n => Aux224713.norm_term a s hs n
  have hsum : Summable f := Summable.of_norm_bounded hgeo hnorm
  have hsumn : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hgeo
  have hf0 : f 0 = 1 := by simp [hf]
  have hsplit : ∑' n, f n = 1 + ∑' n, f (n + 1) := by
    rw [hsum.tsum_eq_zero_add, hf0]
  have hbound : ‖(∑' n, f n) - 1‖ ≤ Real.exp (-a) / (1 - Real.exp (-a)) := by
    rw [hsplit, add_sub_cancel_left]
    have hs1 : Summable (fun n => ‖f (n + 1)‖) := (summable_nat_add_iff 1).2 hsumn
    have hg1 : Summable (fun n : ℕ => Real.exp (-a) ^ (n + 1)) :=
      (summable_nat_add_iff 1).2 hgeo
    calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' n : ℕ, Real.exp (-a) ^ (n + 1) :=
          Summable.tsum_le_tsum (fun n => hnorm (n + 1)) hs1 hg1
      _ = Real.exp (-a) / (1 - Real.exp (-a)) := by
          simp only [pow_succ]
          rw [tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr1]
          rw [div_eq_mul_inv, mul_comm]
  refine ⟨hsum, hbound, fun hlog h0 => ?_⟩
  rw [h0, zero_sub, norm_neg, norm_one] at hbound
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h3 : Real.exp (-a) < 1 / 2 := by
    rw [← h2]; exact Real.exp_lt_exp.2 (by linarith)
  rw [le_div_iff₀ (by linarith)] at hbound
  linarith
