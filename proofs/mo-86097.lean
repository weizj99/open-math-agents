import OMAStatements.S_mo_86097

-- Problem: Construction of reals extended to Cesàro sequences
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_86097.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo86097

open Filter OMA.S_mo_86097

/-- Real-valued form of the Cesàro mean. -/
theorem cast_mean (a : ℕ → ℚ) (n : ℕ) :
    (cesaroMean a n : ℝ) =
      (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (n + 1), (a i : ℝ) := by
  simp [cesaroMean, div_eq_inv_mul]

/-- A convergent sequence has Cesàro means converging to the same limit. -/
theorem mean_tendsto (a : ℕ → ℚ) (x : ℝ)
    (h : Tendsto (fun n => (a n : ℝ)) atTop (nhds x)) :
    Tendsto (fun n => (cesaroMean a n : ℝ)) atTop (nhds x) := by
  have h1 := h.cesaro
  have h2 := h1.comp (tendsto_add_atTop_nat 1)
  refine h2.congr ?_
  intro n
  simp [cast_mean]

theorem mean_add (a b : ℕ → ℚ) (n : ℕ) :
    (cesaroMean (a + b) n : ℝ) = (cesaroMean a n : ℝ) + (cesaroMean b n : ℝ) := by
  simp [cesaroMean, Finset.sum_add_distrib, add_div]

theorem mean_smul (c : ℚ) (a : ℕ → ℚ) (n : ℕ) :
    (cesaroMean (c • a) n : ℝ) = (c : ℝ) * (cesaroMean a n : ℝ) := by
  simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]

theorem exists_lim (a : cesaroSpace) :
    ∃ L : ℝ, Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (nhds L) := a.2

/-- The Cesàro limit. -/
noncomputable def lim (a : cesaroSpace) : ℝ := Classical.choose (exists_lim a)

theorem lim_spec (a : cesaroSpace) :
    Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (nhds (lim a)) :=
  Classical.choose_spec (exists_lim a)

theorem lim_eq (a : cesaroSpace) (x : ℝ)
    (h : Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (nhds x)) : lim a = x :=
  tendsto_nhds_unique (lim_spec a) h

/-- The Cesàro limit as a `ℚ`-linear map. -/
noncomputable def limL : cesaroSpace →ₗ[ℚ] ℝ where
  toFun := lim
  map_add' := by
    intro a b
    apply lim_eq
    have h := (lim_spec a).add (lim_spec b)
    refine h.congr ?_
    intro n
    exact (mean_add a.1 b.1 n).symm
  map_smul' := by
    intro c a
    apply lim_eq
    have h := (lim_spec a).const_mul (c : ℝ)
    have e : (c : ℝ) * lim a = (RingHom.id ℚ) c • lim a := by
      simp [Rat.smul_def]
    rw [← e]
    refine h.congr ?_
    intro n
    exact (mean_smul c a.1 n).symm

theorem limL_apply (a : cesaroSpace) : limL a = lim a := rfl

theorem limL_surjective : Function.Surjective limL := by
  intro x
  obtain ⟨u, -, -, hu⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have hm := mean_tendsto u x hu
  refine ⟨⟨u, ⟨x, hm⟩⟩, ?_⟩
  exact lim_eq _ x hm

/-! ### The family of sequences -/

/-- Block value: `1` if `s` holds at the first component of `Nat.unpair m`. -/
def blk (s : ℕ → Bool) (m : ℕ) : ℚ := if s (Nat.unpair m).1 then 1 else 0

/-- The sequence `blk s 0, -blk s 0, blk s 1, -blk s 1, …`. -/
def sq (s : ℕ → Bool) (n : ℕ) : ℚ := if n % 2 = 0 then blk s (n / 2) else -blk s (n / 2)

theorem sq_even (s : ℕ → Bool) (m : ℕ) : sq s (2 * m) = blk s m := by
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  simp [sq, h1, h2]

theorem sq_odd (s : ℕ → Bool) (m : ℕ) : sq s (2 * m + 1) = -blk s m := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [sq, h1, h2]

theorem blk_abs (s : ℕ → Bool) (m : ℕ) : |blk s m| ≤ 1 := by
  unfold blk
  split_ifs <;> simp

theorem sum_even (s : ℕ → Bool) (m : ℕ) : ∑ k ∈ Finset.range (2 * m), sq s k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, sq_even, sq_odd]
    ring

theorem sum_bound (s : ℕ → Bool) (n : ℕ) : |∑ k ∈ Finset.range n, sq s k| ≤ 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [sum_even]; simp
  · rw [Finset.sum_range_succ, sum_even, sq_even, zero_add]
    exact blk_abs s m

theorem sq_mean (s : ℕ → Bool) :
    Tendsto (fun n => (cesaroMean (sq s) n : ℝ)) atTop (nhds 0) := by
  have hb : ∀ n : ℕ, ‖(cesaroMean (sq s) n : ℝ)‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : |∑ k ∈ Finset.range (n + 1), sq s k| ≤ 1 := sum_bound s (n + 1)
    have h2 : |((∑ k ∈ Finset.range (n + 1), sq s k : ℚ) : ℝ)| ≤ 1 := by
      have := (Rat.cast_le (K := ℝ)).2 h1
      simpa [Rat.cast_abs] using this
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : (cesaroMean (sq s) n : ℝ) =
        ((∑ k ∈ Finset.range (n + 1), sq s k : ℚ) : ℝ) / ((n : ℝ) + 1) := by
      simp [cesaroMean]
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right h2 hpos.le
  exact squeeze_zero_norm hb tendsto_one_div_add_atTop_nhds_zero_nat

theorem sq_mem (s : ℕ → Bool) : sq s ∈ cesaroSpace := ⟨0, sq_mean s⟩

/-- The sequence `sq s` as an element of `cesaroSpace`. -/
def sqC (s : ℕ → Bool) : cesaroSpace := ⟨sq s, sq_mem s⟩

theorem lim_sqC (s : ℕ → Bool) : limL (sqC s) = 0 := lim_eq _ 0 (sq_mean s)

theorem pair_tendsto (i : ℕ) : Tendsto (fun j => 2 * Nat.pair i j) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) tendsto_id
  have := Nat.right_le_pair i j
  simp only [id]
  omega

/-- For `s ≠ t` the difference `sq s - sq t` does not converge. -/
theorem not_conv {s t : ℕ → Bool} (hst : s ≠ t) :
    ¬ ∃ L : ℝ, Tendsto (fun n => ((sq s n - sq t n : ℚ) : ℝ)) atTop (nhds L) := by
  rintro ⟨L, hL⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hst
  have hb : ∀ (r : ℕ → Bool) (j : ℕ), blk r (Nat.pair i j) = if r i then 1 else 0 := by
    intro r j
    simp [blk, Nat.unpair_pair]
  have h1 := hL.comp (pair_tendsto i)
  have h2 := hL.comp ((tendsto_add_atTop_nat 1).comp (pair_tendsto i))
  have e1 : ((fun n => ((sq s n - sq t n : ℚ) : ℝ)) ∘ fun j => 2 * Nat.pair i j) =
      fun _ => (((if s i then 1 else 0) - (if t i then 1 else 0) : ℚ) : ℝ) := by
    funext j
    simp only [Function.comp, sq_even, hb]
  have e2 : ((fun n => ((sq s n - sq t n : ℚ) : ℝ)) ∘
      ((fun n => n + 1) ∘ fun j => 2 * Nat.pair i j)) =
      fun _ => ((-(if s i then 1 else 0) - -(if t i then 1 else 0) : ℚ) : ℝ) := by
    funext j
    simp only [Function.comp, sq_odd, hb]
  rw [e1] at h1
  rw [e2] at h2
  have u1 := tendsto_nhds_unique h1 tendsto_const_nhds
  have u2 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [u1] at u2
  have u3 : ((if s i then 1 else 0) - (if t i then 1 else 0) : ℚ) =
      (-(if s i then 1 else 0) - -(if t i then 1 else 0) : ℚ) := by
    exact_mod_cast u2
  cases hs : s i <;> cases ht : t i <;> simp [hs, ht] at u3 hi <;> norm_num at u3

theorem not_cauchy {s t : ℕ → Bool} (hst : s ≠ t) : sqC s - sqC t ∉ cauchySubmodule := by
  rintro ⟨L, hL⟩
  refine not_conv hst ⟨L, hL.congr ?_⟩
  intro n
  simp [sqC]

theorem not_null {s t : ℕ → Bool} (hst : s ≠ t) : sqC s - sqC t ∉ nullSeqSubmodule := by
  intro h
  have h' : Tendsto (fun n => (((sqC s - sqC t : cesaroSpace).1 n : ℚ) : ℝ)) atTop (nhds 0) := h
  refine not_conv hst ⟨0, h'.congr ?_⟩
  intro n
  simp [sqC]

theorem null_le : nullSeqSubmodule ≤ LinearMap.ker limL := by
  intro a ha
  have h' : Tendsto (fun n => (a.1 n : ℝ)) atTop (nhds 0) := ha
  rw [LinearMap.mem_ker]
  exact lim_eq a 0 (mean_tendsto a.1 0 h')

theorem zero_le : cesaroZeroSubmodule ≤ LinearMap.ker limL := by
  intro a ha
  have h' : Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (nhds 0) := ha
  rw [LinearMap.mem_ker]
  exact lim_eq a 0 h'

instance unc : Uncountable (ℕ → Bool) := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  simpa using Cardinal.cantor Cardinal.aleph0

theorem part1 :
    ∃ e : (cesaroSpace ⧸ cesaroZeroSubmodule) ≃ₗ[ℚ] ℝ,
      ∀ a : cesaroSpace,
        Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop
          (nhds (e (Submodule.Quotient.mk a))) := by
  have hinj : Function.Injective (cesaroZeroSubmodule.liftQ limL zero_le) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.liftQ_apply] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    have h := lim_spec a
    rw [← limL_apply, hx] at h
    exact h
  have hsurj : Function.Surjective (cesaroZeroSubmodule.liftQ limL zero_le) := by
    intro x
    obtain ⟨a, ha⟩ := limL_surjective x
    exact ⟨Submodule.Quotient.mk a, by rw [Submodule.liftQ_apply]; exact ha⟩
  refine ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩, ?_⟩
  intro a
  show Tendsto _ atTop (nhds (cesaroZeroSubmodule.liftQ limL zero_le (Submodule.Quotient.mk a)))
  rw [Submodule.liftQ_apply]
  exact lim_spec a

theorem part2 :
    ∃ f : (cesaroSpace ⧸ nullSeqSubmodule) →ₗ[ℚ] ℝ,
      Function.Surjective f ∧
      Uncountable (LinearMap.ker f) ∧
      ∀ a : cesaroSpace,
        Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop
          (nhds (f (Submodule.Quotient.mk a))) := by
  refine ⟨nullSeqSubmodule.liftQ limL null_le, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := limL_surjective x
    exact ⟨Submodule.Quotient.mk a, by rw [Submodule.liftQ_apply]; exact ha⟩
  · have hmem : ∀ s : ℕ → Bool, (Submodule.Quotient.mk (sqC s) : cesaroSpace ⧸ nullSeqSubmodule) ∈
        LinearMap.ker (nullSeqSubmodule.liftQ limL null_le) := by
      intro s
      rw [LinearMap.mem_ker, Submodule.liftQ_apply]
      exact lim_sqC s
    have hinj : Function.Injective (fun s : ℕ → Bool =>
        (⟨Submodule.Quotient.mk (sqC s), hmem s⟩ :
          LinearMap.ker (nullSeqSubmodule.liftQ limL null_le))) := by
      intro s t hst
      by_contra hne
      have h1 := Subtype.ext_iff.1 hst
      simp only at h1
      exact not_null hne ((Submodule.Quotient.eq _).1 h1)
    exact hinj.uncountable
  · intro a
    rw [Submodule.liftQ_apply]
    exact lim_spec a

theorem part3 : Uncountable (cesaroSpace ⧸ cauchySubmodule) := by
  have hinj : Function.Injective (fun s : ℕ → Bool =>
      (Submodule.Quotient.mk (sqC s) : cesaroSpace ⧸ cauchySubmodule)) := by
    intro s t hst
    by_contra hne
    exact not_cauchy hne ((Submodule.Quotient.eq _).1 hst)
  exact hinj.uncountable

end Mo86097

theorem OMA.solution : type_of% @OMA.S_mo_86097.main :=
  ⟨Mo86097.part1, Mo86097.part2, Mo86097.part3⟩
