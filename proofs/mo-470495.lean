import OMAStatements.S_mo_470495

-- Problem: Formula for the sum $\sum_{n}^{\infty }\frac{\Omega (n)}{n^s}$ in terms of the Riemann zeta function
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_470495.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo470495

open scoped ENNReal


lemma fin_sum (y : ℝ) (hy : 0 ≤ y) (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisorsAntidiagonal,
      ENNReal.ofReal ((Nat.totient d.1 : ℝ) / d.1 * ((y ^ d.1) ^ d.2 / d.2))
        = ENNReal.ofReal (y ^ n) := by
  have h1 : ∀ d ∈ n.divisorsAntidiagonal,
      ENNReal.ofReal ((Nat.totient d.1 : ℝ) / d.1 * ((y ^ d.1) ^ d.2 / d.2)) =
      ENNReal.ofReal ((Nat.totient d.1 : ℝ) * (y ^ n / n)) := by
    intro d hd
    obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have h1 : d.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hmul; exact hn hmul.symm
    have h2 : d.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hmul; exact hn hmul.symm
    congr 1
    rw [← hmul, ← pow_mul]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl h1, ← ENNReal.ofReal_sum_of_nonneg (fun d _ => by positivity),
    ← Finset.sum_mul]
  congr 1
  have h3 : ∑ d ∈ n.divisorsAntidiagonal, (Nat.totient d.1 : ℝ) = n := by
    rw [show (∑ d ∈ n.divisorsAntidiagonal, (Nat.totient d.1 : ℝ))
      = ∑ i ∈ n.divisors, (Nat.totient i : ℝ) from
        Nat.sum_divisorsAntidiagonal (fun a _ => (Nat.totient a : ℝ)), ← Nat.cast_sum,
      Nat.sum_totient]
  rw [h3]
  field_simp

lemma logzeta (x : ℝ) (hx : 1 < x) :
    ENNReal.ofReal (Real.log (riemannZeta (x:ℂ)).re) =
      ∑' p : Nat.Primes, ∑' i : ℕ,
        ENNReal.ofReal ((((p:ℕ):ℝ) ^ (-x)) ^ (i+1) / ((i+1:ℕ):ℝ)) := by
  have hy : ∀ p : Nat.Primes, 0 < ((p:ℕ):ℝ)^(-x) ∧ ((p:ℕ):ℝ)^(-x) ≤ 1/2 := by
    intro p
    have hp2 : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.two_le
    refine ⟨by positivity, ?_⟩
    rw [Real.rpow_neg (by positivity), one_div]
    apply inv_anti₀ (by norm_num)
    calc (2:ℝ) ≤ (p:ℕ) := hp2
      _ = ((p:ℕ):ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ ((p:ℕ):ℝ)^x := Real.rpow_le_rpow_of_exponent_le (by linarith) hx.le
  have hterm : ∀ p : Nat.Primes,
      HasSum (fun i : ℕ => (((p:ℕ):ℝ) ^ (-x)) ^ (i+1) / ((i+1:ℕ):ℝ))
        (-Real.log (1 - ((p:ℕ):ℝ)^(-x))) := by
    intro p
    have := Real.hasSum_pow_div_log_of_abs_lt_one (x := ((p:ℕ):ℝ)^(-x))
      (by rw [abs_of_pos (hy p).1]; linarith [(hy p).2])
    simpa using this
  have hnn : ∀ p : Nat.Primes, 0 ≤ -Real.log (1 - ((p:ℕ):ℝ)^(-x)) := by
    intro p
    have := Real.log_nonpos (x := 1 - ((p:ℕ):ℝ)^(-x)) (by linarith [(hy p).2])
      (by linarith [(hy p).1])
    linarith
  have hsum : Summable (fun p : Nat.Primes => -Real.log (1 - ((p:ℕ):ℝ)^(-x))) := by
    have hs : Summable (fun p : Nat.Primes => 2 * ((p:ℕ):ℝ)^(-x)) :=
      (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left 2
    refine Summable.of_nonneg_of_le hnn (fun p => ?_) hs
    have h1 := Real.one_sub_inv_le_log_of_pos (x := 1 - ((p:ℕ):ℝ)^(-x))
      (by linarith [(hy p).2])
    have h2 : (1 - ((p:ℕ):ℝ)^(-x))⁻¹ ≤ 1 + 2 * ((p:ℕ):ℝ)^(-x) := by
      rw [inv_le_iff_one_le_mul₀ (by linarith [(hy p).2])]
      nlinarith [(hy p).1, (hy p).2]
    linarith
  have hz : Real.log (riemannZeta (x:ℂ)).re
      = ∑' p : Nat.Primes, -Real.log (1 - ((p:ℕ):ℝ)^(-x)) := by
    have h := riemannZeta_eulerProduct_exp_log (s := (x:ℂ)) (by simpa using hx)
    have h2 : ∀ p : Nat.Primes, -Complex.log (1 - ((p:ℕ):ℂ) ^ (-(x:ℂ)))
        = ((-Real.log (1 - ((p:ℕ):ℝ)^(-x)) : ℝ) : ℂ) := by
      intro p
      have h3 : ((p:ℕ):ℂ) ^ (-(x:ℂ)) = ((((p:ℕ):ℝ)^(-x) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by positivity)]; simp
      rw [h3, show (1:ℂ) - ((((p:ℕ):ℝ)^(-x) : ℝ) : ℂ) = ((1 - ((p:ℕ):ℝ)^(-x) : ℝ) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_log (by linarith [(hy p).2]), Complex.ofReal_neg]
    rw [tsum_congr h2, ← Complex.ofReal_tsum, ← Complex.ofReal_exp] at h
    rw [← h, Complex.ofReal_re, Real.log_exp]
  rw [hz, ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  congr 1; ext p
  rw [← (hterm p).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun i => by have := (hy p).1; positivity) (hterm p).summable]

lemma zeta_enn (s : ℝ) (hs : 1 < s) :
    ENNReal.ofReal (riemannZeta (s:ℂ)).re
      = ∑' m : ℕ, ENNReal.ofReal (((m+1:ℕ):ℝ)^(-s)) := by
  have hsm : Summable (fun m : ℕ => ((m+1:ℕ):ℝ)^(-s)) := by
    have := (Real.summable_nat_rpow.mpr (by linarith : -s < -1))
    exact (summable_nat_add_iff 1).mpr this
  have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (s:ℂ)) (by simpa using hs)
  have h2 : ∀ m : ℕ, 1 / ((m:ℂ) + 1) ^ (s:ℂ) = ((((m+1:ℕ):ℝ)^(-s) : ℝ):ℂ) := by
    intro m
    rw [Real.rpow_neg (by positivity), Complex.ofReal_inv, Complex.ofReal_cpow (by positivity)]
    push_cast; rw [one_div]
  rw [tsum_congr h2, ← Complex.ofReal_tsum] at h
  rw [h, Complex.ofReal_re, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsm]

lemma omega_enn (n : ℕ) (hn : n ≠ 0) :
    ((ArithmeticFunction.cardFactors n : ℕ) : ℝ≥0∞)
      = ∑' p : Nat.Primes, ∑' j : ℕ, (if (p:ℕ)^(j+1) ∣ n then (1:ℝ≥0∞) else 0) := by
  have h1 : ∀ p : Nat.Primes, ∑' j : ℕ, (if (p:ℕ)^(j+1) ∣ n then (1:ℝ≥0∞) else 0)
      = (n.factorization p : ℝ≥0∞) := by
    intro p
    rw [tsum_eq_sum (s := Finset.range (n.factorization p))]
    · rw [Finset.sum_congr rfl (fun j hj => if_pos
        ((p.prop.pow_dvd_iff_le_factorization hn).mpr
          (by have := Finset.mem_range.mp hj; omega)))]
      simp
    · intro j hj
      rw [if_neg]
      rw [p.prop.pow_dvd_iff_le_factorization hn]
      simp at hj; omega
  simp_rw [h1]
  rw [show (∑' p : Nat.Primes, (n.factorization p : ℝ≥0∞))
    = ∑' q : ℕ, Set.indicator {q | q.Prime} (fun q => (n.factorization q : ℝ≥0∞)) q from
      tsum_subtype {q : ℕ | q.Prime} (fun q => (n.factorization q : ℝ≥0∞))]
  rw [tsum_eq_sum (s := n.primeFactors)]
  · rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization]
    push_cast
    apply Finset.sum_congr rfl; intro q hq
    rw [Set.indicator_of_mem]; exact Nat.prime_of_mem_primeFactors hq
  · intro q hq
    have : n.factorization q = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hq
    simp [Set.indicator, this]

lemma mult_sum (s : ℝ) (d : ℕ) (hd : d ≠ 0) :
    ∑' n : ℕ, (if (d ∣ n ∧ n ≠ 0) then ENNReal.ofReal ((n:ℝ)^(-s)) else 0)
      = ENNReal.ofReal ((d:ℝ)^(-s)) * ∑' m : ℕ, ENNReal.ofReal (((m+1:ℕ):ℝ)^(-s)) := by
  have hinj : Function.Injective (fun m : ℕ => d * (m+1)) := by
    intro a b h
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h)
  rw [← hinj.tsum_eq (f := fun n : ℕ =>
    if (d ∣ n ∧ n ≠ 0) then ENNReal.ofReal ((n:ℝ)^(-s)) else 0), ← ENNReal.tsum_mul_left]
  · congr 1; ext m
    rw [if_pos ⟨dvd_mul_right _ _, Nat.mul_ne_zero hd (Nat.succ_ne_zero m)⟩]
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    push_cast; rfl
  · intro n hn
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
    obtain ⟨⟨⟨c, rfl⟩, hn0⟩, -⟩ := hn
    refine ⟨c - 1, ?_⟩
    have : c ≠ 0 := by rintro rfl; simp at hn0
    show d * (c - 1 + 1) = d * c
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero this)]

lemma lemD (y : ℝ) (hy : 0 ≤ y) :
    ∑' k : ℕ, ∑' i : ℕ, ENNReal.ofReal ((Nat.totient (k+1) : ℝ) / ((k+1 : ℕ):ℝ)
        * ((y ^ (k+1)) ^ (i+1) / ((i+1 : ℕ) : ℝ)))
      = ∑' j : ℕ, ENNReal.ofReal (y ^ (j+1)) := by
  let F : ℕ → ℕ → ℝ≥0∞ := fun a b =>
    ENNReal.ofReal ((Nat.totient a : ℝ) / a * ((y ^ a) ^ b / b))
  have e1 : ∑' a : ℕ+, ∑' b : ℕ+, F a b = ∑' k : ℕ, ∑' i : ℕ, F (k+1) (i+1) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun a => ∑' b : ℕ+, F a b)]
    refine tsum_congr fun k => ?_
    rw [tsum_pnat_eq_tsum_succ (f := fun b => F (k+1) b)]
  have e2 : ∑' a : ℕ+, ∑' b : ℕ+, F a b = ∑' n : ℕ+, ENNReal.ofReal (y ^ (n:ℕ)) := by
    rw [← ENNReal.tsum_prod (f := fun (a b : ℕ+) => F a b),
      ← sigmaAntidiagonalEquivProd.tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun n => ?_
    rw [← fin_sum y hy n n.ne_zero]
    rw [← Finset.tsum_subtype (Nat.divisorsAntidiagonal n) (fun d : ℕ × ℕ =>
      ENNReal.ofReal ((Nat.totient d.1 : ℝ) / d.1 * ((y ^ d.1) ^ d.2 / d.2)))]
    refine tsum_congr fun d => ?_
    rfl
  have e3 := tsum_pnat_eq_tsum_succ (f := fun n => ENNReal.ofReal (y ^ n))
  exact (e1.symm.trans e2).trans e3

lemma lhs_eq (s : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)^s)
      = (∑' m : ℕ, ENNReal.ofReal (((m+1:ℕ):ℝ)^(-s))) *
        ∑' p : Nat.Primes, ∑' j : ℕ, ENNReal.ofReal ((((p:ℕ):ℝ)^(-s))^(j+1)) := by
  have h1 : ∀ n : ℕ, ENNReal.ofReal ((ArithmeticFunction.cardFactors n : ℝ) / (n : ℝ)^s)
      = ∑' p : Nat.Primes, ∑' j : ℕ,
        (if ((p:ℕ)^(j+1) ∣ n ∧ n ≠ 0) then ENNReal.ofReal ((n:ℝ)^(-s)) else 0) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, omega_enn n hn, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun p => ?_
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun j => ?_
      by_cases h : (p:ℕ)^(j+1) ∣ n
      · rw [if_pos h, if_pos ⟨h, hn⟩, one_mul]
      · rw [if_neg h, if_neg (fun h' => h h'.1), zero_mul]
  rw [tsum_congr h1, ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [mult_sum s _ (pow_ne_zero _ p.prop.ne_zero), mul_comm]
  congr 2
  push_cast
  rw [Real.rpow_pow_comm (by positivity)]

lemma rhs_term (s : ℝ) (hs : 1 < s) (k : ℕ) :
    ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
        Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)
      = ∑' p : Nat.Primes, ∑' i : ℕ, ENNReal.ofReal ((Nat.totient (k+1) : ℝ) / ((k+1 : ℕ):ℝ)
        * (((((p:ℕ):ℝ)^(-s)) ^ (k+1)) ^ (i+1) / ((i+1 : ℕ) : ℝ))) := by
  have hx : 1 < s * ((k:ℝ) + 1) := by nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  rw [ENNReal.ofReal_mul (by positivity), logzeta _ hx, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -(s * ((k:ℝ) + 1)) = (-s) * ((k+1:ℕ):ℝ) by push_cast; ring,
    Real.rpow_mul_natCast (by positivity)]
  simp only [Nat.cast_add, Nat.cast_one]

lemma rhs_eq (s : ℝ) (hs : 1 < s) :
    ∑' k : ℕ, ENNReal.ofReal ((Nat.totient (k + 1) : ℝ) / (k + 1) *
        Real.log (riemannZeta ((s * (k + 1) : ℝ) : ℂ)).re)
      = ∑' p : Nat.Primes, ∑' j : ℕ, ENNReal.ofReal ((((p:ℕ):ℝ)^(-s))^(j+1)) := by
  rw [tsum_congr (rhs_term s hs), ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  exact lemD _ (by positivity)

lemma P_fin (s : ℝ) (hs : 1 < s) :
    ∑' p : Nat.Primes, ∑' j : ℕ, ENNReal.ofReal ((((p:ℕ):ℝ)^(-s))^(j+1)) ≠ ⊤ := by
  have hsm : Summable (fun n : ℕ => (n:ℝ)^(-s)) := Real.summable_nat_rpow.mpr (by linarith)
  have hinj : Function.Injective (fun x : Nat.Primes × ℕ => (x.1:ℕ)^(x.2+1)) := by
    rintro ⟨p, k⟩ ⟨q, l⟩ h
    apply Nat.Primes.prodNatEquiv.injective
    apply Subtype.ext
    rw [Nat.Primes.coe_prodNatEquiv_apply, Nat.Primes.coe_prodNatEquiv_apply]
    exact h
  have hle := ENNReal.tsum_comp_le_tsum_of_injective hinj
    (fun n : ℕ => ENNReal.ofReal ((n:ℝ)^(-s)))
  have heq : ∑' p : Nat.Primes, ∑' j : ℕ, ENNReal.ofReal ((((p:ℕ):ℝ)^(-s))^(j+1))
      = ∑' x : Nat.Primes × ℕ, ENNReal.ofReal ((((x.1:ℕ)^(x.2+1) : ℕ):ℝ)^(-s)) := by
    rw [ENNReal.tsum_prod (f := fun (p : Nat.Primes) (j : ℕ) =>
      ENNReal.ofReal ((((p:ℕ)^(j+1) : ℕ):ℝ)^(-s)))]
    refine tsum_congr fun p => tsum_congr fun j => ?_
    push_cast
    rw [Real.rpow_pow_comm (by positivity)]
  rw [heq]
  refine ne_top_of_le_ne_top ?_ hle
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsm]
  exact ENNReal.ofReal_ne_top

end Mo470495

theorem OMA.solution : type_of% @OMA.S_mo_470495.main := by
  intro s hs
  have hL := Mo470495.lhs_eq s
  have hR := Mo470495.rhs_eq s hs
  have hZ := Mo470495.zeta_enn s hs
  refine ⟨?_, ?_⟩
  · rw [hL, hR, hZ]
  · rw [hL, ← hZ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Mo470495.P_fin s hs)
