import OMAStatements.S_mo_458150

-- Problem: Maximal p-extension and pro-p extension
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_458150.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS458150

open PowerSeries

/-- Equal adic topologies force a power of one ideal into the other. -/
lemma pow_le_of_adic_eq {R : Type*} [CommRing R] (I J : Ideal R)
    (h : I.adicTopology = J.adicTopology) : ∃ n : ℕ, I ^ n ≤ J := by
  have hJ : ((J ^ 1 : Ideal R) : Set R) ∈ @nhds R J.adicTopology 0 :=
    (Ideal.hasBasis_nhds_zero_adic J).mem_of_mem (i := 1) trivial
  rw [← h] at hJ
  obtain ⟨n, -, hn⟩ := (Ideal.hasBasis_nhds_zero_adic I).mem_iff.1 hJ
  refine ⟨n, ?_⟩
  intro x hx
  have := hn hx
  simpa using this

/-- No power of `X` is a multiple of `p`. -/
lemma X_pow_not_mem (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (X : PowerSeries ℤ_[p]) ^ n ∉ Ideal.span {((p : ℕ) : PowerSeries ℤ_[p])} := by
  intro h
  obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.1 h
  have h1 := congrArg (PowerSeries.coeff n) hf
  rw [PowerSeries.coeff_X_pow_self, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at h1
  exact PadicInt.prime_p.not_isUnit (IsUnit.of_mul_eq_one _ h1.symm)

/-- No power of `p` is a multiple of `X`. -/
lemma p_pow_not_mem (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((p : ℕ) : PowerSeries ℤ_[p]) ^ n ∉ Ideal.span {(X : PowerSeries ℤ_[p])} := by
  intro h
  have h0 := PowerSeries.X_dvd_iff.1 (Ideal.mem_span_singleton.1 h)
  rw [map_pow, map_natCast] at h0
  have hp : ((p : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  exact pow_ne_zero n hp h0

lemma case1 {R : Type*} [CommRing R] (a b : R) (h : ∀ n : ℕ, b ^ n ∉ Ideal.span {a}) :
    (Ideal.span {a}).adicTopology ≠ (Ideal.span {b}).adicTopology := by
  intro e
  obtain ⟨n, hn⟩ := pow_le_of_adic_eq _ _ e.symm
  exact h n (hn (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton b)) n))

lemma case2 {R : Type*} [CommRing R] (a b : R) (h : ∀ n : ℕ, b ^ n ∉ Ideal.span {a}) :
    (Ideal.span {a}).adicTopology ≠ (Ideal.span {a, b}).adicTopology := by
  intro e
  obtain ⟨n, hn⟩ := pow_le_of_adic_eq _ _ e.symm
  exact h n (hn (Ideal.pow_mem_pow
    (Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))) n))

lemma case3 {R : Type*} [CommRing R] (a b : R) (h : ∀ n : ℕ, a ^ n ∉ Ideal.span {b}) :
    (Ideal.span {b}).adicTopology ≠ (Ideal.span {a, b}).adicTopology := by
  intro e
  obtain ⟨n, hn⟩ := pow_le_of_adic_eq _ _ e.symm
  exact h n (hn (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_insert a {b})) n))

end LTS458150

theorem OMA.solution : type_of% @OMA.S_mo_458150.main := by
  intro p _
  exact ⟨LTS458150.case1 _ _ (LTS458150.X_pow_not_mem p),
    LTS458150.case2 _ _ (LTS458150.X_pow_not_mem p),
    LTS458150.case3 _ _ (LTS458150.p_pow_not_mem p)⟩
