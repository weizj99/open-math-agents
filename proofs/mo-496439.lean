import OMAStatements.S_mo_496439

-- Problem: mo-496439
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_496439.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open NumberField
open scoped BigOperators

namespace MO496439

theorem ramificationIdx_le_degree {K : Type} [Field K] [NumberField K]
    (P : Ideal ℤ) [P.IsPrime] (q : Ideal (𝓞 K)) [hq : q.IsPrime] (hqP : q.LiesOver P) :
    q.ramificationIdx ℤ ≤ Module.finrank ℚ K := by
  classical
  let : Fintype (P.primesOver (𝓞 K)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  let Q : P.primesOver (𝓞 K) := ⟨q, hq, hqP⟩
  let term (r : P.primesOver (𝓞 K)) := r.1.ramificationIdx ℤ * r.1.inertiaDeg ℤ
  calc
    q.ramificationIdx ℤ ≤ term Q := Nat.le_mul_of_pos_right _ (Ideal.inertiaDeg_pos q ℤ)
    _ ≤ ∑ r, term r := Finset.single_le_sum (fun r _ => Nat.zero_le (term r)) (Finset.mem_univ Q)
    _ = Module.finrank ℤ (𝓞 K) := Ideal.sum_ramification_inertia_eq_finrank P (𝓞 K)
    _ = Module.finrank ℚ K := RingOfIntegers.rank K

theorem prime_divisor_of_index {p e : ℕ} (hp : p.Prime) (he : 1 < e) (hfour : e ≤ 4)
    (hdvd : p ∣ e) : p = 2 ∨ p = 3 := by
  have hle := Nat.le_of_dvd (by omega : 0 < e) hdvd
  have hlo := hp.two_le
  have hne : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  omega

end MO496439

theorem OMA.solution : type_of% @OMA.S_mo_496439.main := by
  intro K _ _ hdegree p hp q hq hqP he hdvd
  let : Fact p.Prime := ⟨hp⟩
  have hbound := MO496439.ramificationIdx_le_degree (Ideal.span {(p : ℤ)}) q hqP
  exact MO496439.prime_divisor_of_index hp he (hdegree ▸ hbound) hdvd
