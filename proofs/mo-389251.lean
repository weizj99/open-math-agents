import OMAStatements.S_mo_389251

-- Problem: Find a collection of values of polynomial
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_389251.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Chirp389251

theorem chirp_term (q : ℂ) (hq : q ≠ 0) (x : ℂ) (k j : ℕ) :
    x * (q ^ (2 * k)) ^ j = (x / q ^ (j ^ 2)) * q ^ ((k + j) ^ 2) / q ^ (k ^ 2) := by
  have h : q ^ ((k + j) ^ 2) = q ^ (k ^ 2) * (q ^ (2 * k)) ^ j * q ^ (j ^ 2) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have h1 : q ^ (j ^ 2) ≠ 0 := pow_ne_zero _ hq
  have h2 : q ^ (k ^ 2) ≠ 0 := pow_ne_zero _ hq
  rw [h]
  field_simp

theorem exp_eq (k : ℕ) :
    Complex.exp (Complex.I * (k : ℂ)) = Complex.exp (Complex.I / 2) ^ (2 * k) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end Chirp389251

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Chirp389251.exp_eq k]
  exact Chirp389251.chirp_term (Complex.exp (Complex.I / 2)) (Complex.exp_ne_zero _) (a j) k j
