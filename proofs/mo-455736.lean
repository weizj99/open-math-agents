import OMAStatements.S_mo_455736

-- Problem: Will Coppersmith's method work for this bivariate modular polynomial shape?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_455736.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_455736.main := by
  intro p hp hminus hplus
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h | h | h
  · right
    exact Nat.dvd_of_mod_eq_zero h
  · exfalso
    have hd : 3 ∣ 2 * p + 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hplus).mp hd
    omega
  · left
    have hd : 3 ∣ 2 * p - 1 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hminus).mp hd
    omega
