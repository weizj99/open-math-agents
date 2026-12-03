import OMAStatements.S_mo_181034

-- Problem: Periodic group with bound on order of finite subgroups
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_181034.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hfin hH g
  have hF : Finite (Subgroup.zpowers g) := finite_zpowers.mpr (hfin g)
  have hle : orderOf g ≤ M := by
    have h := hH (Subgroup.zpowers g) (Set.toFinite _)
    rwa [Nat.card_zpowers] at h
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_factorial (hfin g).orderOf_pos hle)
