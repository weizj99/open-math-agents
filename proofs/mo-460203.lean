import OMAStatements.S_mo_460203

-- Problem: Intuitionistic proofs of propositional formulae versus natural transformations between finite sets
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_460203.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS460203

open OMA.S_mo_460203

theorem empty_dom_eq {β : Type} (g g' : (Fin 1 → Fin 0) → β) : g = g' :=
  funext fun h => (h 0).elim0

theorem kp (η : KPType) : ¬ KPNatural η := by
  rintro ⟨ha, hb, hc⟩
  have A0 : (η 0 1 0 (fun _ => Sum.inl (0 : Fin 1))).isLeft = true := by
    rcases h : η 0 1 0 (fun _ => Sum.inl (0 : Fin 1)) with k | k
    · rfl
    · exact (k (fun x => x)).elim0
  have B0 : (η 0 0 1 (fun _ => Sum.inr (0 : Fin 1))).isLeft = false := by
    rcases h : η 0 0 1 (fun _ => Sum.inr (0 : Fin 1)) with k | k
    · exact (k (fun x => x)).elim0
    · rfl
  have A1 : (η 0 1 1 (fun _ => Sum.inl (0 : Fin 1))).isLeft = true := by
    have h := congrArg Sum.isLeft (hc 0 1 0 1 Fin.elim0 (fun _ => Sum.inl (0 : Fin 1)))
    rw [Sum.isLeft_map, A0] at h
    exact h
  have B1 : (η 0 1 1 (fun _ => Sum.inr (0 : Fin 1))).isLeft = false := by
    have h := congrArg Sum.isLeft (hb 0 0 1 1 Fin.elim0 (fun _ => Sum.inr (0 : Fin 1)))
    rw [Sum.isLeft_map, B0] at h
    exact h
  have h3 := congrArg Sum.isLeft (ha 0 1 1 1 Fin.elim0 (fun _ => Sum.inl (0 : Fin 1)))
  have h4 := congrArg Sum.isLeft (ha 0 1 1 1 Fin.elim0 (fun _ => Sum.inr (0 : Fin 1)))
  rw [Sum.isLeft_map, A1] at h3
  rw [Sum.isLeft_map, B1] at h4
  exact Bool.false_ne_true
    (h4.symm.trans ((congrArg (fun g => (η 1 1 1 g).isLeft) (empty_dom_eq _ _)).trans h3))

theorem mints (η : MintsType) : ¬ MintsNatural η := by
  rintro ⟨ha, hb, hc⟩
  have M0 : (η 0 0 1 (fun _ => Sum.inr (0 : Fin 1))).isLeft = false := by
    rcases h : η 0 0 1 (fun _ => Sum.inr (0 : Fin 1)) with k | k
    · exact (k (fun x => x)).elim0
    · rfl
  have M1 := congrArg Sum.isLeft (ha 0 1 0 1 Fin.elim0 (fun _ => Sum.inr (0 : Fin 1)))
  rw [Sum.isLeft_map, M0] at M1
  have M2 := congrArg Sum.isLeft
    (hb 1 0 1 1 Fin.elim0 (fun _ => Sum.inl (0 : Fin 1)))
  rw [Sum.isLeft_map] at M2
  have N0 : (η 1 1 0 (fun _ => Sum.inl (0 : Fin 1))).isLeft = true := by
    rcases h : η 1 1 0 (fun _ => Sum.inl (0 : Fin 1)) with k | k
    · rfl
    · exact (k (fun x => x)).elim0
  have N1 : (η 1 1 1 (fun _ => Sum.inl (0 : Fin 1))).isLeft = true := by
    have h := congrArg Sum.isLeft (hc 1 1 0 1 Fin.elim0 (fun _ => Sum.inl (0 : Fin 1)))
    rw [Sum.isLeft_map, N0] at h
    exact h
  exact Bool.false_ne_true
    (M1.symm.trans ((congrArg (fun g => (η 1 0 1 g).isLeft) (empty_dom_eq _ _)).trans
      (M2.trans N1)))

end LTS460203

theorem OMA.solution : type_of% @OMA.S_mo_460203.main :=
  ⟨LTS460203.kp, LTS460203.mints⟩
