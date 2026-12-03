import OMAStatements.S_mo_231627

-- Problem: Eigenvalues of the D'Alembertian operator
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_231627.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo231627

/-- The null modes `(n, n, 0, 0)`. -/
def nullMode (n : ℕ) : OMA.S_mo_231627.Mode := ![(n : ℤ), (n : ℤ), 0, 0]

theorem nullMode_injective : Function.Injective nullMode := by
  intro a b hab
  have h := congrFun hab 0
  simpa [nullMode] using h

theorem nullMode_eigenvalue (n : ℕ) :
    OMA.S_mo_231627.lorentzEigenvalue (nullMode n) = 0 := by
  simp [OMA.S_mo_231627.lorentzEigenvalue, nullMode]

end Mo231627

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231627.main) := by
  intro h
  have hinf : Set.Infinite
      {m : OMA.S_mo_231627.Mode | OMA.S_mo_231627.lorentzEigenvalue m = 0} :=
    Set.infinite_of_injective_forall_mem Mo231627.nullMode_injective
      (fun n => Mo231627.nullMode_eigenvalue n)
  exact hinf (h 0)
