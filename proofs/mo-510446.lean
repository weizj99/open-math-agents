import OMAStatements.S_mo_510446

-- Problem: Statistics of truncated unitary symmetric matrix
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_510446.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo510446

open OMA.S_mo_510446

/-- Row orthonormality of `U` gives `S S^† = 1 - u u^†` with `u = (U 0 2, U 1 2)`. -/
theorem key (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (a b : Fin 2) :
    (trunc U * (trunc U).conjTranspose) a b
      = (if a = b then (1 : ℂ) else 0) - U a.castSucc 2 * star (U b.castSucc 2) := by
  have h := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 := congrFun (congrFun h a.castSucc) b.castSucc
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.star_apply,
    Fin.castSucc_inj] at h2
  simp only [Matrix.mul_apply, Fin.sum_univ_two, trunc, Matrix.conjTranspose_apply,
    Fin.castSucc_zero, Fin.castSucc_one]
  linear_combination h2

end Mo510446

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  by_cases hu : U 0 2 = 0 ∧ U 1 2 = 0
  · refine ⟨fun b => if b = 0 then 1 else 0, ?_, ?_⟩
    · intro hv
      have := congrFun hv 0
      simp at this
    · funext a
      revert a
      rw [Fin.forall_fin_two]
      constructor
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Mo510446.key U hU,
          Fin.castSucc_zero, Fin.castSucc_one, h10, h01, if_true, if_false, hu.1, hu.2]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Mo510446.key U hU,
          Fin.castSucc_zero, Fin.castSucc_one, h10, h01, if_true, if_false, hu.1, hu.2]
        ring
  · refine ⟨fun b => if b = 0 then star (U 1 2) else -star (U 0 2), ?_, ?_⟩
    · intro hv
      apply hu
      have e0 := congrFun hv 0
      have e1 := congrFun hv 1
      simp only [h10, if_true, if_false, Pi.zero_apply, neg_eq_zero, star_eq_zero] at e0 e1
      exact ⟨e1, e0⟩
    · funext a
      revert a
      rw [Fin.forall_fin_two]
      constructor
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Mo510446.key U hU,
          Fin.castSucc_zero, Fin.castSucc_one, h10, h01, if_true, if_false]
        ring
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Mo510446.key U hU,
          Fin.castSucc_zero, Fin.castSucc_one, h10, h01, if_true, if_false]
        ring
