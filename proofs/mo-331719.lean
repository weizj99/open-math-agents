import OMAStatements.S_mo_331719

-- Problem: Bounding injective holomorphic mappings on $\mathbb{C}^n$ in the spirit of Andersen-Lempert
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_331719.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  intro F φ
  have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt (fun z : ℂ × ℂ => z.1 ^ 2) (0 : ℂ × ℂ →L[ℂ] ℂ) 0 := by
    have e : (fun z : ℂ × ℂ => z.1 ^ 2) = fun z => z.1 * z.1 := by
      funext z
      ring
    have e2 : (0 : ℂ × ℂ →L[ℂ] ℂ) = (0 : ℂ × ℂ).1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (0 : ℂ × ℂ).1 • ContinuousLinearMap.fst ℂ ℂ ℂ := by
      refine (ContinuousLinearMap.ext fun v => ?_ : (0 : ℂ × ℂ →L[ℂ] ℂ) = _)
      simp
    rw [e, e2]
    exact h1.mul h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Differentiable ℂ (fun z : ℂ × ℂ => (z.1, z.2 + z.1 ^ 2))
    fun_prop
  · show Differentiable ℂ (fun z : ℂ × ℂ => (z.1, z.2 - z.1 ^ 2))
    fun_prop
  · show ((0 : ℂ × ℂ).1, (0 : ℂ × ℂ).2 + (0 : ℂ × ℂ).1 ^ 2) = 0
    simp
  · show ((0 : ℂ × ℂ).1, (0 : ℂ × ℂ).2 - (0 : ℂ × ℂ).1 ^ 2) = 0
    simp
  · have h4 : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 + z.1 ^ 2))
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ + 0)) 0 :=
      h1.prodMk (h2.add h3)
    show fderiv ℂ (fun z : ℂ × ℂ => (z.1, z.2 + z.1 ^ 2)) 0 = _
    rw [h4.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  · have h4 : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 - z.1 ^ 2))
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ - 0)) 0 :=
      h1.prodMk (h2.sub h3)
    show fderiv ℂ (fun z : ℂ × ℂ => (z.1, z.2 - z.1 ^ 2)) 0 = _
    rw [h4.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  · intro z
    constructor
    · show ((z.1, z.2 - z.1 ^ 2).1, (z.1, z.2 - z.1 ^ 2).2 + (z.1, z.2 - z.1 ^ 2).1 ^ 2) = z
      refine Prod.ext ?_ ?_ <;> simp
    · show ((z.1, z.2 + z.1 ^ 2).1, (z.1, z.2 + z.1 ^ 2).2 - (z.1, z.2 + z.1 ^ 2).1 ^ 2) = z
      refine Prod.ext ?_ ?_ <;> simp
