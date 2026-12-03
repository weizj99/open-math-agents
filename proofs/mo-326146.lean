import OMAStatements.S_mo_326146

-- Problem: Intersection of hyperplane with a set of finite points in $\mathbb{P}^3$ which fails to impose independent conditions for sections of $\mathcal{O}(d)$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_326146.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_326146.main := by
  intro n p hn
  let f : (Fin 10 → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun c i => ∑ j, c j * OMA.S_mo_326146.monomials (p i) j
      map_add' := by
        intro a b
        funext i
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a b
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  by_contra hcon
  push_neg at hcon
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra h0
    obtain ⟨i, hi⟩ := hcon c h0
    exact hi (congrFun hc i)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle
  omega
