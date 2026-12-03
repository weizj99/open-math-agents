import OMAStatements.S_mo_314857

-- Problem: Stationary Navier-Stokes solutions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_314857.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu h x
  have hfun : ∀ c : ℝ, 0 < c → u x = c • u (c • x) := by
    intro c hc
    rw [h c hc, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have ht0 : Tendsto (fun c : ℝ => c) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun c : ℝ => c • x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := ht0.smul (tendsto_const_nhds (x := x))
    rwa [zero_smul] at h1
  have ht2 : Tendsto (fun c : ℝ => u (c • x)) (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) :=
    hu.tendsto.comp ht1
  have ht3 : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • u 0)) :=
    ht0.smul ht2
  have ht4 : Tendsto (fun c : ℝ => c • u (c • x)) (𝓝[>] (0 : ℝ)) (𝓝 (u x)) := by
    apply (tendsto_const_nhds (x := u x)).congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact hfun c hc
  have hfin := tendsto_nhds_unique ht4 ht3
  rw [zero_smul] at hfin
  exact hfin
