import OMAStatements.S_mo_472149

-- Problem: Number of spheres in complexes constructed from a Steiner Triple System
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_472149.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π u c hc
  have h1 : (M.map π.toEmbedding).Adj u c.snd := c.adj_snd hc.not_nil
  have h2 : (M.map π.toEmbedding).Adj c.penultimate u := c.adj_penultimate hc.not_nil
  have h3 := hc.snd_ne_penultimate
  rw [SimpleGraph.map_adj] at h1 h2
  obtain ⟨a, b, hab, ha, hb⟩ := h1
  obtain ⟨a', b', hab', ha', hb'⟩ := h2
  apply h3
  have e : b' = a := π.toEmbedding.injective (hb'.trans ha.symm)
  subst e
  have hbb : b = a' := (hM b').unique hab hab'.symm
  rw [← hb, ← ha', hbb]
