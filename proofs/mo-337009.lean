import OMAStatements.S_mo_337009

-- Problem: Question about fundamental group of complements of divisors
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_337009.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_337009.main := by
  intro G H _ _ f g hg hker x y
  have hx : x ∈ f.range := hker (MonoidHom.mem_ker.2 (hg x))
  have hy : y ∈ f.range := hker (MonoidHom.mem_ker.2 (hg y))
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  rw [← map_mul, ← map_mul, mul_comm]
