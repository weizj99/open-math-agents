import OMAStatements.S_mo_429443

-- Problem: Alternative uniformities on topological groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_429443.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo429443

theorem exp_isEmbedding : Topology.IsEmbedding Real.exp := by
  have h : Real.exp = Subtype.val ∘ Real.expOrderIso := by
    ext x
    simp
  rw [h]
  exact Topology.IsEmbedding.subtypeVal.comp Real.expOrderIso.toHomeomorph.isEmbedding

theorem exp_not_uniformContinuous : ¬ UniformContinuous Real.exp := by
  intro h
  rw [Metric.uniformContinuous_iff] at h
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  have hd : dist (Real.log (2 / δ) + δ / 2) (Real.log (2 / δ)) < δ := by
    rw [Real.dist_eq]
    have : Real.log (2 / δ) + δ / 2 - Real.log (2 / δ) = δ / 2 := by ring
    rw [this, abs_of_pos (by linarith)]
    linarith
  have h2 := H hd
  have hpos : (0 : ℝ) < 2 / δ := by positivity
  rw [Real.dist_eq, Real.exp_add, Real.exp_log hpos] at h2
  have h1 := Real.add_one_le_exp (δ / 2)
  have h3 : 2 / δ * (δ / 2) = 1 := by field_simp
  have h4 : 2 / δ * (δ / 2 + 1) ≤ 2 / δ * Real.exp (δ / 2) :=
    mul_le_mul_of_nonneg_left h1 hpos.le
  have h5 := (le_abs_self (2 / δ * Real.exp (δ / 2) - 2 / δ)).trans_lt h2
  nlinarith

theorem top_eq : (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)).toTopologicalSpace
    = (inferInstance : UniformSpace ℝ).toTopologicalSpace :=
  exp_isEmbedding.eq_induced.symm

theorem transport (v u : UniformSpace ℝ) (hu : u = v)
    (h : @UniformContinuous ℝ ℝ u v Real.exp) : @UniformContinuous ℝ ℝ v v Real.exp := by
  subst hu
  exact h

theorem unif_ne : UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)
    ≠ (inferInstance : UniformSpace ℝ) := by
  intro heq
  exact exp_not_uniformContinuous (transport _ _ heq uniformContinuous_comap)

end Mo429443

theorem OMA.solution : type_of% @OMA.S_mo_429443.main :=
  ⟨Mo429443.top_eq, Mo429443.unif_ne⟩
