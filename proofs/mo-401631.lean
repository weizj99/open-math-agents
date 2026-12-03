import OMAStatements.S_mo_401631

-- Problem: existence/uniqueness of the (weak) solution to SDEs with discontinuous volatility
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_401631.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have h0 : v 0 = 1 := by simp [v]
  have hlim : Filter.Tendsto v (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (1/2:ℝ)) := by
    have hev : ∀ᶠ x in nhdsWithin (0:ℝ) (Set.Ioi 0), v x = 1/2 := by
      have hmem : Set.Ioo (0:ℝ) Real.pi ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT Real.pi_pos
      filter_upwards [hmem] with x hx
      have hpos := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      simp only [v, if_pos hpos]
      norm_num
    exact tendsto_const_nhds.congr' (hev.mono fun x hx => hx.symm)
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, h0, hlim, ?_⟩
  intro hc
  have h1 : Filter.Tendsto v (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (v 0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_nhds_unique h1 hlim
  rw [h0] at h2
  norm_num at h2
