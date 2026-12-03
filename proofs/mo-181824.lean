import OMAStatements.S_mo_181824

-- Problem: Symmetry on a sphere
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_181824.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hn : 0 < ‖a - b‖ := norm_pos_iff.mpr hne
  refine ⟨fun x => ?_, ⟨(‖a - b‖⁻¹) • (a - b), ?_, ?_⟩,
    ⟨(-‖a - b‖⁻¹) • (a - b), ?_, ?_⟩⟩
  · rw [inner_sub_left, gt_iff_lt, sub_pos]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · have h : inner ℝ (a - b) ((‖a - b‖⁻¹) • (a - b)) = ‖a - b‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        inv_mul_cancel₀ hn.ne', one_mul]
    rw [inner_sub_left] at h
    linarith
  · rw [norm_smul, norm_neg, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · have h : inner ℝ (a - b) ((-‖a - b‖⁻¹) • (a - b)) = -‖a - b‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
        neg_mul, inv_mul_cancel₀ hn.ne', neg_one_mul]
    rw [inner_sub_left] at h
    linarith
