import OMAStatements.S_mo_424042

-- Problem: Asymptotic for spectral gap for irreps
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_424042.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hs
  have key : ∑ i, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (u i - w i) ^ 2) = 0 := by
    have e : ∀ i, (u i - v i) ^ 2 + (v i - w i) ^ 2 + (u i - w i) ^ 2
        = 3 * (u i) ^ 2 + 3 * (v i) ^ 2 + 3 * (w i) ^ 2 - (u i + v i + w i) ^ 2 :=
      fun i => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu, hv, hw, hs]
    norm_num
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp key
  constructor
  · funext i
    have hi := h0 i (Finset.mem_univ i)
    have h1 : (u i - v i) ^ 2 = 0 := by
      linarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
  · funext i
    have hi := h0 i (Finset.mem_univ i)
    have h1 : (v i - w i) ^ 2 = 0 := by
      linarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
    exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)
