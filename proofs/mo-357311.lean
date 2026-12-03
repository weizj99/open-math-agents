import OMAStatements.S_mo_357311

-- Problem: Ancient Heat equation and Liouville's theorem
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_357311.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo357311
open Set OMA.S_mo_357311

theorem fderiv_zero {n : ℕ} (hF : ForwardEstimate n) (u : ℝ → Space n → ℝ)
    (hu : Heat (Iic 0) u) (M : ℝ) (hM : ∀ t ≤ 0, ∀ x, |u t x| ≤ M)
    (t : ℝ) (ht : t ≤ 0) (x : Space n) :
    fderiv ℝ (u t) x = 0 := by
  obtain ⟨C, hC, hE⟩ := hF
  by_contra hne
  have hpos : 0 < ‖fderiv ℝ (u t) x‖ := norm_pos_iff.mpr hne
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 le_rfl 0)
  have hCM : 0 ≤ C * M := mul_nonneg hC.le hM0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (C * M + 1) / ‖fderiv ℝ (u t) x‖ := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hT : 0 < K ^ 2 := by positivity
  have hheat : Heat (Icc 0 (K ^ 2)) (fun s => u (t - K ^ 2 + s)) := by
    intro s hs
    have hmem : t - K ^ 2 + s ∈ Iic (0 : ℝ) := by
      simp only [mem_Iic]; linarith [hs.2]
    obtain ⟨h1, h2⟩ := hu _ hmem
    refine ⟨h1, fun y => ?_⟩
    have hshift : HasDerivWithinAt (fun r : ℝ => t - K ^ 2 + r) 1 (Icc 0 (K ^ 2)) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 (K ^ 2))).const_add (t - K ^ 2)
    have hmaps : MapsTo (fun r : ℝ => t - K ^ 2 + r) (Icc 0 (K ^ 2)) (Iic 0) := by
      intro r hr; simp only [mem_Iic]; linarith [hr.2]
    have h3 := (h2 y).scomp s hshift hmaps
    simpa [Function.comp_def] using h3
  have hb := hE (K ^ 2) hT _ hheat
    ⟨M, fun s hs y => hM _ (by linarith [hs.2]) y⟩ M
    (fun y => hM _ (by linarith) y) x
  have e : t - K ^ 2 + K ^ 2 = t := by ring
  simp only [e, Real.sqrt_sq hKpos.le] at hb
  rw [le_div_iff₀ hKpos] at hb
  have hKn : ‖fderiv ℝ (u t) x‖ * K = C * M + 1 := by
    rw [hK]; field_simp
  linarith

end Mo357311

theorem OMA.solution : type_of% @OMA.S_mo_357311.main := by
  intro n _ hF u hu ⟨M, hM⟩
  have hz := Mo357311.fderiv_zero hF u hu M hM
  have hconst : ∀ t ≤ 0, ∀ x y, u t x = u t y := fun t ht x y =>
    is_const_of_fderiv_eq_zero ((hu t ht).1.differentiable (by norm_num)) (hz t ht) x y
  have hlap : ∀ t ≤ 0, ∀ x, OMA.S_mo_357311.lap (u t) x = 0 := by
    intro t ht x
    have h0 : fderiv ℝ (u t) = fun _ => 0 := funext (hz t ht)
    simp [OMA.S_mo_357311.lap, h0]
  refine ⟨u 0 0, fun t ht x => ?_⟩
  rw [hconst t ht x 0]
  have hd : ∀ r ∈ Set.Iic (0 : ℝ),
      HasDerivWithinAt (fun r => u r 0) ((fun _ : ℝ => (0 : ℝ)) r) (Set.Iic 0) r := by
    intro r hr
    have h := (hu r hr).2 0
    rwa [hlap r hr 0] at h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by simp) (convex_Iic 0) (Set.mem_Iic.mpr (le_refl (0 : ℝ))) (Set.mem_Iic.mpr ht)
  simpa [sub_eq_zero] using h
