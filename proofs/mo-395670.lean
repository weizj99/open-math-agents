import OMAStatements.S_mo_395670

-- Problem: Composite of two fields contain a given quadratic extension, but each individual doesn't
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_395670.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo395670

open Polynomial IntermediateField

/-- An element of `ℚ_[3]` of norm `1/3` is not an `n`-th power for `n ≥ 2`. -/
lemma no_root (n : ℕ) (hn : 2 ≤ n) (b c : ℚ_[3]) (hc : ‖c‖ = (3:ℝ)⁻¹) : b ^ n ≠ c := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    rw [← h] at hc
    simp at hc
  have h1 : ‖b‖ ^ n = (3:ℝ)⁻¹ := by rw [← norm_pow, h, hc]
  have h0 : ‖b‖ = (3:ℝ) ^ (-b.valuation) := by
    have := Padic.norm_eq_zpow_neg_valuation hb
    simpa using this
  rw [h0] at h1
  have h2 : ((3:ℝ)) ^ (-b.valuation * (n:ℤ)) = (3:ℝ) ^ (-1:ℤ) := by
    rw [zpow_mul, zpow_natCast, zpow_neg_one]
    exact h1
  have h3 := zpow_right_injective₀ (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≠ 1) h2
  have h4 : (n:ℤ) ∣ 1 := ⟨b.valuation, by linarith⟩
  have h5 := Int.eq_one_of_dvd_one (by positivity) h4
  omega

lemma norm_three : ‖(3:ℚ_[3])‖ = (3:ℝ)⁻¹ := by
  have := Padic.norm_p (p := 3)
  simpa using this

lemma finrank_adjoin (p : ℕ) (hp : p.Prime) (c : ℚ_[3]) (hc : ‖c‖ = (3:ℝ)⁻¹)
    (x : AlgebraicClosure ℚ_[3]) (hx : x ^ p = algebraMap ℚ_[3] (AlgebraicClosure ℚ_[3]) c) :
    Module.finrank ℚ_[3] ℚ_[3]⟮x⟯ = p := by
  have hirr : Irreducible (X ^ p - C c : ℚ_[3][X]) :=
    (X_pow_sub_C_irreducible_iff_of_prime hp).2 fun b => no_root p hp.two_le b c hc
  have hmon : (X ^ p - C c : ℚ_[3][X]).Monic := monic_X_pow_sub_C c hp.ne_zero
  have hroot : aeval x (X ^ p - C c : ℚ_[3][X]) = 0 := by simp [hx]
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hroot hmon
  have hint : IsIntegral ℚ_[3] x := ⟨_, hmon, hroot⟩
  rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]

lemma inf_bot (A B : IntermediateField ℚ_[3] (AlgebraicClosure ℚ_[3]))
    (h : Nat.gcd (Module.finrank ℚ_[3] A) (Module.finrank ℚ_[3] B) = 1) : A ⊓ B = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff]
  have h1 := IntermediateField.finrank_dvd_of_le_right (inf_le_left : A ⊓ B ≤ A)
  have h2 := IntermediateField.finrank_dvd_of_le_right (inf_le_right : A ⊓ B ≤ B)
  have h3 := Nat.dvd_gcd h1 h2
  rw [h] at h3
  exact Nat.dvd_one.1 h3

end Mo395670

open IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ_[3]) (n := 3) (by norm_num)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : AlgebraicClosure ℚ_[3]) (n := 2) (by norm_num)
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have h8 : (β - 1) ^ 3 = 8 := by linear_combination (β - 3) * hβ
  have hγ : (α * (β - 1) / 2) ^ 3 = 3 := by
    rw [div_pow, mul_pow, hα, h8]
    norm_num
  have hn3 : ‖(-3:ℚ_[3])‖ = (3:ℝ)⁻¹ := by rw [norm_neg, Mo395670.norm_three]
  have hE : Module.finrank ℚ_[3] ℚ_[3]⟮β⟯ = 2 :=
    Mo395670.finrank_adjoin 2 Nat.prime_two (-3) hn3 β (by rw [hβ, map_neg, map_ofNat])
  have hE1 : Module.finrank ℚ_[3] ℚ_[3]⟮α⟯ = 3 :=
    Mo395670.finrank_adjoin 3 Nat.prime_three 3 Mo395670.norm_three α (by rw [hα, map_ofNat])
  have hE2 : Module.finrank ℚ_[3] ℚ_[3]⟮α * (β - 1) / 2⟯ = 3 :=
    Mo395670.finrank_adjoin 3 Nat.prime_three 3 Mo395670.norm_three _ (by rw [hγ, map_ofNat])
  refine ⟨ℚ_[3]⟮β⟯, ℚ_[3]⟮α⟯, ℚ_[3]⟮α * (β - 1) / 2⟯, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Module.finite_of_finrank_pos (by rw [hE1]; norm_num)
  · exact Module.finite_of_finrank_pos (by rw [hE2]; norm_num)
  · exact Mo395670.inf_bot _ _ (by rw [hE1, hE]; norm_num)
  · exact Mo395670.inf_bot _ _ (by rw [hE2, hE]; norm_num)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hβeq : β = (α * (β - 1) / 2 + α * (β - 1) / 2) / α + 1 := by
      field_simp
      ring
    have ha : α ∈ ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮α * (β - 1) / 2⟯ :=
      (le_sup_left : ℚ_[3]⟮α⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ_[3] α)
    have hg : α * (β - 1) / 2 ∈ ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮α * (β - 1) / 2⟯ :=
      (le_sup_right : ℚ_[3]⟮α * (β - 1) / 2⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self ℚ_[3] _)
    have hmem := add_mem (div_mem (add_mem hg hg) ha) (one_mem (ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮α * (β - 1) / 2⟯))
    rw [← hβeq] at hmem
    exact hmem
  · rw [hE1]; norm_num
  · rw [hE2]; norm_num
