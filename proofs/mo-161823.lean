import OMAStatements.S_mo_161823

-- Problem: Analytic version of the Cartan lemma
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_161823.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo161823Sol

theorem analyticOn_sum' {n : ℕ} {M : Set (Fin n → ℝ)} (f : Fin n → (Fin n → ℝ) → ℝ)
    (hf : ∀ i, AnalyticOn ℝ (f i) M) : AnalyticOn ℝ (fun x => ∑ i, f i x) M := by
  have h : ∀ s : Finset (Fin n), AnalyticOn ℝ (fun x => ∑ i ∈ s, f i x) M := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (analyticOn_const : AnalyticOn ℝ (fun _ : Fin n → ℝ => (0 : ℝ)) M)
    | insert i s hi ih =>
      have := (hf i).add ih
      refine this.congr ?_
      intro x _
      simp [Finset.sum_insert hi]
  exact h Finset.univ

end Mo161823Sol

theorem OMA.solution : type_of% @OMA.S_mo_161823.main := by
  intro n M _ a b ha hb hne hw
  obtain ⟨haA, _⟩ := ha
  obtain ⟨hbA, hbS, hbN⟩ := hb
  have hD : ∀ x ∈ M, (∑ k, a k x * a k x) ≠ 0 := by
    intro x hx
    obtain ⟨i, hi⟩ := hne x hx
    have : 0 < ∑ k, a k x * a k x :=
      Finset.sum_pos' (fun k _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
    exact this.ne'
  refine ⟨fun j x => (∑ i, a i x * b i j x) / (∑ k, a k x * a k x), ⟨?_, ?_⟩, ?_⟩
  · intro j
    exact AnalyticOn.div
      (Mo161823Sol.analyticOn_sum' (fun i x => a i x * b i j x) (fun i => (haA i).mul (hbA i j)))
      (Mo161823Sol.analyticOn_sum' (fun k x => a k x * a k x) (fun k => (haA k).mul (haA k)))
      hD
  · intro x hx v hv
    have h0 : ∑ j, v j * ∑ i, a i x * b i j x = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      have h := hbN x hx v hv i
      calc ∑ j, v j * (a i x * b i j x) = a i x * ∑ j, v j * b i j x := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
        _ = 0 := by rw [h, mul_zero]
    show ∑ j, v j * ((∑ i, a i x * b i j x) / (∑ k, a k x * a k x)) = 0
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, h0, zero_div]
  · intro x hx i j
    have hD' := hD x hx
    show a i x * ((∑ k, a k x * b k j x) / (∑ k, a k x * a k x))
      - a j x * ((∑ k, a k x * b k i x) / (∑ k, a k x * a k x)) = b i j x
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD']
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have h1 := hw x hx i j k
    have h2 := hbS x hx k j
    have h3 := hbS x hx k i
    rw [h2, h3]
    linear_combination (-(a k x)) * h1
