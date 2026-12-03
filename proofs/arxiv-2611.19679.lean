import OMAStatements.S_arxiv_2611_19679

-- Problem: A discontinuous time to collision feedback: well posedness, regularity of the collision-time map, and residual stability of its Hamilton Jacobi approximations
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2611_19679.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace TtcAux
open OMA.S_arxiv_2611_19679

lemma ttc_eq (Z : Prediction) (T s : ℝ) (x : State) (c : ℝ)
    (h : firstContact Z T s x c) : ttc Z T s x = c - s := by
  obtain ⟨hl, hcT, hneg⟩ := h
  unfold ttc
  have : IsLeast (insert T {r | r ∈ Set.Icc s T ∧ (Z s x r).1 = 0 ∧ (Z s x r).2 < 0}) c := by
    refine ⟨Set.mem_insert_of_mem _ ⟨hl.1.1, hl.1.2, hneg⟩, ?_⟩
    rintro r (rfl | ⟨hr, hr0, -⟩)
    · exact hcT.le
    · exact hl.2 ⟨hr, hr0⟩
  rw [this.csInf_eq]

end TtcAux

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19679.main := by
  intro Z T hinit hco hcont s x hdom k hk0 hk
  obtain ⟨hs0, hsT, hx, c, hc⟩ := hdom
  have httc := TtcAux.ttc_eq Z T s x c hc
  rw [httc] at hk ⊢
  obtain ⟨hl, hcT, hneg⟩ := hc
  have hcs : c ≤ T := hl.1.1.2
  have hsI : s ∈ Set.Icc 0 (T + 1) := ⟨hs0, by linarith⟩
  have hs'I : s + k ∈ Set.Icc 0 (T + 1) := ⟨by linarith, by linarith⟩
  have hZ : ∀ u ∈ Set.Icc 0 (T + 1), Z (s + k) (Z s x (s + k)) u = Z s x u :=
    fun u hu => hco s hsI x (s + k) hs'I u hu
  have hsub : ∀ u ∈ Set.Icc (s + k) T, u ∈ Set.Icc 0 (T + 1) :=
    fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcI : c ∈ Set.Icc (s + k) T := ⟨by linarith, hcs⟩
  have hfc : OMA.S_arxiv_2611_19679.firstContact Z T (s + k) (Z s x (s + k)) c := by
    refine ⟨⟨⟨hcI, ?_⟩, ?_⟩, hcT, ?_⟩
    · rw [hZ c (hsub c hcI)]; exact hl.1.2
    · rintro r ⟨hr, hr0⟩
      rw [hZ r (hsub r hr)] at hr0
      exact hl.2 ⟨⟨by linarith [hr.1], hr.2⟩, hr0⟩
    · rw [hZ c (hsub c hcI)]; exact hneg
  have hpos : 0 < (Z s x (s + k)).1 := by
    by_contra hnp
    rw [not_lt] at hnp
    have hcontS : ContinuousOn (fun r => (Z s x r).1) (Set.Icc s (s + k)) :=
      (hcont s hsI x).mono (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have h0 : (0 : ℝ) ∈ Set.Icc ((fun r => (Z s x r).1) (s + k)) ((fun r => (Z s x r).1) s) := by
      refine ⟨hnp, ?_⟩
      show 0 ≤ (Z s x s).1
      rw [hinit s hsI x]; exact hx.le
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (by linarith) hcontS h0
    have := hl.2 ⟨⟨hr.1, by linarith [hr.2]⟩, hr0⟩
    linarith [hr.2]
  refine ⟨⟨by linarith, by linarith, hpos, c, hfc⟩, ?_⟩
  rw [TtcAux.ttc_eq Z T (s + k) _ c hfc]; ring
