import OMAStatements.S_arxiv_2103_00102

-- Problem: A characterization of the product of the rational numbers and complete Erdős space
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2103_00102.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS2103

open OMA.S_arxiv_2103_00102 Filter Topology

theorem le_logBound {X : Type*} [TopologicalSpace X] [CompactSpace X] (α : X → ℝ)
    (hpos : ∀ x, 0 < α x) (V : Set X) (hV : IsClosed V) (hc : ContinuousOn α V)
    {y : X} (hy : y ∈ V) : |Real.log (α y)| ≤ logBound α V := by
  have hcomp : IsCompact V := hV.isCompact
  have hcont : ContinuousOn (fun x => |Real.log (α x)|) V :=
    (hc.log (fun x _ => (hpos x).ne')).abs
  have hbdd : BddAbove ((fun x => |Real.log (α x)|) '' V) := hcomp.bddAbove_image hcont
  exact le_csSup (hbdd.insert 0) (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hy))

end LTS2103

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α hF hV hdisj hU hpos hone hlim hcont
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : ∃ n, x ∈ V n
  · obtain ⟨n, hn⟩ := hx
    exact (hcont n).continuousAt ((hV n).1.isOpen.mem_nhds hn)
  · have hxF : x ∈ F := by
      by_contra hxF
      have : x ∈ ⋃ n, V n := by rw [hU]; exact hxF
      exact hx (Set.mem_iUnion.mp this)
    have hlog : Tendsto (fun y => Real.log (α y)) (𝓝 x) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hev : ∀ᶠ n in atTop, OMA.S_arxiv_2103_00102.logBound α (V n) < ε :=
        hlim.eventually (gt_mem_nhds hε)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have hopen : IsOpen (⋂ n ∈ Finset.range N, (V n)ᶜ) :=
        isOpen_biInter_finset (fun n _ => (hV n).1.isClosed.isOpen_compl)
      have hmem : x ∈ ⋂ n ∈ Finset.range N, (V n)ᶜ := by
        simp only [Set.mem_iInter, Set.mem_compl_iff]
        intro n _ hn
        exact hx ⟨n, hn⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      simp only [Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range] at hy
      rw [Real.dist_eq, sub_zero]
      by_cases hyF : y ∈ F
      · rw [hone y hyF, Real.log_one, abs_zero]
        exact hε
      · have : y ∈ ⋃ n, V n := by rw [hU]; exact hyF
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp this
        have hnN : N ≤ n := by
          by_contra hlt
          exact hy n (not_le.mp hlt) hn
        exact lt_of_le_of_lt
          (LTS2103.le_logBound α hpos (V n) (hV n).1.isClosed (hcont n) hn) (hN n hnN)
    have hexp : Tendsto (fun y => Real.exp (Real.log (α y))) (𝓝 x) (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hlog
    have hfun : (fun y => Real.exp (Real.log (α y))) = α := by
      funext y
      exact Real.exp_log (hpos y)
    rw [hfun, Real.exp_zero] at hexp
    show Tendsto α (𝓝 x) (𝓝 (α x))
    rw [hone x hxF]
    exact hexp
