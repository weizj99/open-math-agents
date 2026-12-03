import OMAStatements.S_mo_159093

-- Problem: Weak convergence in the space of Lipschitz Functions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_159093.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hfs hlim
  constructor
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h1 : Filter.Tendsto (fun n => dist (fs n x) (fs n y)) Filter.atTop
        (nhds (dist (f x) (f y))) := (hlim x hx).dist (hlim y hy)
    refine le_of_tendsto' h1 ?_
    intro n
    exact (lipschitzOnWith_iff_dist_le_mul.mp (hfs n).1) x hx y hy
  · have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    have h1 := hlim 0 h0
    have h2 : Filter.Tendsto (fun n => fs n 0) Filter.atTop (nhds (0 : ℝ)) := by
      have : (fun n => fs n 0) = fun _ => (0 : ℝ) := funext fun n => (hfs n).2
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
