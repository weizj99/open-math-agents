import OMAStatements.S_mo_513908

-- Problem: Are there intuitive geometric interpretations of the spectral theorem beyond finite-dimensional Euclidean spaces?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_513908.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Analysis.InnerProductSpace.Spectrum

theorem OMA.solution : type_of% @OMA.S_mo_513908.main := by
  intro E _ _ _ n T hT hn
  refine ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn, fun i => ?_⟩
  have h := hT.apply_eigenvectorBasis hn i
  simpa using h
