import OMAStatements.S_mo_208013

-- Problem: Connection and reduction of the structure group
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_208013.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO208013
open Filter Topology OMA.S_mo_208013

theorem sol : type_of% @OMA.S_mo_208013.main := by
  intro p _ H _ X _ _ U hU φ hφ x hx dφ hd g hg v
  have hgH : g ∈ H := by
    obtain ⟨h, hh, he⟩ := hφ x hx
    have hEq : h = g := Units.ext (he.trans hg.symm)
    exact hEq ▸ hh
  refine ⟨fun t => φ (x - t • v) * (↑(g⁻¹) : Op p), ?_, ?_, ?_⟩
  · simp [← hg]
  · have hcont : Continuous (fun t : ℝ => x - t • v) := by fun_prop
    have hmem : (fun t : ℝ => x - t • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
    filter_upwards [hmem] with t ht
    obtain ⟨h, hh, he⟩ := hφ _ ht
    exact ⟨h * g⁻¹, H.mul_mem hh (H.inv_mem hgH), by simp [he]⟩
  · have h1 : HasDerivAt (fun t : ℝ => x - t • v) (-v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub x
    have hd' : HasFDerivAt φ dφ (x - (0 : ℝ) • v) := by simpa using hd
    have h2 : HasDerivAt (fun t : ℝ => φ (x - t • v)) (dφ (-v)) 0 :=
      hd'.comp_hasDerivAt 0 h1
    have h3 := h2.mul_const (↑(g⁻¹) : Op p)
    have hval : -(dφ v * (↑(g⁻¹) : Op p)) = dφ (-v) * (↑(g⁻¹) : Op p) := by
      rw [map_neg]; exact (neg_mul (dφ v) (↑(g⁻¹) : Op p)).symm
    rw [hval]
    exact h3

end MO208013

theorem OMA.solution : type_of% @OMA.S_mo_208013.main := MO208013.sol
