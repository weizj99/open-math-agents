import OMAStatements.S_mo_366789

-- Problem: Local solvability and Cauchy-Kovalevskaya theorem for PDEs
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_366789.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo366789Aux

open OMA.S_mo_366789 Topology Filter

/-- The jet with `u_tt = 1` and every other coordinate zero. It satisfies both equations,
but violates the differential consequence `u_tt = v_t` of the first one. -/
def badJet : Jet := ⟨(0, 0), ⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩

theorem badJet_inV : InV badJet := by
  constructor <;> rfl

theorem badJet_not_inS : ¬ InS badJet := by
  rintro ⟨-, U, W, -, -, hev, hU, hW⟩
  have h1 : Dt U =ᶠ[𝓝 badJet.base] W := hev.mono fun p hp => hp.1
  have h2 : Dt (Dt U) badJet.base = Dt W badJet.base := by
    show fderiv ℝ (Dt U) badJet.base (1, 0) = fderiv ℝ W badJet.base (1, 0)
    rw [h1.fderiv_eq]
  have h3 : Dt (Dt U) badJet.base = 1 := congrArg Coords.tt hU
  have h4 : Dt W badJet.base = 0 := congrArg Coords.t hW
  rw [h3, h4] at h2
  exact one_ne_zero h2

end Mo366789Aux

theorem OMA.solution : type_of% @OMA.S_mo_366789.main := by
  intro h
  have h' : Mo366789Aux.badJet ∈ {J | OMA.S_mo_366789.InS J} := by
    rw [← h]
    exact Mo366789Aux.badJet_inV
  exact Mo366789Aux.badJet_not_inS h'
