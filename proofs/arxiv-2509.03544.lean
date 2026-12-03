import OMAStatements.S_arxiv_2509_03544

-- Problem: Detecting Causality with Conjugation Quandles over Dihedral Groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2509_03544.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

namespace HopfSum

lemma card_eq :
    ((Finset.univ : Finset (DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 ×
        DihedralGroup 5)).filter
      (fun x : DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 × DihedralGroup 5 =>
        x.2.1 = x.1⁻¹ * x.2.2.1 * x.1 ∧ x.2.2.1 = x.2.2.2⁻¹ * x.2.1 * x.2.2.2 ∧
        x.1 = x.2.2.1⁻¹ * x.1 * x.2.2.1 ∧ x.2.2.2 = x.2.2.1⁻¹ * x.2.2.2 * x.2.2.1)).card
      = 220 := by
  decide +kernel

end HopfSum

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  intro h
  have h2 := HopfSum.card_eq
  rw [h] at h2
  exact absurd h2 (by norm_num)
