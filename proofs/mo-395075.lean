import OMAStatements.S_mo_395075

-- Problem: Additivity of squared Schatten $p$-norm with respect to spatial partition
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_395075.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_395075.main := by
  intro d _ A _ p _ s hs
  unfold OMA.S_mo_395075.schattenSq
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun w => iSup_le fun hw => ?_
  have key : (∑ i, (w i : ENNReal) * ∫⁻ x in Set.univ, ‖A (u i) x‖ₑ ^ 2)
      = (∑ i, (w i : ENNReal) * ∫⁻ x in s, ‖A (u i) x‖ₑ ^ 2)
        + ∑ i, (w i : ENNReal) * ∫⁻ x in sᶜ, ‖A (u i) x‖ₑ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.restrict_univ, ← lintegral_add_compl _ hs, mul_add]
  rw [key]
  refine add_le_add ?_ ?_
  · exact le_iSup_of_le n <| le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le w <|
      le_iSup_of_le hw le_rfl
  · exact le_iSup_of_le n <| le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le w <|
      le_iSup_of_le hw le_rfl
