import OMAStatements.S_mo_371955

-- Problem: Conditions on the inequality with a gauge norm
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_371955.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Set

namespace LTS371955

theorem key (t : ℝ) (ht : 1 ≤ t) :
    (∫ s in (0:ℝ)..t, Set.indicator (Iic (1:ℝ)) (fun _ => (1:ℝ)) s) = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Iic]
  have h : Ioc (0:ℝ) t ∩ Iic 1 = Ioc 0 1 := by
    ext s
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    constructor
    · rintro ⟨⟨a, _⟩, c⟩
      exact ⟨a, c⟩
    · rintro ⟨a, c⟩
      exact ⟨⟨a, c.trans ht⟩, c⟩
  rw [h, ← intervalIntegral.integral_of_le zero_le_one]
  simp

end LTS371955

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  refine ⟨fun t ht => LTS371955.key t ht, ?_, ?_⟩
  · show (∫ t in (0:ℝ)..1, t * (Set.indicator (Iic (1:ℝ)) (fun _ => (1:ℝ)) t)^2) = 1/2
    have h : (∫ t in (0:ℝ)..1, t * (Set.indicator (Iic (1:ℝ)) (fun _ => (1:ℝ)) t)^2)
        = ∫ t in (0:ℝ)..1, t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      simp [indicator_of_mem (show t ∈ Iic (1:ℝ) from ht.2)]
    rw [h, integral_id]
    norm_num
  · show ¬ IntegrableOn (fun t : ℝ =>
      t * ((∫ s in (0:ℝ)..t, Set.indicator (Iic (1:ℝ)) (fun _ => (1:ℝ)) s) / t)^2) (Ioi 1)
    intro h
    apply not_integrableOn_Ioi_inv (a := (1:ℝ))
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t ht
    have ht' : (1:ℝ) < t := ht
    have ht0 : t ≠ 0 := by linarith
    simp only
    rw [LTS371955.key t ht'.le]
    field_simp
