import OMAStatements.S_mo_484326

-- Problem: Is there any real connection between homology and the sewing lemma/boundary operator in rough paths theory?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_484326.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_484326.main := by
  intro V _ _ T g hg
  constructor
  · intro h
    refine ⟨fun t => g (0, t), ?_, ?_⟩
    · refine hg.comp (Continuous.continuousOn (by fun_prop)) ?_
      intro t ht
      exact ⟨le_refl (0 : ℝ), ht.1, ht.2⟩
    · intro s t hs hst htT
      have h1 := h 0 s t le_rfl hs hst htT
      rw [sub_sub, sub_eq_zero] at h1
      show g (s, t) = g (0, t) - g (0, s)
      rw [h1]
      abel
  · rintro ⟨f, -, hf⟩ s u t hs hsu hut htT
    rw [hf s t hs (hsu.trans hut) htT, hf s u hs hsu (hut.trans htT),
      hf u t (hs.trans hsu) hut htT]
    abel
