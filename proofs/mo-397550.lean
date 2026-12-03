import OMAStatements.S_mo_397550

-- Problem: When is a right lifting property closed under pushouts?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_397550.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397550.main := by
  intro X Y _ _ f
  constructor
  · intro h x₁ x₂ hx
    have hP : OMA.S_mo_397550.LiftsAgainstTerminal f PUnit := by
      intro g y hg
      exact ⟨g PUnit.unit, hg _, fun a => by cases a; rfl⟩
    have h2 := h PUnit PUnit hP hP
    let g : C(PUnit ⊕ PUnit, X) :=
      ⟨Sum.elim (fun _ => x₁) (fun _ => x₂), by
        exact Continuous.sumElim continuous_const continuous_const⟩
    obtain ⟨x, -, hx'⟩ := h2 g (f x₂) (by
      intro a
      rcases a with a | a
      · exact hx
      · rfl)
    have e1 : x₁ = x := hx' (Sum.inl PUnit.unit)
    have e2 : x₂ = x := hx' (Sum.inr PUnit.unit)
    rw [e1, e2]
  · intro hf A B _ _ hA _ g y hg
    by_cases hne : Nonempty (A ⊕ B)
    · obtain ⟨c⟩ := hne
      exact ⟨g c, hg c, fun a => hf ((hg a).trans (hg c).symm)⟩
    · have hA' : ∀ a : A, False := fun a => hne ⟨Sum.inl a⟩
      obtain ⟨x, hx, -⟩ := hA (g.comp ⟨Sum.inl, continuous_inl⟩) y (fun a => (hA' a).elim)
      exact ⟨x, hx, fun a => (hne ⟨a⟩).elim⟩
