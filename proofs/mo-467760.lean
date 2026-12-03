import OMAStatements.S_mo_467760

-- Problem: Preservation of Kan extensions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_467760.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo467760
open CategoryTheory Bicategory
universe w v u w' v' u'

variable {B : Type u} {D : Type u'} [Bicategory.{w,v} B] [Bicategory.{w',v'} D]
  (F : Pseudofunctor B D)

theorem keyL {a b c : B} (i : a ⟶ b) {f : a ⟶ c} {l k : b ⟶ c} (η : f ⟶ i ≫ l) (t : l ⟶ k) :
    F.map₂ (η ≫ i ◁ t) ≫ (F.mapComp i k).hom
      = (F.map₂ η ≫ (F.mapComp i l).hom) ≫ F.map i ◁ F.map₂ t := by
  rw [F.map₂_comp, F.map₂_whisker_left]
  simp

theorem keyR {a b c : B} (i : a ⟶ b) {f : a ⟶ c} {l k : b ⟶ c} (eps : i ≫ l ⟶ f) (t : k ⟶ l) :
    (F.mapComp i k).inv ≫ F.map₂ (i ◁ t ≫ eps)
      = F.map i ◁ F.map₂ t ≫ ((F.mapComp i l).inv ≫ F.map₂ eps) := by
  rw [F.map₂_comp, F.map₂_whisker_left]
  simp

theorem inj [∀ a b, (F.mapFunctor a b).Faithful] {a b : B} {f g : a ⟶ b} {x y : f ⟶ g}
    (h : F.map₂ x = F.map₂ y) : x = y :=
  (F.mapFunctor a b).map_injective h

theorem surj [∀ a b, (F.mapFunctor a b).Full] {a b : B} {f g : a ⟶ b}
    (y : F.map f ⟶ F.map g) : ∃ x : f ⟶ g, F.map₂ x = y :=
  (F.mapFunctor a b).map_surjective y

end Mo467760

open CategoryTheory Bicategory in
theorem OMA.solution : type_of% @OMA.S_mo_467760.main := by
  intro B D _ _ F _ _ a b c i f l
  constructor
  · intro eta h k
    have hk := h (F.map k)
    constructor
    · intro t1 t2 e
      simp only at e
      apply Mo467760.inj F
      apply hk.1
      simp only
      rw [← Mo467760.keyL, ← Mo467760.keyL, e]
    · intro s
      obtain ⟨t', ht'⟩ := hk.2 (F.map₂ s ≫ (F.mapComp i k).hom)
      obtain ⟨t, rfl⟩ := Mo467760.surj F t'
      refine ⟨t, ?_⟩
      simp only at ht' ⊢
      rw [← Mo467760.keyL] at ht'
      exact Mo467760.inj F ((cancel_mono _).mp ht')
  · intro eps h k
    have hk := h (F.map k)
    constructor
    · intro t1 t2 e
      simp only at e
      apply Mo467760.inj F
      apply hk.1
      simp only
      rw [← Mo467760.keyR, ← Mo467760.keyR, e]
    · intro s
      obtain ⟨t', ht'⟩ := hk.2 ((F.mapComp i k).inv ≫ F.map₂ s)
      obtain ⟨t, rfl⟩ := Mo467760.surj F t'
      refine ⟨t, ?_⟩
      simp only at ht' ⊢
      rw [← Mo467760.keyR] at ht'
      exact Mo467760.inj F ((cancel_epi _).mp ht')
