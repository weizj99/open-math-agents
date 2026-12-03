import OMAStatements.S_mo_347860

-- Problem: What does a partial map classifier look like as a sheaf?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_347860.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

namespace Mo347860

open CategoryTheory Opposite TopologicalSpace OMA.S_mo_347860

universe u v

variable {X : TopCat.{u}}

theorem res_res (S : X.Sheaf (Type v)) {V W T : Opens X} (h1 : W ≤ V) (h2 : T ≤ W)
    (s : S.1.obj (op V)) :
    restrictSection S h2 (restrictSection S h1 s) = restrictSection S (h2.trans h1) s := by
  unfold restrictSection
  rw [← Functor.map_comp_apply]
  rfl

theorem res_id (S : X.Sheaf (Type v)) {V : Opens X} (h : V ≤ V) (s : S.1.obj (op V)) :
    restrictSection S h s = s := by
  unfold restrictSection
  have : (homOfLE h).op = 𝟙 (op V) := rfl
  rw [this, Functor.map_id_apply]

/-- Sections agreeing on every member of a cover are equal. -/
theorem sep (S : X.Sheaf (Type v)) {ι : Type*} (U : ι → Opens X) (s t : S.1.obj (op (iSup U)))
    (h : ∀ i, restrictSection S (le_iSup U i) s = restrictSection S (le_iSup U i) t) : s = t := by
  have cpt : TopCat.Presheaf.IsCompatible S.1 U
      (fun i => restrictSection S (le_iSup U i) s) := by
    intro i j
    exact (res_res S (le_iSup U i) inf_le_left s).trans
      (res_res S (le_iSup U j) inf_le_right s).symm
  obtain ⟨g, -, hg⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types S.2 _ cpt
  have h1 : s = g := hg s (fun i => rfl)
  have h2 : t = g := hg t (fun i => (h i).symm)
  rw [h1, h2]

/-- The subsingleton subsheaf of restrictions of a partial section. -/
def ofPartial (S : X.Sheaf (Type v)) (U : Opens X) (p : PartialSection S U) :
    SubsingletonSections S U where
  sections W := {t | ∃ h : W ≤ p.1.1, restrictSection S h p.2 = t}
  within := fun ⟨h, _⟩ => h.trans p.1.2
  unique := by
    rintro V _ ⟨h, rfl⟩ _ ⟨h', rfl⟩
    rfl
  restrict := by
    rintro V W h _ ⟨h', rfl⟩
    exact ⟨h.trans h', (res_res S h' h p.2).symm⟩
  local_mem := by
    intro D s hs
    have hle : (⨆ W : D, W.1) ≤ p.1.1 := iSup_le fun W => (hs W).1
    refine ⟨hle, sep S (fun W : D => W.1) _ _ fun W => ?_⟩
    rw [res_res]
    exact (hs W).2

theorem describes_ofPartial (S : X.Sheaf (Type v)) (U : Opens X) (p : PartialSection S U) :
    Describes (ofPartial S U p) p := fun _ _ => Iff.rfl

theorem exists_describes (S : X.Sheaf (Type v)) (U : Opens X) (A : SubsingletonSections S U) :
    ∃ p : PartialSection S U, Describes A p := by
  classical
  let D : Set (Opens X) := {W | (A.sections W).Nonempty}
  let sf : ∀ W : D, S.1.obj (op W.1) := fun W => W.2.some
  have hsf : ∀ W : D, sf W ∈ A.sections W.1 := fun W => W.2.some_mem
  have cpt : TopCat.Presheaf.IsCompatible S.1 (fun W : D => W.1) sf := by
    intro i j
    exact A.unique _ (A.restrict inf_le_left (hsf i)) (A.restrict inf_le_right (hsf j))
  obtain ⟨g, hg, -⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types S.2 _ cpt
  have hmem : g ∈ A.sections (⨆ W : D, W.1) := by
    refine A.local_mem D g fun W => ?_
    have : restrictSection S (le_iSup (fun T : D => T.1) W) g = sf W := hg W
    rw [this]
    exact hsf W
  refine ⟨⟨⟨⨆ W : D, W.1, A.within hmem⟩, g⟩, ?_⟩
  intro W t
  constructor
  · intro ht
    have hW : W ≤ ⨆ W : D, W.1 := le_iSup (fun T : D => T.1) ⟨W, ⟨t, ht⟩⟩
    exact ⟨hW, A.unique W (A.restrict hW hmem) ht⟩
  · rintro ⟨h, rfl⟩
    exact A.restrict h hmem

theorem describes_unique (S : X.Sheaf (Type v)) (U : Opens X) (A : SubsingletonSections S U)
    (p q : PartialSection S U) (hp : Describes A p) (hq : Describes A q) : p = q := by
  obtain ⟨⟨V, hV⟩, s⟩ := p
  obtain ⟨⟨V', hV'⟩, s'⟩ := q
  have hs : s ∈ A.sections V := (hp V s).2 ⟨le_rfl, res_id S _ s⟩
  have hs' : s' ∈ A.sections V' := (hq V' s').2 ⟨le_rfl, res_id S _ s'⟩
  obtain ⟨h1, e1⟩ := (hq V s).1 hs
  obtain ⟨h2, -⟩ := (hp V' s').1 hs'
  have hVV : V = V' := le_antisymm h1 h2
  subst hVV
  rw [res_id] at e1
  subst e1
  rfl

theorem sections_ext (S : X.Sheaf (Type v)) (U : Opens X) (A B : SubsingletonSections S U)
    (h : A.sections = B.sections) : A = B := by
  cases A
  cases B
  simp only [SubsingletonSections.mk.injEq]
  exact h

end Mo347860

theorem OMA.solution : type_of% @OMA.S_mo_347860.main := by
  intro X S U
  refine ⟨⟨fun A => Classical.choose (Mo347860.exists_describes S U A),
    Mo347860.ofPartial S U, ?_, ?_⟩, ?_⟩
  · intro A
    apply Mo347860.sections_ext
    funext W
    ext t
    exact (Classical.choose_spec (Mo347860.exists_describes S U A) W t).symm
  · intro p
    exact Mo347860.describes_unique S U (Mo347860.ofPartial S U p) _ _
      (Classical.choose_spec (Mo347860.exists_describes S U _))
      (Mo347860.describes_ofPartial S U p)
  · intro A
    exact Classical.choose_spec (Mo347860.exists_describes S U A)
