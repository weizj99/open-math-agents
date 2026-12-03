import OMAStatements.S_mo_350307

-- Problem: Factorizing "compact" morphisms through "reflexive" objects (with respect to a given monad)
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_350307.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Limits

namespace Mo350307

/-- Pairs `(x, y)` with `2 y = 0`: the group `X ⊕ X[2]`. -/
def S (X : Type) [AddCommGroup X] : AddSubgroup (X × X) where
  carrier := {p | 2 • p.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at *
    rw [Prod.snd_add, smul_add, hp, hq, add_zero]
  neg_mem' := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at *
    rw [Prod.snd_neg, smul_neg, hp, neg_zero]

theorem S_prop {X : Type} [AddCommGroup X] (p : S X) : 2 • p.1.2 = 0 := p.2

def mapS {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) : S X →+ S Y where
  toFun p := ⟨(f p.1.1, f p.1.2), by
    show 2 • f p.1.2 = 0
    rw [← map_nsmul, S_prop p, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' p q := by
    apply Subtype.ext
    simp

def etaS (X : Type) [AddCommGroup X] : X →+ S X where
  toFun x := ⟨(x, 0), by show 2 • (0 : X) = 0; simp⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' p q := by
    apply Subtype.ext
    simp

theorem S_prop2 {X : Type} [AddCommGroup X] (q : S (S X)) : 2 • q.1.2.1.1 = 0 := by
  have h := S_prop q
  have h2 := congrArg (fun z : S X => z.1.1) h
  simpa using h2

def muS (X : Type) [AddCommGroup X] : S (S X) →+ S X where
  toFun q := ⟨(q.1.1.1.1, q.1.1.1.2 + q.1.2.1.1), by
    show 2 • (q.1.1.1.2 + q.1.2.1.1) = 0
    rw [smul_add, S_prop q.1.1, S_prop2 q, add_zero]⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' p q := by
    apply Subtype.ext
    simp [add_add_add_comm]

@[simp] theorem mapS_val {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) (p : S X) :
    (mapS f p).1 = (f p.1.1, f p.1.2) := rfl
@[simp] theorem etaS_val {X : Type} [AddCommGroup X] (x : X) : (etaS X x).1 = (x, 0) := rfl
@[simp] theorem muS_val {X : Type} [AddCommGroup X] (q : S (S X)) :
    (muS X q).1 = (q.1.1.1.1, q.1.1.1.2 + q.1.2.1.1) := rfl

/-- The monad `X ↦ X ⊕ X[2]` on abelian groups (a square-zero extension of the identity). -/
def T : Monad AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of (S X)
  map f := AddCommGrpCat.ofHom (mapS f.hom)
  map_id X := by
    ext p <;> rfl
  map_comp f g := by
    ext p <;> rfl
  η := { app := fun X => AddCommGrpCat.ofHom (etaS X)
         naturality := by
           intro X Y f
           ext p <;> simp }
  μ := { app := fun X => AddCommGrpCat.ofHom (muS X)
         naturality := by
           intro X Y f
           ext p <;> simp }
  assoc X := by
    ext p <;> simp [add_assoc]
  left_unit X := by
    ext p <;> simp
  right_unit X := by
    ext p <;> simp

theorem T_map_apply {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) (p : S X) :
    ((T.map f).hom p).1 = (f.hom p.1.1, f.hom p.1.2) := rfl

theorem T_eta_apply (X : AddCommGrpCat.{0}) (x : X) : ((T.η.app X).hom x).1 = (x, 0) := rfl

theorem eta_inj (X : AddCommGrpCat.{0}) : Function.Injective (T.η.app X).hom := by
  intro x y h
  exact congrArg (fun z : S X => z.1.1) h

theorem map_inj {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y) (hf : Function.Injective f.hom) :
    Function.Injective (T.map f).hom := by
  intro p q h
  have h1 : f.hom p.1.1 = f.hom q.1.1 := congrArg (fun z : S Y => z.1.1) h
  have h2 : f.hom p.1.2 = f.hom q.1.2 := congrArg (fun z : S Y => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (hf h1) (hf h2)

theorem inj_of_map_inj {X Y : AddCommGrpCat.{0}} (f : X ⟶ Y)
    (hf : Function.Injective (T.map f).hom) : Function.Injective f.hom := by
  intro x y h
  have : (T.map f).hom ((T.η.app X).hom x) = (T.map f).hom ((T.η.app X).hom y) := by
    apply Subtype.ext
    show (f.hom x, f.hom (0 : X)) = (f.hom y, f.hom (0 : X))
    rw [h]
  exact eta_inj X (hf this)

def fAdd : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

def hAdd : S (ZMod 4) →+ ZMod 2 := fAdd.comp ((AddMonoidHom.fst _ _).comp (S (ZMod 4)).subtype)

theorem key4 : ∀ y : ZMod 4, 2 • y = 0 → fAdd y = 0 := by decide

end Mo350307

open Mo350307 in
theorem OMA.solution : type_of% @OMA.S_mo_350307.main := by
  refine ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, inferInstance, T, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (AddCommGrpCat.mono_iff_injective _).2 (eta_inj a)
  · constructor
    intro X Y f hf
    exact (AddCommGrpCat.mono_iff_injective _).2
      (map_inj f ((AddCommGrpCat.mono_iff_injective _).1 hf))
  · constructor
    intro X Y f hf
    exact (AddCommGrpCat.mono_iff_injective _).2
      (inj_of_map_inj f ((AddCommGrpCat.mono_iff_injective _).1 hf))
  · refine ⟨AddCommGrpCat.of (ZMod 4), AddCommGrpCat.of (ZMod 2), AddCommGrpCat.ofHom fAdd,
      ⟨AddCommGrpCat.ofHom hAdd, ?_⟩, ?_⟩
    · ext p
      apply Subtype.ext
      refine Prod.ext rfl ?_
      exact (key4 p.1.2 (S_prop p)).symm
    · rintro ⟨c, hc, g, k, hgk⟩
      have hsurj : Function.Surjective (T.η.app c).hom :=
        ((ConcreteCategory.isIso_iff_bijective (T.η.app c)).1 hc).2
      have htor : ∀ z : c, 2 • z = 0 → z = 0 := by
        intro z hz
        obtain ⟨x, hx⟩ := hsurj ⟨(0, z), hz⟩
        have h2 : (0 : c) = z := congrArg (fun w : S c => w.1.2) hx
        exact h2.symm
      have h1 : g.hom (1 : ZMod 4) = 0 := by
        apply htor
        apply htor
        rw [← map_nsmul, ← map_nsmul]
        have : (2 • 2 • (1 : ZMod 4)) = 0 := by decide
        rw [this, map_zero]
      have h3 : fAdd 1 = k.hom (g.hom 1) := by
        have := congrArg (fun m => m.hom (1 : ZMod 4)) hgk
        exact this.symm
      rw [h1, map_zero] at h3
      revert h3
      decide
