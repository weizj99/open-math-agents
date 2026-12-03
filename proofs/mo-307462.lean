import OMAStatements.S_mo_307462

-- Problem: Isomorphism of functors from isomorphism of of their endomorphisms
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_307462.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo307462

open CategoryTheory CategoryTheory.Limits

/-- The functor `Discrete Bool ⥤ Type` that is a point at `b` and empty elsewhere. -/
def P (b : Bool) : Discrete Bool ⥤ Type := Discrete.functor (fun c => PLift (c = b))

/-- Evaluation at `b`. -/
abbrev ev (b : Bool) : (Discrete Bool ⥤ Type) ⥤ Type :=
  (evaluation (Discrete Bool) Type).obj ⟨b⟩

/-- The map `P b ⟶ X` picking out `x : X b`. -/
def pick (b : Bool) (X : Discrete Bool ⥤ Type) (x : X.obj ⟨b⟩) : P b ⟶ X :=
  Discrete.natTrans (fun c => TypeCat.ofHom (fun h : PLift (c.as = b) =>
    X.map (eqToHom (congrArg Discrete.mk h.down.symm)) x))

theorem pick_app (b : Bool) (X : Discrete Bool ⥤ Type) (x : X.obj ⟨b⟩) (y : (ev b).obj (P b)) :
    (ev b).map (pick b X x) y = x := by
  simp [pick]
  rfl

theorem P_empty (y : (ev false).obj (P true)) : False := by
  have z : PLift (false = true) := y
  exact Bool.noConfusion z.down

def pt (b : Bool) : (ev b).obj (P b) := (⟨rfl⟩ : PLift (b = b))

theorem end_trivial (b : Bool) (α : ev b ⟶ ev b) : α = 𝟙 (ev b) := by
  ext X x
  have h := NatTrans.naturality_apply α (pick b X x) (pt b)
  rw [pick_app, pick_app] at h
  exact h

end Mo307462

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_307462.main := by
  refine ⟨Discrete Bool ⥤ Type, inferInstance, Mo307462.ev true, Mo307462.ev false,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨?_⟩, ⟨?_⟩⟩
  · exact
      { toFun := fun _ => 𝟙 _
        invFun := fun _ => 𝟙 _
        left_inv := fun a => (Mo307462.end_trivial true a).symm
        right_inv := fun a => (Mo307462.end_trivial false a).symm
        map_mul' := fun a b => (Mo307462.end_trivial false _).symm }
  · intro e
    exact Mo307462.P_empty (e.hom.app (Mo307462.P true) (Mo307462.pt true))
