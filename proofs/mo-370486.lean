import OMAStatements.S_mo_370486

-- Problem: Cofinality for natural transformations
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_370486.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Limits

namespace LTS370486

universe uI uC uD vI vC vD

variable {I : Type uI} {C : Type uC} {D : Type uD}
  [Category.{vI} I] [Category.{vC} C] [Category.{vD} D]

/-- Two cones with the same vertex that agree on the image of an initial functor are equal. -/
theorem eq_of_app_eq (J : I ⥤ C) [J.Initial] {H : C ⥤ D} {X : D}
    (α β : (Functor.const C).obj X ⟶ H)
    (h : ∀ i, α.app (J.obj i) = β.app (J.obj i)) : α = β := by
  ext c
  have ha : α.app c = α.app (J.obj (Functor.Initial.lift J c)) ≫
      H.map (Functor.Initial.homToLift J c) := by
    simpa using α.naturality (Functor.Initial.homToLift J c)
  have hb : β.app c = β.app (J.obj (Functor.Initial.lift J c)) ≫
      H.map (Functor.Initial.homToLift J c) := by
    simpa using β.naturality (Functor.Initial.homToLift J c)
  rw [ha, hb, h]

end LTS370486

theorem OMA.solution : type_of% @OMA.S_mo_370486.main := by
  intro I C D _ _ _ J _ F G η hη X
  have : ∀ i : I, IsIso (η.app (J.obj i)) := hη
  constructor
  · intro α β hab
    apply LTS370486.eq_of_app_eq J
    intro i
    have h := congrArg (fun t => t.app (J.obj i)) hab
    simp only [NatTrans.comp_app] at h
    exact (cancel_mono (η.app (J.obj i))).mp h
  · intro γ
    let c' : Cone (J ⋙ F) :=
      { pt := X
        π :=
          { app := fun i => γ.app (J.obj i) ≫ inv (η.app (J.obj i))
            naturality := by
              intro i j g
              have h1 : inv (η.app (J.obj i)) ≫ F.map (J.map g) =
                  G.map (J.map g) ≫ inv (η.app (J.obj j)) := by
                rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
                exact η.naturality _
              have h2 : γ.app (J.obj i) ≫ G.map (J.map g) = γ.app (J.obj j) := by
                simpa using (γ.naturality (J.map g)).symm
              simp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_map,
                Functor.comp_obj, Category.id_comp, Category.assoc]
              rw [h1, ← Category.assoc, h2] } }
    refine ⟨(show (Functor.const C).obj X ⟶ F from (Functor.Initial.extendCone.obj c').π), ?_⟩
    apply LTS370486.eq_of_app_eq J
    intro i
    change (Functor.Initial.extendCone.obj c').π.app (J.obj i) ≫ η.app (J.obj i) = γ.app (J.obj i)
    rw [Functor.Initial.extendCone_obj_π_app, Functor.Initial.limit_cone_comp_aux]
    change (γ.app (J.obj i) ≫ inv (η.app (J.obj i))) ≫ η.app (J.obj i) = γ.app (J.obj i)
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
