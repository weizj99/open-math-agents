import OMAStatements.S_mo_427888

-- Problem: When do geometric morphisms lead to periodic adjoints?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_427888.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Limits Opposite

namespace Mo427888
open OMA.S_mo_427888

/-- The one-point object (a zero object of `Shape`). -/
def pt : Shape := (false : Bool)
/-- The two-point object. -/
def two : Shape := (true : Bool)

def toZ (c : Shape) : c ⟶ pt :=
  InducedCategory.homMk ⟨fun _ => (0 : Fin 1), rfl⟩

def fromZ (c : Shape) : pt ⟶ c :=
  InducedCategory.homMk ⟨fun _ => (pts c).point, rfl⟩

theorem toZ_uniq {c : Shape} (f g : c ⟶ pt) : f = g := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  exact Subsingleton.elim (α := Fin 1) _ _

theorem fromZ_uniq {c : Shape} (f g : pt ⟶ c) : f = g := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  have hx : x = (pts false).point := Subsingleton.elim (α := Fin 1) _ _
  rw [hx]
  exact f.hom.map_point.trans g.hom.map_point.symm

/-- Evaluation at the one-point object. -/
abbrev e : Psh ⥤ Type where
  obj F := F.obj (op pt)
  map α := α.app (op pt)

/-- Constant presheaves. -/
def d : Type ⥤ Psh := Functor.const Shapeᵒᵖ

def adj1 : e ⊣ d :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F X =>
        { toFun := fun g =>
            { app := fun c => F.map (fromZ c.unop).op ≫ g
              naturality := by
                intro c c' f
                have h : f ≫ (fromZ c'.unop).op = (fromZ c.unop).op :=
                  Quiver.Hom.unop_inj (fromZ_uniq _ _)
                change F.map f ≫ F.map (fromZ c'.unop).op ≫ g
                  = (F.map (fromZ c.unop).op ≫ g) ≫ 𝟙 X
                rw [← Category.assoc, ← F.map_comp, h, Category.comp_id] }
          invFun := fun α => α.app (op pt)
          left_inv := by
            intro g
            have h : fromZ pt = 𝟙 pt := fromZ_uniq _ _
            change F.map (fromZ pt).op ≫ g = g
            rw [h, op_id, F.map_id]
            exact Category.id_comp g
          right_inv := by
            intro α
            ext c : 2
            have h := α.naturality (fromZ c.unop).op
            change F.map (fromZ c.unop).op ≫ α.app (op pt) = α.app c
            rw [h]
            exact Category.comp_id _ }
      homEquiv_naturality_left_symm := by
        intros
        rfl
      homEquiv_naturality_right := by
        intros
        rfl }

def adj2 : d ⊣ e :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X F =>
        { toFun := fun α => α.app (op pt)
          invFun := fun g =>
            { app := fun c => g ≫ F.map (toZ c.unop).op
              naturality := by
                intro c c' f
                have h : (toZ c.unop).op ≫ f = (toZ c'.unop).op :=
                  Quiver.Hom.unop_inj (toZ_uniq _ _)
                change 𝟙 X ≫ g ≫ F.map (toZ c'.unop).op
                  = (g ≫ F.map (toZ c.unop).op) ≫ F.map f
                rw [Category.assoc, ← F.map_comp, h, Category.id_comp] }
          left_inv := by
            intro α
            ext c : 2
            have h := α.naturality (toZ c.unop).op
            change α.app (op pt) ≫ F.map (toZ c.unop).op = α.app c
            rw [← h]
            exact Category.id_comp _
          right_inv := by
            intro g
            have h : toZ pt = 𝟙 pt := toZ_uniq _ _
            change g ≫ F.map (toZ pt).op = g
            rw [h, op_id, F.map_id]
            exact Category.comp_id g }
      homEquiv_naturality_left_symm := by
        intros
        rfl
      homEquiv_naturality_right := by
        intros
        rfl }

theorem d_full : d.Full where
  map_surjective := by
    intro X Y α
    refine ⟨α.app (op pt), ?_⟩
    ext c : 2
    have h := α.naturality (toZ c.unop).op
    simpa [d] using h.symm

theorem d_faithful : d.Faithful where
  map_injective := by
    intro X Y f g h
    exact congrArg (fun α : d.obj X ⟶ d.obj Y => α.app (op pt)) h

theorem id_ne : (𝟙 two : two ⟶ two) ≠ toZ two ≫ fromZ two := by
  intro h
  have h2 := congrArg (fun f : two ⟶ two => f.hom.toFun true) h
  exact Bool.noConfusion h2

theorem d_not_essSurj : ¬ d.EssSurj := by
  intro hE
  obtain ⟨X, ⟨φ⟩⟩ := hE.mem_essImage (yoneda.obj two)
  apply id_ne
  have hn := φ.inv.naturality (fromZ two).op
  have h1 : (yoneda.obj two).map (fromZ two).op (𝟙 two)
      = (yoneda.obj two).map (fromZ two).op (toZ two ≫ fromZ two) := fromZ_uniq _ _
  have h2 := congrArg (φ.inv.app (op pt)) h1
  have h3 : ∀ a : (yoneda.obj two).obj (op two),
      φ.inv.app (op pt) ((yoneda.obj two).map (fromZ two).op a) = φ.inv.app (op two) a :=
    fun a => by
      exact ConcreteCategory.congr_hom hn a
  rw [h3, h3] at h2
  have h4 := congrArg (φ.hom.app (op two)) h2
  have h5 : ∀ a : (yoneda.obj two).obj (op two),
      φ.hom.app (op two) (φ.inv.app (op two) a) = a := fun a => by
    exact ConcreteCategory.congr_hom
      (congrArg (fun α : yoneda.obj two ⟶ yoneda.obj two => α.app (op two)) φ.inv_hom_id) a
  rw [h5, h5] at h4
  exact h4

end Mo427888

theorem OMA.solution : type_of% @OMA.S_mo_427888.main := by
  refine ⟨Mo427888.e, Mo427888.d, ⟨Mo427888.adj1⟩, ⟨Mo427888.adj2⟩, ?_,
    Mo427888.d_full, Mo427888.d_faithful, Mo427888.d_not_essSurj⟩
  have := Mo427888.adj1.rightAdjoint_preservesLimits
  infer_instance
