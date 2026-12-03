import OMAStatements.S_mo_369270

-- Problem: Interlocking (weak) factorization systems
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_369270.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo369270

open CategoryTheory OMA.S_mo_369270

universe u

/-- A type with the discrete order. -/
structure Disc (α : Type u) : Type u where
  val : α

instance (α : Type u) : PartialOrder (Disc α) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

/-- Build a morphism of `PartOrd` from a monotone function. -/
def mk {X Y : PartOrd.{u}} (f : X → Y) (hf : Monotone f) : X ⟶ Y :=
  ConcreteCategory.ofHom (C := PartOrd) ({ toFun := f, monotone' := hf } : X →o Y)

theorem hom_mono {X Y : PartOrd.{u}} (f : X ⟶ Y) : Monotone f := f.hom.monotone

theorem sq_apply {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f e m g) (a : A) : m (f a) = g (e a) := by
  have h : (f ≫ m) a = (e ≫ g) a := by rw [sq.w]
  exact h

theorem comp_eq_apply {X Y Z : PartOrd.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (w : f ≫ g = h) (x : X) : g (f x) = h x := by
  have h2 : (f ≫ g) x = h x := by rw [w]
  exact h2

/-- Surjections lift uniquely against order embeddings. -/
theorem lift_unique {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y}
    (he : surjections e) (hm : orderEmbeddings m) {f : A ⟶ X} {g : B ⟶ Y}
    (sq : CommSq f e m g) : ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  have hinj : Function.Injective m := fun x y h => le_antisymm (hm h.le) (hm h.ge)
  have hw : ∀ a, m (f a) = g (e a) := sq_apply sq
  choose s hs using he
  have key : ∀ b, m (f (s b)) = g b := fun b => by rw [hw, hs]
  refine ⟨mk (fun b => f (s b)) ?_, ⟨?_, ?_⟩, ?_⟩
  · intro b c h
    apply hm
    rw [key, key]
    exact hom_mono g h
  · apply PartOrd.ext
    intro a
    apply hinj
    show m (f (s (e a))) = m (f a)
    rw [key, hw]
  · apply PartOrd.ext
    intro b
    exact key b
  · rintro d ⟨_, h2⟩
    apply PartOrd.ext
    intro b
    apply hinj
    show m (d b) = m (f (s b))
    rw [key]
    exact comp_eq_apply h2 b

theorem lifting_of {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y}
    (he : surjections e) (hm : orderEmbeddings m) : HasLiftingProperty e m := by
  constructor
  intro f g sq
  obtain ⟨d, ⟨h1, h2⟩, _⟩ := lift_unique he hm sq
  exact ⟨⟨⟨d, h1, h2⟩⟩⟩

/-- The image factorization: corestriction to the range. -/
def toRange {A B : PartOrd.{u}} (f : A ⟶ B) : A ⟶ PartOrd.of (Set.range f) :=
  mk (X := A) (Y := PartOrd.of (Set.range f)) (fun a => ⟨f a, a, rfl⟩)
    (fun _ _ h => hom_mono f h)

/-- The image factorization: inclusion of the range. -/
def rangeIncl {A B : PartOrd.{u}} (f : A ⟶ B) : PartOrd.of (Set.range f) ⟶ B :=
  mk (X := PartOrd.of (Set.range f)) (Y := B) (fun z => z.1) (fun _ _ h => h)

theorem toRange_surj {A B : PartOrd.{u}} (f : A ⟶ B) : surjections (toRange f) := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩

theorem rangeIncl_emb {A B : PartOrd.{u}} (f : A ⟶ B) : orderEmbeddings (rangeIncl f) :=
  fun _ _ h => h

theorem toRange_fac {A B : PartOrd.{u}} (f : A ⟶ B) : toRange f ≫ rangeIncl f = f := by
  apply PartOrd.ext
  intro a
  rfl

theorem surj_of_llp {A B : PartOrd.{u}} (e : A ⟶ B) (he : orderEmbeddings.{u}.llp e) :
    surjections e := by
  have sq : CommSq (toRange e) e (rangeIncl e) (𝟙 B) := ⟨by
    apply PartOrd.ext
    intro a
    rfl⟩
  obtain ⟨⟨l, _, h2⟩⟩ := ((he (rangeIncl e) (rangeIncl_emb e)).sq_hasLift sq).exists_lift
  intro b
  obtain ⟨a, ha⟩ := (l b).2
  refine ⟨a, ha.trans ?_⟩
  exact comp_eq_apply h2 b

theorem emb_of_rlp {X Y : PartOrd.{u}} (m : X ⟶ Y) (hm : surjections.{u}.rlp m) :
    orderEmbeddings m := by
  intro x y h
  let D : PartOrd.{u} := PartOrd.of (Disc {z : X // z = x ∨ z = y})
  let C : PartOrd.{u} := PartOrd.of {w : Y // w = m x ∨ w = m y}
  let e : D ⟶ C := mk (X := D) (Y := C)
    (fun z => ⟨m z.val.1, z.val.2.imp (fun h => by rw [h]) (fun h => by rw [h])⟩)
    (fun z w hz => by
      have hz2 : z = w := hz
      rw [hz2])
  let t : D ⟶ X := mk (X := D) (Y := X) (fun z => z.val.1)
    (fun z w hz => by
      have hz2 : z = w := hz
      rw [hz2])
  let g : C ⟶ Y := mk (X := C) (Y := Y) (fun w => w.1) (fun _ _ h => h)
  have he : surjections e := by
    rintro ⟨w, hw | hw⟩
    · exact ⟨⟨⟨x, Or.inl rfl⟩⟩, Subtype.ext hw.symm⟩
    · exact ⟨⟨⟨y, Or.inr rfl⟩⟩, Subtype.ext hw.symm⟩
  have sq : CommSq t e m g := ⟨by
    apply PartOrd.ext
    intro a
    rfl⟩
  obtain ⟨⟨l, h1, _⟩⟩ := ((hm e he).sq_hasLift sq).exists_lift
  have hx : l (⟨m x, Or.inl rfl⟩ : {w : Y // w = m x ∨ w = m y}) = x :=
    comp_eq_apply h1 (⟨⟨x, Or.inl rfl⟩⟩ : Disc {z : X // z = x ∨ z = y})
  have hy : l (⟨m y, Or.inr rfl⟩ : {w : Y // w = m x ∨ w = m y}) = y :=
    comp_eq_apply h1 (⟨⟨y, Or.inr rfl⟩⟩ : Disc {z : X // z = x ∨ z = y})
  have hle : (⟨m x, Or.inl rfl⟩ : {w : Y // w = m x ∨ w = m y}) ≤ ⟨m y, Or.inr rfl⟩ := h
  have hfin := hom_mono l hle
  rw [hx, hy] at hfin
  exact hfin

theorem wfs2 :
    MorphismProperty.IsWeakFactorizationSystem surjections.{u} orderEmbeddings.{u} where
  rlp := by
    funext X Y m
    exact propext ⟨emb_of_rlp m, fun hm _ _ _ he => lifting_of he hm⟩
  llp := by
    funext A B e
    exact propext ⟨surj_of_llp e, fun he _ _ _ hm => lifting_of he hm⟩
  hasFactorization := ⟨fun f => ⟨{
    Z := _
    i := toRange f
    p := rangeIncl f
    fac := toRange_fac f
    hi := toRange_surj f
    hp := rangeIncl_emb f }⟩⟩

/-- The inclusion of `A` into the disjoint sum of `A` and a discrete order. -/
def inlHom (A : PartOrd.{u}) (D : Type u) : A ⟶ PartOrd.of (A ⊕ Disc D) :=
  mk (X := A) (Y := PartOrd.of (A ⊕ Disc D)) Sum.inl (fun _ _ h => Sum.inl_le_inl_iff.2 h)

theorem inlHom_llp (A : PartOrd.{u}) (D : Type u) : surjections.{u}.llp (inlHom A D) := by
  intro X Y q hq
  constructor
  intro f g sq
  choose s hs using hq
  let l : PartOrd.of (A ⊕ Disc D) ⟶ X := mk (X := PartOrd.of (A ⊕ Disc D)) (Y := X)
    (fun z => Sum.elim (fun a => f a) (fun d => s (g (Sum.inr d))) z) (by
      rintro (a | a) (b | b) h
      · exact hom_mono f (Sum.inl_le_inl_iff.1 h)
      · exact absurd h Sum.not_inl_le_inr
      · exact absurd h Sum.not_inr_le_inl
      · have h2 : a = b := Sum.inr_le_inr_iff.1 h
        rw [h2])
  refine ⟨⟨⟨l, ?_, ?_⟩⟩⟩
  · apply PartOrd.ext
    intro a
    rfl
  · apply PartOrd.ext
    rintro (a | d)
    · exact sq_apply sq a
    · exact hs _

theorem surj_of_rlp_llp {X Y : PartOrd.{u}} (p : X ⟶ Y) (hp : surjections.{u}.llp.rlp p) :
    surjections p := by
  intro y
  let E : PartOrd.{u} := PartOrd.of (Disc PEmpty.{u + 1})
  let t : E ⟶ X := mk (X := E) (Y := X) (fun z => z.val.elim) (fun z => z.val.elim)
  let g : PartOrd.of (E ⊕ Disc PUnit.{u + 1}) ⟶ Y :=
    mk (X := PartOrd.of (E ⊕ Disc PUnit.{u + 1})) (Y := Y) (fun _ => y) (fun _ _ _ => le_rfl)
  have sq : CommSq t (inlHom E PUnit.{u + 1}) p g := ⟨by
    apply PartOrd.ext
    intro z
    exact z.val.elim⟩
  obtain ⟨⟨l, _, h2⟩⟩ := ((hp _ (inlHom_llp E PUnit.{u + 1})).sq_hasLift sq).exists_lift
  exact ⟨l (Sum.inr ⟨PUnit.unit⟩ : E ⊕ Disc PUnit.{u + 1}), comp_eq_apply h2 _⟩

/-- The projection of the first factorization. -/
def sumProj {A B : PartOrd.{u}} (f : A ⟶ B) : PartOrd.of (A ⊕ Disc B) ⟶ B :=
  mk (X := PartOrd.of (A ⊕ Disc B)) (Y := B)
    (fun z => Sum.elim (fun a => f a) (fun d => d.val) z) (by
      rintro (a | a) (b | b) h
      · exact hom_mono f (Sum.inl_le_inl_iff.1 h)
      · exact absurd h Sum.not_inl_le_inr
      · exact absurd h Sum.not_inr_le_inl
      · have h2 : a = b := Sum.inr_le_inr_iff.1 h
        rw [h2])

theorem wfs1 :
    MorphismProperty.IsWeakFactorizationSystem surjections.{u}.llp surjections.{u} where
  rlp := by
    funext X Y p
    exact propext ⟨surj_of_rlp_llp p, fun hp _ _ _ hi => hi p hp⟩
  llp := rfl
  hasFactorization := ⟨fun {A B} f => ⟨{
    Z := _
    i := inlHom A B
    p := sumProj f
    fac := by
      apply PartOrd.ext
      intro a
      rfl
    hi := inlHom_llp A B
    hp := fun b => ⟨Sum.inr ⟨b⟩, rfl⟩ }⟩⟩

end Mo369270

theorem OMA.solution : type_of% @OMA.S_mo_369270.main :=
  ⟨Mo369270.wfs1, Mo369270.wfs2, fun he hm _ _ sq => Mo369270.lift_unique he hm sq⟩
