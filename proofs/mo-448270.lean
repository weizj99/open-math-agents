import OMAStatements.S_mo_448270

-- Problem: Conditions for natural transformations of weights to induce adjunctions of weighted limits
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_448270.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

namespace Mo448270

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {M W : B}

/-- Triangle identity for `β ≫ g`: the right zigzag of `α ⊣ β` whiskered by `g`. -/
theorem tri_left {α : M ⟶ W} {β : W ⟶ M} (adj : Bicategory.Adjunction α β)
    {X : B} (g : M ⟶ X) :
    β ◁ ((λ_ g).inv ≫ adj.unit ▷ g ≫ (α_ α β g).hom) ≫
      (α_ β α (β ≫ g)).inv ≫ adj.counit ▷ (β ≫ g) ≫ (λ_ (β ≫ g)).hom = 𝟙 (β ≫ g) := by
  calc
    _ = 𝟙 _ ⊗≫ (rightZigzag adj.unit adj.counit) ▷ g ⊗≫ 𝟙 _ := by
      dsimp only [rightZigzag]
      bicategory
    _ = _ := by
      rw [adj.right_triangle]
      bicategory

/-- Triangle identity for `α ≫ h`: the left zigzag of `α ⊣ β` whiskered by `h`. -/
theorem tri_right {α : M ⟶ W} {β : W ⟶ M} (adj : Bicategory.Adjunction α β)
    {X : B} (h : W ⟶ X) :
    ((λ_ (α ≫ h)).inv ≫ adj.unit ▷ (α ≫ h) ≫ (α_ α β (α ≫ h)).hom) ≫
      α ◁ ((α_ β α h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom) = 𝟙 (α ≫ h) := by
  calc
    _ = 𝟙 _ ⊗≫ (leftZigzag adj.unit adj.counit) ▷ h ⊗≫ 𝟙 _ := by
      dsimp only [leftZigzag]
      bicategory
    _ = _ := by
      rw [adj.left_triangle]
      bicategory

/-- Precomposition with the right adjoint is left adjoint to precomposition with the left
adjoint. -/
def precompAdj {α : M ⟶ W} {β : W ⟶ M} (adj : Bicategory.Adjunction α β) (X : B) :
    CategoryTheory.Adjunction (precomp X β) (precomp X α) :=
  CategoryTheory.Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun g => (λ_ g).inv ≫ adj.unit ▷ g ≫ (α_ α β g).hom
          naturality := by
            intro g g' φ
            dsimp [precomp]
            rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
              associator_naturality_right]
            simp only [Category.assoc] }
      counit :=
        { app := fun h => (α_ β α h).inv ≫ adj.counit ▷ h ≫ (λ_ h).hom
          naturality := by
            intro h h' φ
            dsimp [precomp]
            rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
              leftUnitor_naturality]
            simp only [Category.assoc] }
      left_triangle := by
        ext g
        have key := tri_left adj g
        dsimp [precomp] at key ⊢
        first
          | exact key
          | (rw [Category.id_comp]; exact key)
      right_triangle := by
        ext h
        have key := tri_right adj h
        dsimp [precomp] at key ⊢
        first
          | exact key
          | (rw [Category.id_comp]; exact key) }

end Mo448270

theorem OMA.solution : type_of% @OMA.S_mo_448270.main := by
  intro B _ M W α β hadj X
  obtain ⟨adj⟩ := hadj
  exact ⟨Mo448270.precompAdj adj X⟩
