import OMAStatements.S_mo_76481

-- Problem: mo-76481
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_76481.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO76481

open OMA.S_mo_76481 (dS Compatible)

abbrev K := ZMod 2
abbrev U := Fin 2 → K
abbrev V := Fin 3 → K
abbrev Maps := U →ₗ[K] V

noncomputable def coordinates : (U × V) ≃ₗ[K] (Fin 5 → K) :=
  LinearEquiv.ofFinrankEq _ _ (by
    norm_num [U, V, Module.finrank_prod, Module.finrank_pi])

noncomputable def plane (f : Maps) : OMA.S_mo_76481.Sub 5 :=
  f.graph.map coordinates.toLinearMap

theorem plane_injective : Function.Injective plane := by
  intro f g h
  have hg : f.graph = g.graph :=
    Submodule.map_injective_of_injective coordinates.injective h
  apply LinearMap.ext
  intro x
  have hx : (x, f x) ∈ f.graph := rfl
  rw [hg] at hx
  exact hx

noncomputable def gap {W : Type*} [AddCommGroup W] [Module K W]
    (A B : Submodule K W) : ℕ :=
  Module.finrank K ↥(A ⊔ B) - Module.finrank K ↥(A ⊓ B)

theorem gap_map {W W' : Type*} [AddCommGroup W] [AddCommGroup W']
    [Module K W] [Module K W'] (e : W ≃ₗ[K] W') (A B : Submodule K W) :
    gap (A.map e.toLinearMap) (B.map e.toLinearMap) = gap A B := by
  unfold gap
  rw [← Submodule.map_sup, ← Submodule.map_inf _ e.injective,
    e.finrank_map_eq, e.finrank_map_eq]

theorem distance_plane (f g : Maps) : dS (plane f) (plane g) = gap f.graph g.graph :=
  gap_map coordinates f.graph g.graph

def shear (g : Maps) : (U × V) ≃ₗ[K] (U × V) :=
  (LinearEquiv.refl K U).skewProd (LinearEquiv.refl K V) g

theorem shear_graph (f g : Maps) :
    f.graph.map (shear g).toLinearMap = (f + g).graph := by
  apply Submodule.ext
  intro z
  rw [Submodule.mem_map_equiv]
  change z.2 - g z.1 = f z.1 ↔ z.2 = f z.1 + g z.1
  exact sub_eq_iff_eq_add

theorem twice_zero (g : Maps) : g + g = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  change g x i + g x i = 0
  have h : (2 : K) = 0 := by decide
  rw [← two_mul, h, zero_mul]

theorem distance_add (f g : Maps) :
    dS (plane (f + g)) (plane 0) = dS (plane f) (plane g) := by
  have h := gap_map (shear g) f.graph g.graph
  rw [shear_graph, shear_graph, twice_zero] at h
  simpa only [distance_plane] using h

def family : Set (OMA.S_mo_76481.Sub 5) := Set.range plane

noncomputable def labels : Multiplicative Maps ≃ family :=
  Equiv.ofInjective plane plane_injective

noncomputable abbrev familyGroup : CommGroup family := labels.symm.commGroup

theorem family_compatible : Compatible family familyGroup := by
  intro a b
  obtain ⟨f, rfl⟩ := labels.surjective a
  obtain ⟨g, rfl⟩ := labels.surjective b
  change dS (plane ((labels.symm (labels f)).toAdd + (labels.symm (labels g)).toAdd))
    (plane 0) = dS (plane f.toAdd) (plane g.toAdd)
  rw [labels.symm_apply_apply, labels.symm_apply_apply]
  exact distance_add _ _

theorem family_card : Nat.card family = 64 := by
  rw [← Nat.card_congr labels]
  change Nat.card Maps = 64
  rw [Module.natCard_eq_pow_finrank (K := K)]
  norm_num [Maps, U, V, Module.finrank_linearMap, Module.finrank_pi, Nat.card_zmod]

end MO76481

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76481.main) := by
  intro h
  have bound := (h 5).1 MO76481.family MO76481.familyGroup MO76481.family_compatible
  rw [MO76481.family_card] at bound
  norm_num at bound
