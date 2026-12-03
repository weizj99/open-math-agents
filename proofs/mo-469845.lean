import OMAStatements.S_mo_469845

-- Problem: graphs which have polynomial bounded number of cycles
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_469845.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS469845

open SimpleGraph

/-- The canonical homomorphism from `G` onto its image under an injection. -/
def F {V W : Type} (G : SimpleGraph V) (f : V ↪ W) : G →g G.map f :=
  ⟨f, fun h => (SimpleGraph.map_adj_apply).2 h⟩

theorem F_inj {V W : Type} (G : SimpleGraph V) (f : V ↪ W) :
    Function.Injective (F G f) := f.injective

/-- Every walk of the image graph between image vertices is the image of a walk. -/
theorem pull {V W : Type} (G : SimpleGraph V) (f : V ↪ W) :
    ∀ (x y : W) (p : (G.map f).Walk x y) (a b : V) (hx : x = F G f a) (hy : y = F G f b),
      ∃ q : G.Walk a b, q.map (F G f) = p.copy hx hy := by
  intro x y p
  induction p with
  | nil =>
    intro a b hx hy
    obtain rfl := F_inj G f (hx.symm.trans hy)
    subst hx
    exact ⟨Walk.nil, rfl⟩
  | @cons u v w h p ih =>
    intro a b hx hy
    subst hx
    subst hy
    obtain ⟨a', c, hac, ha', hc⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    obtain rfl := f.injective ha'
    subst hc
    obtain ⟨q, hq⟩ := ih c b rfl rfl
    refine ⟨Walk.cons hac q, ?_⟩
    rw [Walk.map_cons, hq]
    rfl

/-- Rooted cycles of `G` to rooted cycles of the image graph. -/
def Phi {V W : Type} (G : SimpleGraph V) (f : V ↪ W) :
    OMA.S_mo_469845.RootedCycles G → OMA.S_mo_469845.RootedCycles (G.map f) :=
  fun c => ⟨F G f c.1, c.2.1.map (F G f),
    (Walk.isCycle_map_iff_of_injective (F_inj G f)).2 c.2.2⟩

theorem Phi_bij {V W : Type} (G : SimpleGraph V) (f : V ↪ W) :
    Function.Bijective (Phi G f) := by
  constructor
  · rintro ⟨v, w, hw⟩ ⟨v', w', hw'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.ext_iff.1 h
    obtain rfl := F_inj G f h1
    have h3 : w.map (F G f) = w'.map (F G f) := congrArg Subtype.val (eq_of_heq h2)
    obtain rfl := Walk.map_injective_of_injective (F_inj G f) _ _ h3
    rfl
  · rintro ⟨x, p, hp⟩
    have hx : ∃ a, x = F G f a := by
      cases p with
      | nil => exact absurd hp Walk.not_isCycle_nil
      | cons h p' =>
        obtain ⟨a', c, hac, ha', hc⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
        exact ⟨a', ha'.symm⟩
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨q, hq⟩ := pull G f _ _ p a a rfl rfl
    simp only [Walk.copy_rfl_rfl] at hq
    subst hq
    exact ⟨⟨a, q, (Walk.isCycle_map_iff_of_injective (F_inj G f)).1 hp⟩, rfl⟩

end LTS469845

theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  let f : V ↪ V ⊕ Fin (Nat.card (OMA.S_mo_469845.RootedCycles G)) :=
    ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨Nat.card (OMA.S_mo_469845.RootedCycles G), G.map f,
    ⟨⟨f, SimpleGraph.map_adj_apply⟩⟩, ?_⟩
  rw [← Nat.card_eq_of_bijective _ (LTS469845.Phi_bij G f), Fintype.card_sum, Fintype.card_fin]
  exact Nat.le_add_left _ _
