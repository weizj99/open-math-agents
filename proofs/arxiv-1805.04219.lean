import OMAStatements.S_arxiv_1805_04219

-- Problem: Infinite Limits of Finite-Dimensional Permutation Structures, and their Automorphism Groups: Between Model Theory and Combinatorics
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_1805_04219.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS1805

open OMA.S_arxiv_1805_04219

universe u v

variable {L : Type v} [Lattice L] [BoundedOrder L] {X : Type u}

theorem rel_mono (E : EqFamily L X) {a b : L} (h : a ≤ b) {x y : X}
    (hr : E.rel a x y) : E.rel b x y := by
  have h2 : (E.rel a ⊓ E.rel b) x y := by
    rw [← E.meet_rel, inf_eq_left.mpr h]
    exact hr
  exact h2.2

theorem rel_finset_inf (E : EqFamily L X) (x y : X) (s : Finset L)
    (h : ∀ a ∈ s, E.rel a x y) : E.rel (s.inf id) x y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, E.top_rel]
    exact trivial
  | insert a s ha ih =>
    rw [Finset.inf_insert, E.meet_rel]
    exact ⟨h a (Finset.mem_insert_self a s),
      ih (fun b hb => h b (Finset.mem_insert_of_mem hb))⟩

theorem exists_least [Finite L] (E : EqFamily L X) (x y : X) :
    ∃ m : L, ∀ a, E.rel a x y ↔ m ≤ a := by
  classical
  cases nonempty_fintype L
  refine ⟨(Finset.univ.filter (fun a => E.rel a x y)).inf id, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
  · exact rel_mono E h (rel_finset_inf E x y _ (fun b hb => (Finset.mem_filter.mp hb).2))

noncomputable def fdist [Finite L] (E : EqFamily L X) (x y : X) : L :=
  Classical.choose (exists_least E x y)

theorem fdist_spec [Finite L] (E : EqFamily L X) (a : L) (x y : X) :
    E.rel a x y ↔ fdist E x y ≤ a :=
  Classical.choose_spec (exists_least E x y) a

def toFam (d : Ultra L X) : EqFamily L X where
  rel a := ⟨fun x y => d.dist x y ≤ a,
    ⟨fun x => by rw [(d.zero_iff x x).mpr rfl]; exact bot_le,
     fun {x y} h => by rw [d.symm y x]; exact h,
     fun {x y z} h1 h2 => (d.triangle x y z).trans (sup_le h1 h2)⟩⟩
  meet_rel a b := Setoid.ext fun x y => le_inf_iff
  bot_rel := Setoid.ext fun x y => by
    show d.dist x y ≤ ⊥ ↔ (⊥ : Setoid X) x y
    rw [le_bot_iff, d.zero_iff, Setoid.bot_def]
  top_rel := Setoid.ext fun x y => by
    show d.dist x y ≤ ⊤ ↔ (⊤ : Setoid X) x y
    rw [Setoid.top_def]
    exact ⟨fun _ => trivial, fun _ => le_top⟩

noncomputable def ofFam [Finite L] (E : EqFamily L X) : Ultra L X where
  dist x y := fdist E x y
  zero_iff x y := by
    rw [← le_bot_iff, ← fdist_spec, E.bot_rel, Setoid.bot_def]
  symm x y := le_antisymm
    ((fdist_spec E _ x y).mp ((E.rel _).iseqv.symm ((fdist_spec E _ y x).mpr le_rfl)))
    ((fdist_spec E _ y x).mp ((E.rel _).iseqv.symm ((fdist_spec E _ x y).mpr le_rfl)))
  triangle x y z := (fdist_spec E _ x z).mp ((E.rel _).iseqv.trans
    (rel_mono E le_sup_left ((fdist_spec E _ x y).mpr le_rfl))
    (rel_mono E le_sup_right ((fdist_spec E _ y z).mpr le_rfl)))

theorem ultra_ext (d d' : Ultra L X) (h : ∀ x y, d.dist x y = d'.dist x y) : d = d' := by
  cases d
  cases d'
  simp only [Ultra.mk.injEq]
  funext x y
  exact h x y

theorem fam_ext (E E' : EqFamily L X) (h : ∀ a x y, E.rel a x y ↔ E'.rel a x y) : E = E' := by
  cases E
  cases E'
  simp only [EqFamily.mk.injEq]
  funext a
  exact Setoid.ext (h a)

noncomputable def equiv [Finite L] (X : Type u) : Ultra L X ≃ EqFamily L X where
  toFun := toFam
  invFun := ofFam
  left_inv d := ultra_ext _ _ fun x y => eq_of_forall_ge_iff fun a => by
    show fdist (toFam d) x y ≤ a ↔ d.dist x y ≤ a
    exact (fdist_spec (toFam d) a x y).symm
  right_inv E := fam_ext _ _ fun a x y => (fdist_spec E a x y).symm

end LTS1805

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  refine ⟨fun X => LTS1805.equiv X, fun X d a x y => Iff.rfl, ?_⟩
  intro X Y d d' S f
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun a x y => ?_⟩
    · apply Subtype.ext
      rw [← d.zero_iff, ← h, hxy]
      exact (d'.zero_iff _ _).mpr rfl
    · show d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
      rw [h]
  · rintro ⟨-, h⟩ x y
    exact eq_of_forall_ge_iff fun a => (h a x y).symm
