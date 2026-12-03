import OMAStatements.S_mo_448115

-- Problem: Counting number of perfect matchings
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_448115.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Fab448115
open OMA.S_mo_448115

variable {V : Type} {G : SimpleGraph V}

def proj (x : V ⊕ G.Dart) : V :=
  match x with
  | Sum.inl v => v
  | Sum.inr d => d.snd

theorem dart_eq (d e : G.Dart) (h1 : d.fst = e.fst) (h2 : d.snd = e.snd) : d = e := by
  obtain ⟨⟨a, b⟩, hp⟩ := d
  obtain ⟨⟨a2, b2⟩, hp2⟩ := e
  change a = a2 at h1
  change b = b2 at h2
  subst h1
  subst h2
  rfl

theorem inl_case (M : V ⊕ G.Dart → V ⊕ G.Dart)
    (hM : ∀ w, (doubleSubdivision G).Adj w (M w) ∧ M (M w) = w) (u : V) :
    ∃ d : G.Dart, M (Sum.inl u) = Sum.inr d ∧ d.fst = u := by
  have h : SubAdj G (Sum.inl u) (M (Sum.inl u)) := (hM (Sum.inl u)).1
  obtain ⟨x, hx⟩ : ∃ x, M (Sum.inl u) = x := ⟨_, rfl⟩
  rw [hx] at h ⊢
  cases x with
  | inl v => exact False.elim h
  | inr d => exact ⟨d, rfl, h⟩

theorem inr_case (M : V ⊕ G.Dart → V ⊕ G.Dart)
    (hM : ∀ w, (doubleSubdivision G).Adj w (M w) ∧ M (M w) = w) (d : G.Dart) :
    M (Sum.inr d) = Sum.inl d.fst ∨ M (Sum.inr d) = Sum.inr d.symm := by
  have h : SubAdj G (Sum.inr d) (M (Sum.inr d)) := (hM (Sum.inr d)).1
  obtain ⟨x, hx⟩ : ∃ x, M (Sum.inr d) = x := ⟨_, rfl⟩
  rw [hx] at h ⊢
  cases x with
  | inl v => exact Or.inl (congrArg Sum.inl (show v = d.fst from (h : d.fst = v).symm))
  | inr e => exact Or.inr (congrArg Sum.inr (h : e = d.symm))

theorem fwd_ok (M : V ⊕ G.Dart → V ⊕ G.Dart)
    (hM : ∀ w, (doubleSubdivision G).Adj w (M w) ∧ M (M w) = w) (u : V) :
    G.Adj u (proj (M (Sum.inl u))) ∧ proj (M (Sum.inl (proj (M (Sum.inl u))))) = u := by
  obtain ⟨d, hd, hdu⟩ := inl_case M hM u
  have hMd : M (Sum.inr d) = Sum.inl u := by
    rw [← hd]
    exact (hM _).2
  have hp : proj (M (Sum.inl u)) = d.snd := congrArg proj hd
  rw [hp]
  constructor
  · rw [← hdu]
    exact d.adj
  · rcases inr_case M hM d.symm with h | h
    · have h2 := (hM (Sum.inr d.symm)).2
      rw [h] at h2
      have h3 : M (Sum.inl d.snd) = Sum.inr d.symm := h2
      rw [h3]
      exact hdu
    · exfalso
      have h2 := (hM (Sum.inr d.symm)).2
      rw [h, SimpleGraph.Dart.symm_symm, hMd] at h2
      exact Sum.inl_ne_inr h2

open Classical in
noncomputable def bwd (m : V → V) (hm : ∀ u, G.Adj u (m u) ∧ m (m u) = u) :
    V ⊕ G.Dart → V ⊕ G.Dart
  | Sum.inl u => Sum.inr ⟨(u, m u), (hm u).1⟩
  | Sum.inr d => if m d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm

open Classical in
theorem bwd_inr (m : V → V) (hm : ∀ u, G.Adj u (m u) ∧ m (m u) = u) (d : G.Dart) :
    bwd m hm (Sum.inr d) = if m d.fst = d.snd then Sum.inl d.fst else Sum.inr d.symm := rfl

theorem bwd_inl (m : V → V) (hm : ∀ u, G.Adj u (m u) ∧ m (m u) = u) (u : V) :
    bwd m hm (Sum.inl u) = Sum.inr ⟨(u, m u), (hm u).1⟩ := rfl

theorem bwd_ok (m : V → V) (hm : ∀ u, G.Adj u (m u) ∧ m (m u) = u) (w : V ⊕ G.Dart) :
    (doubleSubdivision G).Adj w (bwd m hm w) ∧ bwd m hm (bwd m hm w) = w := by
  rcases w with u | d
  · constructor
    · show SubAdj G (Sum.inl u) (Sum.inr ⟨(u, m u), (hm u).1⟩)
      exact (rfl : u = u)
    · show bwd m hm (Sum.inr ⟨(u, m u), (hm u).1⟩) = Sum.inl u
      exact (bwd_inr m hm _).trans (if_pos rfl)
  · by_cases h : m d.fst = d.snd
    · have e : bwd m hm (Sum.inr d) = Sum.inl d.fst := (bwd_inr m hm d).trans (if_pos h)
      rw [e]
      constructor
      · show SubAdj G (Sum.inr d) (Sum.inl d.fst)
        exact (rfl : d.fst = d.fst)
      · rw [bwd_inl]
        exact congrArg Sum.inr (dart_eq _ _ rfl h)
    · have e : bwd m hm (Sum.inr d) = Sum.inr d.symm := (bwd_inr m hm d).trans (if_neg h)
      rw [e]
      constructor
      · show SubAdj G (Sum.inr d) (Sum.inr d.symm)
        exact (rfl : d.symm = d.symm)
      · have hn : ¬ m d.symm.fst = d.symm.snd := by
          intro h2
          apply h
          have h3 := (hm d.snd).2
          have h4 : m d.snd = d.fst := h2
          rw [h4] at h3
          exact h3
        have e2 : bwd m hm (Sum.inr d.symm) = Sum.inr d.symm.symm :=
          (bwd_inr m hm d.symm).trans (if_neg hn)
        rw [e2, SimpleGraph.Dart.symm_symm]

theorem left_inv_aux (M : V ⊕ G.Dart → V ⊕ G.Dart)
    (hM : ∀ w, (doubleSubdivision G).Adj w (M w) ∧ M (M w) = w)
    (hf : ∀ u, G.Adj u (proj (M (Sum.inl u))) ∧ proj (M (Sum.inl (proj (M (Sum.inl u))))) = u)
    (w : V ⊕ G.Dart) :
    bwd (fun u => proj (M (Sum.inl u))) hf w = M w := by
  rcases w with u | d
  · obtain ⟨d, hd, hdu⟩ := inl_case M hM u
    exact ((bwd_inl _ hf u).trans
      (congrArg Sum.inr (dart_eq _ _ hdu.symm (congrArg proj hd)))).trans hd.symm
  · obtain ⟨e, he, hed⟩ := inl_case M hM d.fst
    rcases inr_case M hM d with h | h
    · have h2 := (hM (Sum.inr d)).2
      rw [h] at h2
      have h3 : proj (M (Sum.inl d.fst)) = d.snd := congrArg proj h2
      rw [h]
      exact (bwd_inr _ hf d).trans (if_pos h3)
    · have hne : ¬ proj (M (Sum.inl d.fst)) = d.snd := by
        intro hc
        have hed2 : e = d := dart_eq _ _ hed ((congrArg proj he).symm.trans hc)
        have h3 := (hM (Sum.inl d.fst)).2
        rw [he, hed2, h] at h3
        exact Sum.inr_ne_inl h3
      rw [h]
      exact (bwd_inr _ hf d).trans (if_neg hne)

noncomputable def equiv (G : SimpleGraph V) :
    {m : V ⊕ G.Dart → V ⊕ G.Dart //
        ∀ w, (doubleSubdivision G).Adj w (m w) ∧ m (m w) = w} ≃
      {m : V → V // ∀ w, G.Adj w (m w) ∧ m (m w) = w} where
  toFun M := ⟨fun u => proj (M.1 (Sum.inl u)), fun u => fwd_ok M.1 M.2 u⟩
  invFun m := ⟨bwd m.1 m.2, fun w => bwd_ok m.1 m.2 w⟩
  left_inv M := Subtype.ext (funext fun w => left_inv_aux M.1 M.2 (fun u => fwd_ok M.1 M.2 u) w)
  right_inv m := Subtype.ext (funext fun u => rfl)

end Fab448115

theorem OMA.solution : type_of% @OMA.S_mo_448115.main := by
  intro V _ G
  exact Nat.card_congr (Fab448115.equiv G)
