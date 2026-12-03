import OMAStatements.S_mo_470456

-- Problem: Weird graph product
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_470456.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo470456

open SimpleGraph OMA.S_mo_470456

theorem mono_of_hom {α β : Type} {A : SimpleGraph α} {B : SimpleGraph β} (f : A →g B) :
    A.chromaticNumber ≤ B.chromaticNumber :=
  chromaticNumber_le_of_forall_imp (fun n h => by
    obtain ⟨C⟩ := h
    exact ⟨C.comp f⟩)

/-- The colouring of pairs: the common label when the two labels agree, otherwise the
pair written with increasing labels. -/
noncomputable def col {V : Type} (k : ℕ) (c : V → Fin k) (x : V × V) :
    Fin k ⊕ {x : V × V // c x.1 < c x.2} :=
  open Classical in
  if h : c x.1 < c x.2 then Sum.inr ⟨x, h⟩
  else if h' : c x.2 < c x.1 then Sum.inr ⟨(x.2, x.1), h'⟩
  else Sum.inl (c x.1)

theorem col_lt {V : Type} (k : ℕ) (c : V → Fin k) (a b : V) (h : c a < c b) :
    col k c (a, b) = Sum.inr ⟨(a, b), h⟩ := by
  unfold col
  rw [dif_pos h]

theorem col_gt {V : Type} (k : ℕ) (c : V → Fin k) (a b : V) (h : c b < c a) :
    col k c (a, b) = Sum.inr ⟨(b, a), h⟩ := by
  unfold col
  have h0 : ¬ c (a, b).1 < c (a, b).2 := lt_asymm h
  rw [dif_neg h0, dif_pos h]

theorem col_eq {V : Type} (k : ℕ) (c : V → Fin k) (a b : V) (h : c a = c b) :
    col k c (a, b) = Sum.inl (c a) := by
  unfold col
  have h0 : ¬ c (a, b).1 < c (a, b).2 := by
    show ¬ c a < c b
    rw [h]; exact lt_irrefl _
  have h1 : ¬ c (a, b).2 < c (a, b).1 := by
    show ¬ c b < c a
    rw [h]; exact lt_irrefl _
  rw [dif_neg h0, dif_neg h1]

theorem col_valid {V : Type} (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    ∀ x y, (crossed G H).Adj x y → col k c x ≠ col k c y := by
  rintro ⟨a, b⟩ ⟨p, q⟩ ⟨hne, hadj⟩ heq
  have hadj' : (G ⊔ H).Adj a q ∨ (G ⊔ H).Adj b p := hadj
  have irr : ∀ v, ¬ (G ⊔ H).Adj v v := fun v h => hc v v h rfl
  rcases lt_trichotomy (c a) (c b) with A | A | A <;>
    rcases lt_trichotomy (c p) (c q) with P | P | P
  · rw [col_lt k c a b A, col_lt k c p q P] at heq
    simp only [Sum.inr.injEq, Subtype.mk.injEq] at heq
    exact hne heq
  · rw [col_lt k c a b A, col_eq k c p q P] at heq
    cases heq
  · rw [col_lt k c a b A, col_gt k c p q P] at heq
    simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rcases hadj' with h | h <;> exact irr _ h
  · rw [col_eq k c a b A, col_lt k c p q P] at heq
    cases heq
  · rw [col_eq k c a b A, col_eq k c p q P] at heq
    simp only [Sum.inl.injEq] at heq
    rcases hadj' with h | h
    · exact hc a q h (heq.trans P)
    · exact hc b p h (A.symm.trans heq)
  · rw [col_eq k c a b A, col_gt k c p q P] at heq
    cases heq
  · rw [col_gt k c a b A, col_lt k c p q P] at heq
    simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rcases hadj' with h | h <;> exact irr _ h
  · rw [col_gt k c a b A, col_eq k c p q P] at heq
    cases heq
  · rw [col_gt k c a b A, col_gt k c p q P] at heq
    simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hne rfl

theorem upper {V : Type} [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hc : ∀ x y, (G ⊔ H).Adj x y → c x ≠ c y) :
    (crossed G H).chromaticNumber ≤ colorBound k c := by
  classical
  have C : (crossed G H).Coloring (Fin k ⊕ {x : V × V // c x.1 < c x.2}) :=
    Coloring.mk (col k c) (fun {v w} h => col_valid G H k c hc v w h)
  have h := C.colorable.chromaticNumber_le
  simpa [colorBound, Nat.card_eq_fintype_card, Fintype.card_sum] using h

theorem lower {V : Type} [Fintype V] (G H : SimpleGraph V) (k : ℕ) (c : V → Fin k)
    (hs : Function.Surjective c) (hc : ∀ x y, (G ⊔ H).Adj x y ↔ c x ≠ c y) :
    (colorBound k c : ℕ∞) ≤ (crossed G H).chromaticNumber := by
  classical
  choose r hr using hs
  let φ : Fin k ⊕ {x : V × V // c x.1 < c x.2} → V × V :=
    Sum.elim (fun i => (r i, r i)) (fun s => s.1)
  have hφ : ∀ s t, s ≠ t → (crossed G H).Adj (φ s) (φ t) := by
    rintro (i | ⟨⟨u, v⟩, huv⟩) (j | ⟨⟨p, q⟩, hpq⟩) hne
    · have hij : i ≠ j := fun h => hne (by rw [h])
      refine ⟨?_, Or.inl ?_⟩
      · intro h
        have h1 : r i = r j := congrArg Prod.fst h
        have h2 := congrArg c h1
        rw [hr, hr] at h2
        exact hij h2
      · show (G ⊔ H).Adj (r i) (r j)
        rw [hc, hr, hr]
        exact hij
    · have hpq' : c p < c q := hpq
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : r i = p := congrArg Prod.fst h
        have h2 : r i = q := congrArg Prod.snd h
        rw [← h1, ← h2] at hpq'
        exact lt_irrefl _ hpq'
      · by_cases h : c (r i) = c q
        · right
          show (G ⊔ H).Adj (r i) p
          rw [hc]
          intro h'
          rw [← h, h'] at hpq'
          exact lt_irrefl _ hpq'
        · left
          show (G ⊔ H).Adj (r i) q
          rw [hc]
          exact h
    · have huv' : c u < c v := huv
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : u = r j := congrArg Prod.fst h
        have h2 : v = r j := congrArg Prod.snd h
        rw [h1, h2] at huv'
        exact lt_irrefl _ huv'
      · by_cases h : c u = c (r j)
        · right
          show (G ⊔ H).Adj v (r j)
          rw [hc]
          intro h'
          rw [h, h'] at huv'
          exact lt_irrefl _ huv'
        · left
          show (G ⊔ H).Adj u (r j)
          rw [hc]
          exact h
    · have huv' : c u < c v := huv
      have hpq' : c p < c q := hpq
      refine ⟨?_, ?_⟩
      · intro h
        apply hne
        have h' : (u, v) = (p, q) := h
        cases h'
        rfl
      · by_cases h : c u = c q
        · right
          show (G ⊔ H).Adj v p
          rw [hc]
          intro h'
          rw [h, h'] at huv'
          exact lt_asymm huv' hpq'
        · left
          show (G ⊔ H).Adj u q
          rw [hc]
          exact h
  let f : (⊤ : SimpleGraph (Fin k ⊕ {x : V × V // c x.1 < c x.2})) →g crossed G H :=
    ⟨φ, fun {a b} h => hφ a b ((top_adj a b).1 h)⟩
  have h := mono_of_hom f
  rw [chromaticNumber_top] at h
  simpa [colorBound, Nat.card_eq_fintype_card, Fintype.card_sum] using h

end Mo470456

theorem OMA.solution : type_of% @OMA.S_mo_470456.main := by
  intro V _ G H
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨⟨a, b⟩, h | h⟩
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  · rintro ⟨a, b, h⟩
    exact ⟨(a, b), Or.inl h⟩
  · rintro ⟨k, f, hf⟩ ⟨a, b, h⟩
    exact hf (a, b) (a, b) (Or.inl h) rfl
  · intro hno
    refine ⟨1, fun _ => 0, fun x y h => ?_⟩
    exact absurd (h.elim (fun h => ⟨x.1, y.2, h⟩) (fun h => ⟨x.2, y.1, h⟩)) hno
  · exact Mo470456.mono_of_hom
      ⟨fun v => (v, v), fun {a b} h =>
        ⟨fun e => (G ⊔ H).ne_of_adj h (congrArg Prod.fst e), Or.inl h⟩⟩
  · intro k c hc
    exact Mo470456.upper G H k c hc
  · intro k c hs hc
    exact le_antisymm (Mo470456.upper G H k c (fun x y h => (hc x y).1 h))
      (Mo470456.lower G H k c hs hc)
