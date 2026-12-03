import OMAStatements.S_mo_186126

-- Problem: On some special spanning trees of grid graphs
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_186126.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Classical

open OMA.S_mo_186126 OMA.S_mo_186126.CorridorCount OMA.S_mo_186126.CorridorGrid
  OMA.S_mo_186126.CorridorSampling

namespace Mo186126

section generic

variable {E : Type*}

theorem fits_cons_req (T : Finset E) (e : E) (R D : List E) :
    fits T (e :: R) D ↔ fits T R D ∧ e ∈ T := by
  simp only [fits, List.mem_cons, forall_eq_or_imp]
  tauto

theorem fits_cons_del (T : Finset E) (e : E) (R D : List E) :
    fits T R (e :: D) ↔ fits T R D ∧ e ∉ T := by
  simp only [fits, List.mem_cons, forall_eq_or_imp]
  tauto

theorem fits_append (T : Finset E) (R R' D D' : List E) :
    fits T (R' ++ R) (D' ++ D) ↔ fits T R D ∧ fits T R' D' := by
  simp only [fits, List.mem_append, or_imp, forall_and]
  tauto

theorem card_split (S : Finset (Finset E)) (P Q : Finset E → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (S.filter fun T => P T).card =
      (S.filter fun T => P T ∧ Q T).card + (S.filter fun T => P T ∧ ¬ Q T).card := by
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  exact (Finset.card_filter_add_card_filter_not (s := S.filter fun T => P T) Q).symm

theorem force_eq (S : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ D, oracle D = ((S.filter fun T => fits T [] D).card : ℤ)) :
    ∀ R D, force oracle R D = ((S.filter fun T => fits T R D).card : ℤ) := by
  intro R
  induction R with
  | nil =>
    intro D
    rw [force, h]
  | cons e R ih =>
    intro D
    have h1 : S.filter (fun T => fits T (e :: R) D) = S.filter (fun T => fits T R D ∧ e ∈ T) :=
      Finset.filter_congr (fun T _ => fits_cons_req T e R D)
    have h2 : S.filter (fun T => fits T R (e :: D)) = S.filter (fun T => fits T R D ∧ e ∉ T) :=
      Finset.filter_congr (fun T _ => fits_cons_del T e R D)
    rw [force, ih, ih, h1, h2, card_split S (fun T => fits T R D) (fun T => e ∈ T),
      Nat.cast_add]
    exact add_sub_cancel_right _ _

theorem avoid_eq (S : Finset (Finset E)) (oracle : List E → ℤ)
    (h : ∀ D, oracle D = ((S.filter fun T => fits T [] D).card : ℤ)) :
    ∀ (pats : List (List E × List E)) (R D : List E), avoid oracle pats R D =
      ((S.filter fun T => fits T R D ∧ ∀ p ∈ pats, ¬ fits T p.1 p.2).card : ℤ) := by
  intro pats
  induction pats with
  | nil =>
    intro R D
    have h0 : S.filter (fun T => fits T R D ∧
        ∀ p ∈ ([] : List (List E × List E)), ¬ fits T p.1 p.2) =
        S.filter (fun T => fits T R D) :=
      Finset.filter_congr (fun T _ => by simp)
    rw [avoid, force_eq S oracle h, h0]
  | cons b rest ih =>
    intro R D
    have h1 : S.filter (fun T => fits T (b.1 ++ R) (b.2 ++ D) ∧
        ∀ p ∈ rest, ¬ fits T p.1 p.2) =
        S.filter (fun T => (fits T R D ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2) ∧
          ¬ ¬ fits T b.1 b.2) :=
      Finset.filter_congr (fun T _ => by rw [fits_append]; tauto)
    have h2 : S.filter (fun T => fits T R D ∧ ∀ p ∈ b :: rest, ¬ fits T p.1 p.2) =
        S.filter (fun T => (fits T R D ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2) ∧
          ¬ fits T b.1 b.2) :=
      Finset.filter_congr (fun T _ => by
        simp only [List.mem_cons, forall_eq_or_imp]; tauto)
    rw [avoid, ih, ih, h1, h2,
      card_split S (fun T => fits T R D ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)
        (fun T => ¬ fits T b.1 b.2), Nat.cast_add]
    exact add_sub_cancel_right _ _

theorem decode_spec [DecidableEq E] (S : Finset (Finset E)) (ways : List E → List E → ℕ)
    (hw : ∀ R D, ways R D = (S.filter fun T => fits T R D).card) :
    ∀ (es R D : List E), (∀ T ∈ S, ∀ e ∈ T, e ∈ es ∨ e ∈ R ∨ e ∈ D) →
      (∀ i, i < ways R D → decode ways es R D i ∈ S ∧ fits (decode ways es R D i) R D) ∧
      (∀ i j, i < ways R D → j < ways R D →
        decode ways es R D i = decode ways es R D j → i = j) := by
  intro es
  induction es with
  | nil =>
    intro R D hcov
    have huniq : ∀ T ∈ S, fits T R D → T = R.toFinset := by
      intro T hT hf
      obtain ⟨hf1, hf2⟩ := hf
      ext e
      rw [List.mem_toFinset]
      constructor
      · intro he
        rcases hcov T hT e he with h | h | h
        · simp at h
        · exact h
        · exact absurd he (hf2 e h)
      · exact hf1 e
    have hle : ways R D ≤ 1 := by
      rw [hw, Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter] at ha hb
      rw [huniq a ha.1 ha.2, huniq b hb.1 hb.2]
    refine ⟨?_, ?_⟩
    · intro i hi
      have hpos : 0 < (S.filter fun T => fits T R D).card := by
        rw [← hw]; omega
      obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hT
      have hTR := huniq T hT.1 hT.2
      simp only [decode]
      rw [← hTR]
      exact hT
    · intro i j hi hj _
      omega
  | cons e es ih =>
    intro R D hcov
    have hsum : ways R D = ways R (e :: D) + ways (e :: R) D := by
      have h1 : S.filter (fun T => fits T (e :: R) D) =
          S.filter (fun T => fits T R D ∧ e ∈ T) :=
        Finset.filter_congr (fun T _ => fits_cons_req T e R D)
      have h2 : S.filter (fun T => fits T R (e :: D)) =
          S.filter (fun T => fits T R D ∧ e ∉ T) :=
        Finset.filter_congr (fun T _ => fits_cons_del T e R D)
      rw [hw, hw, hw, h1, h2, card_split S (fun T => fits T R D) (fun T => e ∈ T)]
      exact add_comm _ _
    have ih1 := ih R (e :: D) (by
      intro T hT x hx
      have := hcov T hT x hx
      simp only [List.mem_cons] at this ⊢
      tauto)
    have ih2 := ih (e :: R) D (by
      intro T hT x hx
      have := hcov T hT x hx
      simp only [List.mem_cons] at this ⊢
      tauto)
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [decode]
      split_ifs with hlt
      · obtain ⟨hS, hf⟩ := ih1.1 i hlt
        exact ⟨hS, ((fits_cons_del _ e R D).mp hf).1⟩
      · obtain ⟨hS, hf⟩ := ih2.1 (i - ways R (e :: D)) (by omega)
        exact ⟨hS, ((fits_cons_req _ e R D).mp hf).1⟩
    · intro i j hi hj
      simp only [decode]
      split_ifs with hi' hj' hj'
      · exact ih1.2 i j hi' hj'
      · intro heq
        have a := ((fits_cons_del _ e R D).mp (ih1.1 i hi').2).2
        have b := ((fits_cons_req _ e R D).mp
          (ih2.1 (j - ways R (e :: D)) (by omega)).2).2
        rw [heq] at a
        exact absurd b a
      · intro heq
        have a := ((fits_cons_del _ e R D).mp (ih1.1 j hj').2).2
        have b := ((fits_cons_req _ e R D).mp
          (ih2.1 (i - ways R (e :: D)) (by omega)).2).2
        rw [← heq] at a
        exact absurd b a
      · intro heq
        have := ih2.2 _ _ (by omega) (by omega) heq
        omega

end generic

section gridpart

variable {r c : ℕ}

theorem trees_sub {T : Finset (Edge r c)} (hT : T ∈ trees r c) : T ⊆ gridEdges r c :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1

theorem tree_count (r c : ℕ) (D : List (Edge r c)) :
    ordinaryTreeCount r c D = (((trees r c).filter fun T => fits T [] D).card : ℤ) := by
  unfold ordinaryTreeCount trees
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext T
  constructor
  · intro h
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff] at h
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨⟨h.1.1, h.2⟩, ?_⟩
    unfold fits
    exact ⟨by simp, fun e he hT =>
      Finset.disjoint_left.mp h.1.2 hT (List.mem_toFinset.mpr he)⟩
  · intro h
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at h
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff]
    obtain ⟨⟨h1, h3⟩, h4⟩ := h
    obtain ⟨_, h2⟩ := h4
    exact ⟨⟨h1, Finset.disjoint_left.mpr
      (fun e hT he => h2 e (List.mem_toFinset.mp he) hT)⟩, h3⟩

theorem mem_patterns (p : List (Edge r c) × List (Edge r c)) :
    p ∈ patterns r c ↔ ∃ v a b, opposite v a b ∧ p = pattern v a b := by
  unfold patterns
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨v, a, b⟩, h, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter] at h
    exact ⟨v, a, b, h.2, rfl⟩
  · rintro ⟨v, a, b, h, rfl⟩
    refine ⟨(v, a, b), ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h⟩

theorem fits_pattern (T : Finset (Edge r c)) (v a b : Cell r c) :
    fits T (pattern v a b).1 (pattern v a b).2 ↔
      s(v, a) ∈ T ∧ s(v, b) ∈ T ∧
        ∀ w, (grid r c).Adj v w → w ≠ a → w ≠ b → s(v, w) ∉ T := by
  unfold fits pattern
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1 _ (by simp), h1 _ (by simp), fun w hw ha hb => h2 _ ?_⟩
    refine List.mem_map.mpr ⟨w, ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hw, ha, hb⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact h1
      · exact h2
    · intro e he
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
      rw [Finset.mem_toList, Finset.mem_filter] at hw
      exact h3 w hw.2.1 hw.2.2.1 hw.2.2.2

theorem corridor_iff (T : Finset (Edge r c)) (hT : T ⊆ gridEdges r c) :
    hasCorridor T ↔ ∃ p ∈ patterns r c, fits T p.1 p.2 := by
  have key : ∀ v a b : Cell r c, opposite v a b →
      ((∀ w, (edgeGraph T).Adj v w ↔ w = a ∨ w = b) ↔
        fits T (pattern v a b).1 (pattern v a b).2) := by
    intro v a b hop
    have hva : v ≠ a := hop.1.ne
    have hvb : v ≠ b := hop.2.1.ne
    rw [fits_pattern]
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    constructor
    · intro h
      refine ⟨((h a).mpr (Or.inl rfl)).1, ((h b).mpr (Or.inr rfl)).1, ?_⟩
      intro w hw ha hb hmem
      rcases (h w).mp ⟨hmem, hw.ne⟩ with h' | h'
      · exact ha h'
      · exact hb h'
    · rintro ⟨h1, h2, h3⟩ w
      constructor
      · rintro ⟨hmem, hne⟩
        by_contra hcon
        rw [not_or] at hcon
        have hadj : (grid r c).Adj v w := by
          have hg := hT hmem
          unfold gridEdges at hg
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hg
          exact hg
        exact h3 w hadj hcon.1 hcon.2 hmem
      · intro hw
        rcases hw with hw | hw
        · rw [hw]; exact ⟨h1, hva⟩
        · rw [hw]; exact ⟨h2, hvb⟩
  constructor
  · rintro ⟨v, a, b, hop, h⟩
    exact ⟨pattern v a b, (mem_patterns _).mpr ⟨v, a, b, hop, rfl⟩, (key v a b hop).mp h⟩
  · rintro ⟨p, hp, hf⟩
    obtain ⟨v, a, b, hop, rfl⟩ := (mem_patterns _).mp hp
    exact ⟨v, a, b, hop, (key v a b hop).mpr hf⟩

theorem count_eq (r c : ℕ) (R D : List (Edge r c)) :
    corridorCount r c R D =
      (((corridorFreeTrees r c).filter fun T => fits T R D).card : ℤ) := by
  unfold corridorCount
  rw [avoid_eq (trees r c) _ (tree_count r c)]
  congr 2
  ext T
  simp only [corridorFreeTrees, Finset.mem_filter]
  constructor
  · rintro ⟨hT, hf, hp⟩
    refine ⟨⟨hT, ?_⟩, hf⟩
    rw [corridor_iff T (trees_sub hT)]
    rintro ⟨p, hp', hfp⟩
    exact hp p hp' hfp
  · rintro ⟨⟨hT, hc⟩, hf⟩
    refine ⟨hT, hf, fun p hp' hfp => hc ?_⟩
    rw [corridor_iff T (trees_sub hT)]
    exact ⟨p, hp', hfp⟩

end gridpart

end Mo186126

open Mo186126 in
theorem OMA.solution : type_of% @OMA.S_mo_186126.main := by
  intro r c
  refine ⟨count_eq r c, ?_⟩
  have hways : (fun required deleted : List (Edge r c) =>
      (corridorCount r c required deleted).toNat) =
      fun R D => ((corridorFreeTrees r c).filter fun T => fits T R D).card := by
    funext R D
    rw [count_eq]
    exact Int.toNat_natCast _
  rw [hways]
  have hcov : ∀ T ∈ corridorFreeTrees r c, ∀ e ∈ T,
      e ∈ (gridEdges r c).toList ∨ e ∈ ([] : List (Edge r c)) ∨
        e ∈ ([] : List (Edge r c)) := by
    intro T hT e he
    left
    rw [Finset.mem_toList]
    exact trees_sub (Finset.mem_filter.mp hT).1 he
  obtain ⟨hmem, hinj⟩ := decode_spec (corridorFreeTrees r c)
    (fun R D => ((corridorFreeTrees r c).filter fun T => fits T R D).card)
    (fun R D => rfl) (gridEdges r c).toList [] [] hcov
  have hcard : ((corridorFreeTrees r c).filter fun T => fits T [] []).card =
      (corridorFreeTrees r c).card := by
    rw [Finset.filter_true_of_mem]
    intro T _
    unfold fits
    simp
  have hlt : ∀ i : Fin (corridorFreeTrees r c).card,
      i.val < ((corridorFreeTrees r c).filter fun T => fits T [] []).card := by
    intro i
    rw [hcard]
    exact i.isLt
  have hf : Function.Bijective
      (fun i : Fin (corridorFreeTrees r c).card =>
        (⟨_, (hmem i.val (hlt i)).1⟩ : ↥(corridorFreeTrees r c))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro i j hij
    have hv := congrArg Subtype.val hij
    exact Fin.ext (hinj i.val j.val (hlt i) (hlt j) hv)
  exact ⟨Equiv.ofBijective _ hf, fun i => rfl⟩
