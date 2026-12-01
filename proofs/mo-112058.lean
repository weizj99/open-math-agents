import OMAStatements.S_mo_112058

-- Problem: mo-112058
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_112058.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO112058

open OMA.S_mo_112058 SimpleGraph

lemma odd_count_empty_graph (W : Type*) [Finite W] :
    (⊥ : SimpleGraph W).oddComponents.ncard = Nat.card W := by
  classical
  let G : SimpleGraph W := ⊥
  have hs (w : W) : (G.connectedComponentMk w).supp = {w} := by
    ext v
    simp [G, ConnectedComponent.mem_supp_iff, SimpleGraph.reachable_bot]
  have hall : G.oddComponents = Set.univ := by
    apply Set.eq_univ_of_forall
    intro c
    induction c using ConnectedComponent.ind with
    | h w =>
      change Odd (G.connectedComponentMk w).supp.ncard
      simp [hs]
  have bij : Function.Bijective G.connectedComponentMk := by
    refine ⟨?_, Quot.mk_surjective⟩
    intro x y he
    exact SimpleGraph.reachable_bot.mp (ConnectedComponent.exact he)
  change G.oddComponents.ncard = Nat.card W
  rw [hall, Set.ncard_univ]
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).symm

lemma deletion_witness {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hb : G.IsBipartiteWith A B) (hc : A ∪ B = Set.univ)
    {S : Set V} (hS : S ⊆ A) :
    (B.ncard : ℤ) - (A.ncard : ℤ) +
      2 * ((S.ncard : ℤ) - ((Gam G S).ncard : ℤ)) ∈ defVals' G := by
  classical
  let N := Gam G S
  let X := (A \ S) ∪ N
  have hN : N ⊆ B := by
    rintro y ⟨x, hx, hxy⟩
    exact hb.mem_of_mem_adj (hS hx) hxy
  have survive {x : V} (hx : x ∉ X) (ha : x ∈ A) : x ∈ S := by
    by_contra hn
    exact hx (Or.inl ⟨ha, hn⟩)
  have no_edges : G.induce Xᶜ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u v huv
    have huv' : G.Adj u.val v.val := huv
    rcases hb.mem_of_adj huv' with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact (v.property (Or.inr ⟨u.val, survive u.property hu, huv'⟩)).elim
    · exact (u.property (Or.inr ⟨v.val, survive v.property hv, huv'.symm⟩)).elim
  have hX : X.ncard = (A \ S).ncard + N.ncard :=
    Set.ncard_union_eq (hb.disjoint.mono Set.sdiff_subset hN)
  have hAS := Set.ncard_sdiff_add_ncard_of_subset hS
  have hAB := Set.ncard_union_eq hb.disjoint
  rw [hc, Set.ncard_univ] at hAB
  have hV := Set.ncard_add_ncard_compl X
  refine ⟨X, ?_⟩
  rw [no_edges, odd_count_empty_graph]
  change (B.ncard : ℤ) - (A.ncard : ℤ) + 2 * ((S.ncard : ℤ) - (N.ncard : ℤ)) =
    (Xᶜ.ncard : ℤ) - (X.ncard : ℤ)
  omega

end MO112058

namespace MO112058

open OMA.S_mo_112058
open scoped Classical

private theorem component_count {W : Type*} [Fintype W] (K : SimpleGraph W)
    (s t : Finset W) (ht : t = Finset.univ \ s) :
    ∃ L : Finset K.ConnectedComponent,
      K.oddComponents.ncard + s.card +
        2 * (t.filter (fun v => K.connectedComponentMk v ∈ L)).card ≤
      t.card + 2 * (s.filter (fun v => K.connectedComponentMk v ∈ L)).card := by
  classical
  let : Fintype K.ConnectedComponent := Fintype.ofFinite _
  let f := K.connectedComponentMk
  let a (c : K.ConnectedComponent) := (s.filter (fun v => f v = c)).card
  let b (c : K.ConnectedComponent) := (t.filter (fun v => f v = c)).card
  let L : Finset K.ConnectedComponent := Finset.univ.filter (fun c => b c < a c)
  have hcard (c : K.ConnectedComponent) : a c + b c = c.supp.ncard := by
    let F := c.supp.toFinset
    have h₁ : s.filter (fun v => f v = c) = F.filter (fun v => v ∈ s) := by
      ext v
      simp [F, f, and_comm]
    have h₂ : t.filter (fun v => f v = c) = F.filter (fun v => v ∉ s) := by
      ext v
      simp [F, f, ht, and_comm]
    unfold a b
    rw [h₁, h₂, Finset.card_filter_add_card_filter_not]
    exact (Set.ncard_eq_toFinset_card' _).symm
  have point (c : K.ConnectedComponent) :
      (if Odd c.supp.ncard then 1 else 0) + a c +
        2 * (if c ∈ L then b c else 0) ≤
      b c + 2 * (if c ∈ L then a c else 0) := by
    have hc := hcard c
    by_cases h : Odd c.supp.ncard
    · obtain ⟨k, hk⟩ := h
      rw [if_pos (show Odd c.supp.ncard from ⟨k, hk⟩)]
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    · rw [if_neg h]
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
  have ho : (Finset.univ.filter (fun c : K.ConnectedComponent => Odd c.supp.ncard)).card =
      K.oddComponents.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext c
    simp [SimpleGraph.oddComponents]
  have ha := Finset.sum_card_fiberwise_eq_card_filter s Finset.univ f
  have hb := Finset.sum_card_fiberwise_eq_card_filter t Finset.univ f
  have hal := Finset.sum_card_fiberwise_eq_card_filter s L f
  have hbl := Finset.sum_card_fiberwise_eq_card_filter t L f
  change (∑ c, a c) = _ at ha
  change (∑ c, b c) = _ at hb
  change (∑ c ∈ L, a c) = _ at hal
  change (∑ c ∈ L, b c) = _ at hbl
  simp only [Finset.mem_univ, Finset.filter_true] at ha hb
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun c _ => point c)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Nat.cast_id, Fintype.sum_ite_mem, ho, ha, hb, hal, hbl] at hsum
  exact ⟨L, hsum⟩

theorem upper_bound {V : Type*} [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hb : G.IsBipartiteWith A B) (hc : A ∪ B = Set.univ) {d : ℤ}
    (hd : IsGreatest (defVals G A) d) (X : Set V) :
    (((G.induce Xᶜ).oddComponents).ncard : ℤ) - (X.ncard : ℤ) ≤
      (B.ncard : ℤ) - (A.ncard : ℤ) + 2 * d := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let K := G.induce Xᶜ
  let s : Finset (↑Xᶜ : Type _) := Finset.univ.filter (fun v => v.val ∈ A)
  let t : Finset (↑Xᶜ : Type _) := Finset.univ.filter (fun v => v.val ∈ B)
  have hBA (v : V) : v ∈ B ↔ v ∉ A := by
    have hv : v ∈ A ∪ B := hc.symm ▸ Set.mem_univ v
    exact ⟨fun hB hA => Set.disjoint_left.mp hb.disjoint hA hB, fun hA => hv.resolve_left hA⟩
  obtain ⟨L, hL⟩ := component_count K s t (by
    ext v
    simp [t, s, hBA])
  let aL := s.filter (fun v => K.connectedComponentMk v ∈ L)
  let bL := t.filter (fun v => K.connectedComponentMk v ∈ L)
  let U : Set V := Subtype.val '' (aL : Set (↑Xᶜ : Type _))
  let T : Set V := Subtype.val '' (bL : Set (↑Xᶜ : Type _))
  have hu : U ⊆ A := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
  have hneigh : Gam G U ⊆ T ∪ (B ∩ X) := by
    rintro v ⟨_, ⟨u, hu, rfl⟩, huv⟩
    have hus : u ∈ s := (Finset.mem_filter.mp hu).1
    have hvB := hb.mem_of_mem_adj (Finset.mem_filter.mp hus).2 huv
    by_cases hx : v ∈ X
    · exact Or.inr ⟨hvB, hx⟩
    · let w : ↑Xᶜ := ⟨v, hx⟩
      have he : K.Adj u w := huv
      have hcomp := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj he
      refine Or.inl ⟨w, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvB⟩
      · exact hcomp ▸ (Finset.mem_filter.mp hu).2
  have hU : U.ncard = aL.card := by
    dsimp only [U]
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hT : T.ncard = bL.card := by
    dsimp only [T]
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  have hγ := (Set.ncard_le_ncard hneigh).trans (Set.ncard_union_le _ _)
  rw [hT] at hγ
  have hdef := hd.2 (show (U.ncard : ℤ) - (Gam G U).ncard ∈ defVals G A from ⟨U, hu, rfl⟩)
  rw [hU] at hdef
  have hsides (S : Set V) :
      (Finset.univ.filter (fun v : ↑Xᶜ => v.val ∈ S)).card = (S \ X).ncard := by
    rw [← Set.ncard_coe_finset]
    have e : (↑(Finset.univ.filter (fun v : ↑Xᶜ => v.val ∈ S)) : Set ↑Xᶜ) =
        {v : ↑Xᶜ | v.val ∈ S} := by ext v; simp
    rw [e, Set.ncard_subtype]
    rfl
  have hs := hsides A
  have ht' := hsides B
  change s.card = _ at hs
  change t.card = _ at ht'
  change K.oddComponents.ncard + s.card + 2 * bL.card ≤ t.card + 2 * aL.card at hL
  rw [hs, ht'] at hL
  have hAX := Set.ncard_inter_add_ncard_sdiff_eq_ncard A X
  have hBX := Set.ncard_inter_add_ncard_sdiff_eq_ncard B X
  have hX : (A ∩ X).ncard + (B ∩ X).ncard = X.ncard := by
    have e : (A ∩ X) ∪ (B ∩ X) = X := by
      rw [← Set.union_inter_distrib_right, hc, Set.univ_inter]
    have hj : Disjoint (A ∩ X) (B ∩ X) :=
      hb.disjoint.mono Set.inter_subset_left Set.inter_subset_left
    rw [← Set.ncard_union_eq hj, e]
  change (K.oddComponents.ncard : ℤ) - _ ≤ _
  omega

end MO112058

theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  intro V inst G A B hb hc d d' hd hd'
  apply le_antisymm
  · obtain ⟨X, hX⟩ := hd'.1
    rw [hX]
    exact MO112058.upper_bound hb hc hd X
  · obtain ⟨S, hS, hval⟩ := hd.1
    rw [hval]
    exact hd'.2 (MO112058.deletion_witness hb hc hS)
