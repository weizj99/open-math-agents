import OMAStatements.S_mo_131787

-- Problem: mo-131787
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_131787.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO131787

open OMA.S_mo_131787

variable {α : Type} [DecidableEq α] [SemilatticeInf α]

theorem mem_step {S : Finset α} {z : α} :
    z ∈ lcaStep S ↔ ∃ a ∈ S, ∃ b ∈ S, a ⊓ b = z := by
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact ⟨z, hz, z, hz, inf_idem z⟩
    · obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact ⟨a, ha, b, hb, he⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)

theorem meet_mem {S : Finset α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
    a ⊓ b ∈ lcaStep S :=
  mem_step.mpr ⟨a, ha, b, hb, rfl⟩

variable (tree : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x))

include tree

theorem comparable {x u v : α} (hu : u ≤ x) (hv : v ≤ x) : u ≤ v ∨ v ≤ u := by
  by_cases he : u = v
  · exact Or.inl he.le
  · exact tree x hu hv he

theorem triple (a b c : α) :
    (a ⊓ b) ⊓ c = a ⊓ b ∨ (a ⊓ b) ⊓ c = a ⊓ c := by
  rcases comparable tree (inf_le_left : a ⊓ b ≤ a) (inf_le_left : a ⊓ c ≤ a) with h | h
  · exact Or.inl (inf_eq_left.mpr (h.trans inf_le_right))
  · exact Or.inr (le_antisymm (inf_le_inf_right _ inf_le_left) (le_inf h inf_le_right))

theorem meet_original {S : Finset α} {z c : α} (hz : z ∈ lcaStep S) (hc : c ∈ S) :
    z ⊓ c ∈ lcaStep S := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_step.mp hz
  rcases triple tree a b c with h | h
  · rw [h]
    exact meet_mem ha hb
  · rw [h]
    exact meet_mem ha hc

theorem step_stable (S : Finset α) : lcaStep (lcaStep S) = lcaStep S := by
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_step.mp hz
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_step.mp hb
    rw [← inf_assoc]
    exact meet_original tree (meet_original tree ha hc) hd
  · intro z hz
    exact Finset.mem_union_left _ hz

theorem smaller_meet {x s t : α} (h : x ⊓ s < x ⊓ t) : x ⊓ s = s ⊓ t := by
  apply le_antisymm (le_inf inf_le_right (h.le.trans inf_le_right))
  rcases comparable tree (inf_le_right : x ⊓ t ≤ t) (inf_le_right : s ⊓ t ≤ t) with hq | hr
  · exact (h.not_ge (le_inf inf_le_left (hq.trans inf_le_left))).elim
  · exact le_inf (hr.trans inf_le_left) inf_le_left

theorem cover_meets (S : Finset α) (x : α) :
    ∃ w : α, ∀ s ∈ S, x ⊓ s ∈ insert w (lcaStep S) := by
  by_cases hn : ∃ t ∈ S, x ⊓ t ∉ lcaStep S
  · obtain ⟨t, ht, hnew⟩ := hn
    refine ⟨x ⊓ t, ?_⟩
    intro s hs
    apply Finset.mem_insert.mpr
    by_cases he : x ⊓ s = x ⊓ t
    · exact Or.inl he
    · rcases comparable tree (inf_le_left : x ⊓ s ≤ x) (inf_le_left : x ⊓ t ≤ x) with h | h
      · right
        rw [smaller_meet tree (lt_of_le_of_ne h he)]
        exact meet_mem hs ht
      · have ht' : x ⊓ t ∈ lcaStep S := by
          rw [smaller_meet tree (lt_of_le_of_ne h (Ne.symm he))]
          exact meet_mem ht hs
        exact (hnew ht').elim
  · refine ⟨x, ?_⟩
    intro s hs
    exact Finset.mem_insert_of_mem (by
      by_contra hm
      exact hn ⟨s, hs, hm⟩)

theorem insert_bound (S : Finset α) (x : α) :
    (lcaStep (insert x S)).card ≤ (lcaStep S).card + 2 := by
  obtain ⟨w, hw⟩ := cover_meets tree S x
  have hsub : lcaStep (insert x S) ⊆ insert x (insert w (lcaStep S)) := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_step.mp hz
    rcases Finset.mem_insert.mp ha with hax | haS
    · rw [hax]
      rcases Finset.mem_insert.mp hb with hbx | hbS
      · simp [hbx]
      · exact Finset.mem_insert_of_mem (hw b hbS)
    · rcases Finset.mem_insert.mp hb with hbx | hbS
      · rw [hbx, inf_comm]
        exact Finset.mem_insert_of_mem (hw a haS)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (meet_mem haS hbS))
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_insert_le x (insert w (lcaStep S))
  have h₃ := Finset.card_insert_le w (lcaStep S)
  omega

theorem step_bound (S : Finset α) : S.Nonempty → (lcaStep S).card ≤ 2 * S.card - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    intro _
    by_cases hS : S.Nonempty
    · have h₁ := ih hS
      have h₂ := insert_bound tree S x
      have h₃ := Finset.card_pos.mpr hS
      rw [Finset.card_insert_of_notMem hx]
      omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simp [lcaStep]

theorem iterate_pos (S : Finset α) (n : ℕ) : lcaStep^[n + 1] S = lcaStep S := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, step_stable tree]

end MO131787

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ tree S hS m
  cases m with
  | zero =>
    change S.card ≤ 2 * S.card - 1
    have h := Finset.card_pos.mpr hS
    omega
  | succ n =>
    rw [MO131787.iterate_pos tree S n]
    exact MO131787.step_bound tree S hS
