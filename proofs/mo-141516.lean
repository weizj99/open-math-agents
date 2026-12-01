import OMAStatements.S_mo_141516

-- Problem: mo-141516
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_141516.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO141516

open OMA.S_mo_141516

def edge {m : ℕ} (i : Fin m) : Finset (Fin (m + 1)) := {0, i.succ}

def edgeEmb (m : ℕ) : Fin m ↪ Finset (Fin (m + 1)) where
  toFun := edge
  inj' := by
    intro i j h
    have hi : i.succ ∈ edge j := h ▸ (by simp [edge] : i.succ ∈ edge i)
    simpa [edge, Fin.succ_ne_zero] using hi

def starEdges (m : ℕ) : Finset (Finset (Fin (m + 1))) := Finset.univ.map (edgeEmb m)

theorem edge_mem {m : ℕ} (i : Fin m) : edge i ∈ starEdges m :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem star_card (m : ℕ) : (starEdges m).card = m := by simp [starEdges]

theorem star_uniform (m : ℕ) : ∀ e ∈ starEdges m, e.card = 2 := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
  change (edge i).card = 2
  simp [edge, Ne.symm (Fin.succ_ne_zero i)]

theorem star_connected (m : ℕ) : IsConnectedHypergraph (starEdges m) := by
  intro u v
  let R := fun x y : Fin (m + 1) => ∃ e ∈ starEdges m, x ∈ e ∧ y ∈ e
  have toCenter : ∀ x, Relation.ReflTransGen R x 0 := by
    intro x
    refine Fin.cases Relation.ReflTransGen.refl (fun i => ?_) x
    exact Relation.ReflTransGen.single ⟨edge i, edge_mem i, by simp [edge], by simp [edge]⟩
  have fromCenter : ∀ x, Relation.ReflTransGen R 0 x := by
    intro x
    refine Fin.cases Relation.ReflTransGen.refl (fun i => ?_) x
    exact Relation.ReflTransGen.single ⟨edge i, edge_mem i, by simp [edge], by simp [edge]⟩
  exact (toCenter u).trans (fromCenter v)

theorem star_union {m : ℕ} (L : Finset (Fin m)) (hne : L.Nonempty) :
    (L.map (edgeEmb m)).biUnion id = insert 0 (L.map (Fin.succEmb m)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    change x ∈ ({0, i.succ} : Finset (Fin (m + 1))) at hx
    rcases (Finset.mem_insert.mp hx) with hx | hx
    · exact Finset.mem_insert.mpr (Or.inl hx)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr
        ⟨i, hi, (Finset.mem_singleton.mp hx).symm⟩))
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · obtain ⟨i, hi⟩ := hne
      exact Finset.mem_biUnion.mpr ⟨edge i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by simp [edge]⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_biUnion.mpr ⟨edge i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by simp [edge]⟩

theorem union_card {m : ℕ} {F : Finset (Finset (Fin (m + 1)))}
    (hF : F ⊆ starEdges m) (hne : F.Nonempty) : (F.biUnion id).card = F.card + 1 := by
  obtain ⟨L, _, rfl⟩ := Finset.subset_map_iff.mp hF
  have hL : L.Nonempty := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨i, hi, _⟩ := Finset.mem_map.mp he
    exact ⟨i, hi⟩
  have hz : (0 : Fin (m + 1)) ∉ L.map (Fin.succEmb m) := by
    intro hz
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
    exact Fin.succ_ne_zero i hi
  rw [star_union L hL, Finset.card_insert_of_notMem hz]
  simp

theorem star_subgraphs {m j : ℕ} (hj : 0 < j) :
    subgraphs (starEdges m) (j + 1) = (starEdges m).powersetCard j := by
  ext F
  simp only [subgraphs, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨hF, ?_⟩
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp at h
    · rw [union_card hF hne] at h
      omega
  · rintro ⟨hF, hc⟩
    have hne : F.Nonempty := Finset.card_pos.mp (hc ▸ hj)
    exact ⟨hF, by rw [union_card hF hne, hc]⟩

theorem delta_even {m j : ℕ} (hj : 0 < j) (hpar : j % 2 = 0) :
    delta (starEdges m) (j + 1) = -((m.choose j : ℕ) : ℤ) := by
  let S := (starEdges m).powersetCard j
  have hc : ∀ F ∈ S, F.card = j := fun _ h => (Finset.mem_powersetCard.mp h).2
  have hodd : (S.filter (fun F => F.card % 2 = 1)) = ∅ :=
    Finset.filter_false_of_mem fun F h => by rw [hc F h, hpar]; decide
  have heven : (S.filter (fun F => F.card % 2 = 0)) = S :=
    Finset.filter_true_of_mem fun F h => by rw [hc F h, hpar]
  unfold delta oddCount evenCount
  rw [star_subgraphs hj]
  change (((S.filter (fun F => F.card % 2 = 1)).card : ℤ) -
    ((S.filter (fun F => F.card % 2 = 0)).card : ℤ)) = _
  rw [hodd, heven]
  simp [S, star_card]

theorem central_size {j : ℕ} (hj : 4 ≤ j) : j < (Nat.centralBinom j).size := by
  by_contra! h
  have hc := (Nat.size_le.mp h).le
  have hmul := Nat.mul_le_mul (show j < 2 ^ j from Nat.lt_two_pow_self).le hc
  rw [← mul_pow] at hmul
  exact (Nat.not_le_of_lt (Nat.four_pow_lt_mul_centralBinom j hj)) hmul

theorem bits_gt_half {j : ℕ} (hj : 4 ≤ j) (hpar : j % 2 = 0) :
    j < bits (starEdges (2 * j)) := by
  have hw : j + 1 ∈ Finset.range ((2 * j + 1) + 1) := Finset.mem_range.mpr (by omega)
  have hsup : Nat.size (delta (starEdges (2 * j)) (j + 1)).natAbs ≤ bits (starEdges (2 * j)) :=
    Finset.le_sup (f := fun w => Nat.size (delta (starEdges (2 * j)) w).natAbs) hw
  rw [delta_even (by omega) hpar] at hsup
  apply lt_of_lt_of_le (central_size hj)
  simpa [Nat.centralBinom] using hsup

end MO141516

open MO141516 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141516.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 2 (1 / 2 : ℝ) (by norm_num)
  let j := 2 * (M + 4)
  have hj : 4 ≤ j := by dsimp [j]; omega
  have hpar : j % 2 = 0 := by simp [j]
  have hcard : M ≤ (starEdges (2 * j)).card := by rw [star_card]; dsimp [j]; omega
  have hu := hM _ (starEdges (2 * j)) (star_uniform _) (star_connected _) hcard
  rw [star_card] at hu
  push_cast at hu
  have hl : (j : ℝ) < (OMA.S_mo_141516.bits (starEdges (2 * j)) : ℝ) := by
    exact_mod_cast bits_gt_half hj hpar
  linarith
