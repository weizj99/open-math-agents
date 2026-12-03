import OMAStatements.S_mo_264456

-- Problem: Minimum number of generators for a gloablly generated sheaf over a curve
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_264456.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo264456
open OMA.S_mo_264456 Filter

variable {k P V : Type} [Field k] [AddCommGroup V] [Module k V] {r : ℕ}

/-- A finite family of proper subspaces of the fibres can be avoided simultaneously. -/
theorem avoid [Infinite k] (ev : Ev k P V r) (hsurj : ∀ p, Function.Surjective (ev p))
    (B : Set P) (hB : B.Finite) (W : P → Submodule k (Fin r → k))
    (hW : ∀ p ∈ B, W p ≠ ⊤) : ∃ v : V, ∀ p ∈ B, ev p v ∉ W p := by
  classical
  by_contra hcon
  push Not at hcon
  let F : Finset (Subspace k V) := hB.toFinset.image (fun p => (W p).comap (ev p))
  have htop : (⊤ : Subspace k V) ∉ F := by
    intro h
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h
    have hpB : p ∈ B := hB.mem_toFinset.mp hp
    apply hW p hpB
    rw [eq_top_iff]
    intro x _
    obtain ⟨v, rfl⟩ := hsurj p x
    have : v ∈ (W p).comap (ev p) := by
      have h2 : (W p).comap (ev p) = ⊤ := hpe
      rw [h2]; trivial
    exact this
  apply Subspace.biUnion_ne_univ_of_top_notMem htop
  rw [Set.eq_univ_iff_forall]
  intro v
  obtain ⟨p, hp, hv⟩ := hcon v
  refine Set.mem_iUnion₂.mpr ⟨(W p).comap (ev p), ?_, hv⟩
  exact Finset.mem_image.mpr ⟨p, hB.mem_toFinset.mpr hp, rfl⟩

theorem snoc_le (ev : Ev k P V r) {n : ℕ} (s : Fin n → V) (v : V) (p : P) :
    fiberSpan ev s p ≤ fiberSpan ev (Fin.snoc (α := fun _ => V) s v) p := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, by simp⟩

theorem snoc_mono (ev : Ev k P V r) {n : ℕ} (s : Fin n → V) (v : V) (p : P) :
    Module.finrank k (fiberSpan ev s p)
      ≤ Module.finrank k (fiberSpan ev (Fin.snoc (α := fun _ => V) s v) p) :=
  Submodule.finrank_mono (snoc_le ev s v p)

theorem snoc_strict (ev : Ev k P V r) {n : ℕ} (s : Fin n → V) (v : V) (p : P)
    (hv : ev p v ∉ fiberSpan ev s p) :
    Module.finrank k (fiberSpan ev s p) + 1
      ≤ Module.finrank k (fiberSpan ev (Fin.snoc (α := fun _ => V) s v) p) := by
  have hmem : ev p v ∈ fiberSpan ev (Fin.snoc (α := fun _ => V) s v) p :=
    Submodule.subset_span ⟨Fin.last n, by simp⟩
  have hlt : fiberSpan ev s p < fiberSpan ev (Fin.snoc (α := fun _ => V) s v) p :=
    lt_of_le_of_ne (snoc_le ev s v p) (fun h => hv (h ▸ hmem))
  exact Submodule.finrank_lt_finrank_of_lt hlt

theorem rank_le (ev : Ev k P V r) {n : ℕ} (s : Fin n → V) (p : P) :
    Module.finrank k (fiberSpan ev s p) ≤ n := by
  calc Module.finrank k (fiberSpan ev s p)
      = (Set.range (fun i => ev p (s i))).finrank k := rfl
    _ ≤ Fintype.card (Fin n) := finrank_range_le_card _
    _ = n := Fintype.card_fin n

theorem ne_top_of_lt (ev : Ev k P V r) {n : ℕ} (s : Fin n → V) (p : P)
    (h : Module.finrank k (fiberSpan ev s p) < r) : fiberSpan ev s p ≠ ⊤ := by
  intro htop
  rw [htop, finrank_top, Module.finrank_fin_fun] at h
  exact lt_irrefl _ h

theorem build [Infinite k] [Infinite P] (ev : Ev k P V r)
    (hsurj : ∀ p, Function.Surjective (ev p))
    (hcof : ∀ (n : ℕ) (s : Fin n → V) (p : P), ∀ᶠ q in cofinite,
      Module.finrank k (fiberSpan ev s p) ≤ Module.finrank k (fiberSpan ev s q)) :
    ∀ j, j ≤ r → ∃ s : Fin j → V,
      (∀ p, j ≤ Module.finrank k (fiberSpan ev s p) + 1) ∧
      {p | Module.finrank k (fiberSpan ev s p) < j}.Finite := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun p => Nat.zero_le _, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨s, h1, h2⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨q, hq⟩ := h2.exists_notMem
    have hq' : j ≤ Module.finrank k (fiberSpan ev s q) := by
      simpa using hq
    obtain ⟨v, hv⟩ := avoid ev hsurj _ (h2.insert q) (fun p => fiberSpan ev s p)
      (fun p _ => ne_top_of_lt ev s p (lt_of_le_of_lt (rank_le ev s p) hj))
    refine ⟨Fin.snoc (α := fun _ => V) s v, ?_, ?_⟩
    · intro p
      by_cases hp : Module.finrank k (fiberSpan ev s p) < j
      · have := snoc_strict ev s v p (hv p (Set.mem_insert_of_mem _ hp))
        have := h1 p
        omega
      · have := snoc_mono ev s v p
        omega
    · have hqs := snoc_strict ev s v q (hv q (Set.mem_insert _ _))
      have hc := hcof (j + 1) (Fin.snoc (α := fun _ => V) s v) q
      rw [Filter.eventually_cofinite] at hc
      apply hc.subset
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp ⊢
      omega

end Mo264456

theorem OMA.solution : type_of% @OMA.S_mo_264456.main := by
  intro k P V _ _ _ _ _ r ev hsurj hcof
  obtain ⟨s, h1, h2⟩ := Mo264456.build ev hsurj hcof r le_rfl
  obtain ⟨v, hv⟩ := Mo264456.avoid ev hsurj _ h2 (fun p => OMA.S_mo_264456.fiberSpan ev s p)
    (fun p hp => Mo264456.ne_top_of_lt ev s p hp)
  refine ⟨Fin.snoc (α := fun _ => V) s v, fun p => ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  have hle := Mo264456.rank_le ev (Fin.snoc (α := fun _ => V) s v) p
  have hub : Module.finrank k (OMA.S_mo_264456.fiberSpan ev (Fin.snoc (α := fun _ => V) s v) p) ≤ r := by
    have := Submodule.finrank_le (OMA.S_mo_264456.fiberSpan ev (Fin.snoc (α := fun _ => V) s v) p)
    rwa [Module.finrank_fin_fun] at this
  by_cases hp : Module.finrank k (OMA.S_mo_264456.fiberSpan ev s p) < r
  · have := Mo264456.snoc_strict ev s v p (hv p hp)
    have := h1 p
    omega
  · have := Mo264456.snoc_mono ev s v p
    omega
