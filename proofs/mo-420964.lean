import OMAStatements.S_mo_420964

-- Problem: Question about Clifford volume element
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_420964.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo420964
open CliffordAlgebra

/-- A product of `k` generators lies in the parity-`k` part of the Clifford algebra. -/
theorem prod_mem {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    (l : List M) : (l.map (ι Q)).prod ∈ evenOdd Q (l.length : ZMod 2) := by
  induction l with
  | nil =>
    simpa using (SetLike.GradedOne.one_mem : (1 : CliffordAlgebra Q) ∈ evenOdd Q 0)
  | cons a t ih =>
    have h := SetLike.mul_mem_graded (ι_mem_evenOdd_one Q a) ih
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
    rwa [add_comm] at h

/-- A product of `k` parity-shifting endomorphisms shifts parity by `k`. -/
theorem end_prod {N : Type*} [AddCommGroup N] [Module ℝ N] (G : ZMod 2 → Submodule ℝ N)
    (l : List (Module.End ℝ N))
    (hl : ∀ f ∈ l, ∀ (p : ZMod 2) (x : N), x ∈ G p → f x ∈ G (1 + p)) :
    ∀ (p : ZMod 2) (x : N), x ∈ G p → l.prod x ∈ G ((l.length : ZMod 2) + p) := by
  induction l with
  | nil => intro p x hx; simpa using hx
  | cons f t ih =>
    intro p x hx
    have h1 := ih (fun f hf => hl f (List.mem_cons_of_mem _ hf)) p x hx
    have h2 := hl f List.mem_cons_self _ _ h1
    simp only [List.prod_cons, List.length_cons, Nat.cast_succ, Module.End.mul_apply]
    have e : (t.length : ZMod 2) + 1 + p = 1 + ((t.length : ZMod 2) + p) := by ring
    rw [e]
    exact h2

end Mo420964

open CliffordAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_420964.main := by
  intro m _ Q _ e ρ hρ
  intro g l w W
  have hw : w ∈ evenOdd Q (m : ZMod 2) := by
    have h := Mo420964.prod_mem Q (l.map (fun i => e i))
    simpa [w, l, g, List.map_map, Function.comp_def] using h
  have hmul : ∀ i, w * g i ∈ evenOdd Q ((m : ZMod 2) + 1) := fun i =>
    SetLike.mul_mem_graded hw (ι_mem_evenOdd_one Q (e i))
  have hW : ∀ (p : ZMod 2) (x : OMA.S_mo_420964.Forms m), x ∈ OMA.S_mo_420964.grades m p →
      W x ∈ OMA.S_mo_420964.grades m ((m : ZMod 2) + p) := by
    have h := Mo420964.end_prod (OMA.S_mo_420964.grades m) (l.map (fun i => ρ (g i))) (by
      intro f hf p x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
      exact hρ i p x hx)
    simpa [l] using h
  refine ⟨?_, hmul, ?_, ?_⟩
  · simp [w, W, map_list_prod, List.map_map, Function.comp_def]
  · intro hodd i
    have h := hmul i
    have h0 : (m : ZMod 2) + 1 = 0 := by
      rw [ZMod.natCast_eq_one_iff_odd.2 hodd]; decide
    rw [h0] at h
    exact h
  · intro d hd
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := hW _ _ (hρ i 0 _ (hd i))
    simpa using h
