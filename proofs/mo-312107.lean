import OMAStatements.S_mo_312107

-- Problem: mo-312107
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_312107.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_312107

namespace MO312107

theorem difference_zero_iff {n : ℕ} (c : Fin 3) (i j : Fin n) (p : Placement n) :
    lineDifference c i j p = 0 ↔ lineValue c (p i) = lineValue c (p j) := by
  change lineValue c (p i) - lineValue c (p j) = 0 ↔ _
  exact sub_eq_zero

theorem mem_common_iff {n : ℕ} (parts : Fin 3 → Setoid (Fin n)) (p : Placement n) :
    p ∈ (withinBlockSpan parts).dualCoannihilator ↔
      ∀ c i j, (parts c).r i j → lineValue c (p i) = lineValue c (p j) := by
  constructor
  · intro hp c i j hij
    apply (difference_zero_iff c i j p).mp
    apply (Submodule.mem_dualCoannihilator p).mp hp
    exact Submodule.subset_span ⟨c, i, j, hij, rfl⟩
  · intro h
    have hle : withinBlockSpan parts ≤ LinearMap.ker (Module.Dual.eval ℝ (Placement n) p) := by
      apply Submodule.span_le.mpr
      rintro f ⟨c, i, j, hij, rfl⟩
      exact (difference_zero_iff c i j p).mpr (h c i j hij)
    exact (Submodule.mem_dualCoannihilator p).mpr (fun _ hf => hle hf)

theorem exists_nonzero_on_common {n : ℕ} (S : Submodule ℝ (Module.Dual ℝ (Placement n)))
    (f : Module.Dual ℝ (Placement n)) (hf : f ∉ S) :
    ∃ w : S.dualCoannihilator, f w ≠ 0 := by
  by_contra! h
  apply hf
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)]
  exact (Submodule.mem_dualAnnihilator f).mpr (fun w hw => h ⟨w, hw⟩)

theorem simultaneous_nonzero {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : ι → V →ₗ[ℝ] ℝ) (hw : ∀ i, ∃ y, f i y ≠ 0) (s : Finset ι) :
    ∃ x : V, ∀ i ∈ s, f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := hw a
    let bad (i : ι) : ℝ := -(f i x) / f i y
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert a s).image bad)
    refine ⟨x + t • y, ?_⟩
    intro i hi hz
    have he : f i x + t * f i y = 0 := by simpa [smul_eq_mul] using hz
    by_cases h : f i y = 0
    · rcases Finset.mem_insert.mp hi with rfl | hs
      · exact hy h
      · exact hx i hs (by simpa [h] using he)
    · apply ht
      have hb : t = bad i := (eq_div_iff h).mpr (by linarith)
      rw [hb]
      exact Finset.mem_image_of_mem bad hi

end MO312107

open MO312107

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  classical
  intro n _ parts _
  constructor
  · rintro ⟨p, hp⟩ c i j hcross hspan
    have hmem := (mem_common_iff parts p).mpr (fun c i j => (hp c i j).mp)
    have hz := (Submodule.mem_dualCoannihilator p).mp hmem _ hspan
    exact hcross ((hp c i j).mpr ((difference_zero_iff c i j p).mp hz))
  · intro houtside
    let S := withinBlockSpan parts
    let Cross := {q : Fin 3 × Fin n × Fin n // ¬ (parts q.1).r q.2.1 q.2.2}
    let form (q : Cross) : S.dualCoannihilator →ₗ[ℝ] ℝ :=
      (lineDifference q.val.1 q.val.2.1 q.val.2.2).comp S.dualCoannihilator.subtype
    have hw (q : Cross) : ∃ w, form q w ≠ 0 :=
      exists_nonzero_on_common S _ (houtside q.val.1 q.val.2.1 q.val.2.2 q.property)
    obtain ⟨p, hp⟩ := simultaneous_nonzero form hw Finset.univ
    refine ⟨p.val, fun c i j => ⟨(mem_common_iff parts p.val).mp p.property c i j, ?_⟩⟩
    intro heq
    by_contra hcross
    let q : Cross := ⟨(c, i, j), hcross⟩
    exact hp q (Finset.mem_univ q) ((difference_zero_iff c i j p.val).mpr heq)
