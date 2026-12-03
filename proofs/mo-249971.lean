import OMAStatements.S_mo_249971

-- Problem: About Frobenius's theorem for differential forms
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_249971.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo249971
open OMA.S_mo_249971

/-- The counterexample form `dx0 + x0 dx1` on the plane. -/
def cv : Form 1 := fun x => ![1, x 0]

/-- The form `dx1`. -/
def cs : Form 1 := fun _ => ![0, 1]

lemma ext01 (w : Form 1) (h0 : ∀ y, w y 0 = 1) (h1 : ∀ y, w y 1 = y 0) (y : Space 1) :
    exterior w y 0 1 = 1 := by
  have a : (fun y => w y 1) = fun y : Space 1 => y 0 := funext h1
  have b : (fun y => w y 0) = fun _ : Space 1 => (1 : ℝ) := funext h0
  have c : fderiv ℝ (fun y : Space 1 => y 0) y
      = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (1 + 1) => ℝ) 0).hasFDerivAt.fderiv
  unfold exterior
  rw [a, b, c]
  simp [basisVec]

lemma ext_anti (w : Form 1) (y : Space 1) (i j : Fin (1 + 1)) :
    exterior w y i j = - exterior w y j i := by
  simp [exterior]

lemma ext_self (w : Form 1) (y : Space 1) (i : Fin (1 + 1)) :
    exterior w y i i = 0 := by
  simp [exterior]

end Mo249971

open OMA.S_mo_249971 Mo249971 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249971.main) := by
  intro h
  have hsm : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => cv x i) Set.univ := by
    intro i
    rw [contDiffOn_univ]
    revert i
    rw [Fin.forall_fin_two]
    constructor
    · simpa [cv] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Space 1 => (1 : ℝ)))
    · simpa [cv] using (contDiff_apply ℝ ℝ (0 : Fin (1 + 1)) : ContDiff ℝ (⊤ : ℕ∞) _)
  have hne : ∀ x ∈ (Set.univ : Set (Space 1)), cv x 0 ≠ 0 := by
    intro x _
    simp [cv]
  have hloc : ∀ x ∈ (Set.univ : Set (Space 1)), ∃ (V : Set (Space 1)) (σ : Form 1),
      IsOpen V ∧ x ∈ V ∧ V ⊆ Set.univ ∧
      (∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => σ y i) V) ∧
      ∀ y ∈ V, ∀ i j, exterior cv y i j = cv y i * σ y j - cv y j * σ y i := by
    intro x _
    refine ⟨Set.univ, cs, isOpen_univ, Set.mem_univ _, subset_rfl, ?_, ?_⟩
    · intro i
      simp only [cs]
      exact contDiffOn_const
    · intro y _
      have e := ext01 cv (by intro y; simp [cv]) (by intro y; simp [cv]) y
      rw [Fin.forall_fin_two]
      constructor <;> rw [Fin.forall_fin_two] <;> constructor
      · rw [ext_self]; ring
      · rw [e]; simp [cv, cs]
      · rw [ext_anti, e]; simp [cv, cs]
      · rw [ext_self]; ring
  have key := h 1 Set.univ cv isOpen_univ hsm hne hloc 0 (Set.mem_univ _) 0 1
  rw [ext01 (normalized cv) (by intro y; simp [normalized, cv])
    (by intro y; simp [normalized, cv])] at key
  exact one_ne_zero key
