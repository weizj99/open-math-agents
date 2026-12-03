import OMAStatements.S_arxiv_2501_03025

-- Problem: Normalizations of factorizations over convex cones and their effects on extension complexity
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2501_03025.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped InnerProductSpace

namespace Fab2501

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bil {ι κ : Type*} (f f' : ι → E) (h h' : κ → E)
    (H : ∀ i k, ⟪f i, h k⟫_ℝ = ⟪f' i, h' k⟫_ℝ) (u : ι →₀ ℝ) (v : κ →₀ ℝ) :
    ⟪Finsupp.linearCombination ℝ f u, Finsupp.linearCombination ℝ h v⟫_ℝ =
    ⟪Finsupp.linearCombination ℝ f' u, Finsupp.linearCombination ℝ h' v⟫_ℝ := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u1 u2 h1 h2 => simp only [map_add, inner_add_left, h1, h2]
  | single i c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v1 v2 h1 h2 => simp only [map_add, inner_add_right, h1, h2]
    | single k d =>
      simp only [Finsupp.linearCombination_single, inner_smul_left, inner_smul_right, H]

theorem core [FiniteDimensional ℝ E] (A B : Set E) (f' : A → E) (h' : B → E)
    (hA : Submodule.span ℝ A = ⊤) (hB : Submodule.span ℝ B = ⊤)
    (H : ∀ (a : A) (b : B), ⟪(a : E), (b : E)⟫_ℝ = ⟪f' a, h' b⟫_ℝ) :
    ∃ G Q : E ≃ₗ[ℝ] E, (∀ a : A, G a = f' a) ∧ (∀ b : B, Q b = h' b) ∧
      Q.toLinearMap = G.symm.toLinearMap.adjoint := by
  have hΦ : LinearMap.range (Finsupp.linearCombination ℝ (fun a : A => (a : E))) = ⊤ := by
    rw [Finsupp.range_linearCombination, Subtype.range_coe]; exact hA
  have hΨ : LinearMap.range (Finsupp.linearCombination ℝ (fun b : B => (b : E))) = ⊤ := by
    rw [Finsupp.range_linearCombination, Subtype.range_coe]; exact hB
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective _ hΦ
  obtain ⟨t, ht⟩ := LinearMap.exists_rightInverse_of_surjective _ hΨ
  have hs' : ∀ x, Finsupp.linearCombination ℝ (fun a : A => (a : E)) (s x) = x :=
    fun x => by simpa using LinearMap.congr_fun hs x
  have ht' : ∀ x, Finsupp.linearCombination ℝ (fun b : B => (b : E)) (t x) = x :=
    fun x => by simpa using LinearMap.congr_fun ht x
  have key : ∀ (u : A →₀ ℝ) (v : B →₀ ℝ),
      ⟪Finsupp.linearCombination ℝ (fun a : A => (a : E)) u,
        Finsupp.linearCombination ℝ (fun b : B => (b : E)) v⟫_ℝ =
      ⟪Finsupp.linearCombination ℝ f' u, Finsupp.linearCombination ℝ h' v⟫_ℝ :=
    bil _ _ _ _ H
  let G0 : E →ₗ[ℝ] E := Finsupp.linearCombination ℝ f' ∘ₗ s
  let Q0 : E →ₗ[ℝ] E := Finsupp.linearCombination ℝ h' ∘ₗ t
  have hGQ : ∀ x y, ⟪G0 x, Q0 y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have := key (s x) (t y)
    rw [hs', ht'] at this
    exact this.symm
  have hGinj : Function.Injective G0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have : ⟪x, x⟫_ℝ = 0 := by rw [← hGQ, hx, inner_zero_left]
    exact inner_self_eq_zero.1 this
  have hQinj : Function.Injective Q0 := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have : ⟪x, x⟫_ℝ = 0 := by rw [← hGQ, hx, inner_zero_right]
    exact inner_self_eq_zero.1 this
  have hGsurj : Function.Surjective G0 := LinearMap.injective_iff_surjective.1 hGinj
  have hQsurj : Function.Surjective Q0 := LinearMap.injective_iff_surjective.1 hQinj
  let G : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective G0 ⟨hGinj, hGsurj⟩
  let Q : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective Q0 ⟨hQinj, hQsurj⟩
  have hGc : ∀ x, G x = G0 x := fun x => rfl
  have hQc : ∀ x, Q x = Q0 x := fun x => rfl
  refine ⟨G, Q, ?_, ?_, ?_⟩
  · intro a
    rw [hGc, ← sub_eq_zero]
    obtain ⟨y, hy⟩ := hQsurj (G0 a - f' a)
    have h1 : ⟪G0 (a : E) - f' a, Q0 y⟫_ℝ = 0 := by
      rw [inner_sub_left, hGQ]
      have := key (Finsupp.single a 1) (t y)
      rw [ht'] at this
      simp only [Finsupp.linearCombination_single, one_smul] at this
      rw [this]; exact sub_self _
    rw [hy] at h1
    exact inner_self_eq_zero.1 h1
  · intro b
    rw [hQc, ← sub_eq_zero]
    obtain ⟨x, hx⟩ := hGsurj (Q0 b - h' b)
    have h1 : ⟪G0 x, Q0 (b : E) - h' b⟫_ℝ = 0 := by
      rw [inner_sub_right, hGQ]
      have := key (s x) (Finsupp.single b 1)
      rw [hs'] at this
      simp only [Finsupp.linearCombination_single, one_smul] at this
      rw [this]; exact sub_self _
    rw [hx] at h1
    exact inner_self_eq_zero.1 h1
  · rw [LinearMap.eq_adjoint_iff]
    intro x y
    show ⟪Q x, y⟫_ℝ = ⟪x, G.symm y⟫_ℝ
    have h2 : ⟪G (G.symm y), Q x⟫_ℝ = ⟪G.symm y, x⟫_ℝ := hGQ _ _
    rw [LinearEquiv.apply_symm_apply] at h2
    rw [real_inner_comm, h2, real_inner_comm]

end Fab2501

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main := by
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hA hB g q H
  exact Fab2501.core A B (fun a => (g a : E)) (fun b => (q b : E)) hA hB H
