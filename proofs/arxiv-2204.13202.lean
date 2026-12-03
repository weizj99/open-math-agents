import OMAStatements.S_arxiv_2204_13202

-- Problem: Hilbert's 13th Problem for Algebraic Groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2204_13202.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS2204

open scoped TensorProduct

/-- An element whose coordinates in a `K`-basis all lie in `K₀` is in the `K₀`-span of the basis. -/
theorem mem_span_of_coords {k K A ι : Type*} [Field k] [Field K] [Algebra k K] [Ring A]
    [Algebra K A] [Fintype ι] (K₀ : IntermediateField k K) (b : Module.Basis ι K A) (x : A)
    (h : ∀ l, b.repr x l ∈ K₀) : x ∈ Submodule.span K₀ (Set.range b) := by
  have key : ∑ l, b.repr x l • b l ∈ Submodule.span K₀ (Set.range b) := by
    refine Submodule.sum_mem _ fun l _ => ?_
    have e : b.repr x l • b l = (⟨b.repr x l, h l⟩ : K₀) • b l := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  rwa [b.sum_repr] at key

end LTS2204

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13202.main := by
  intro k K A _ _ _ _ _ _ S
  classical
  let n := Module.finrank K A
  let b : Module.Basis (Fin n) K A := Module.finBasis K A
  let f : (Fin n × Fin n × Fin n) ⊕ (Fin n ⊕ (S × Fin n)) → K := fun t =>
    match t with
    | .inl (i, j, l) => b.repr (b i * b j) l
    | .inr (.inl l) => b.repr 1 l
    | .inr (.inr (s, l)) => b.repr (s : A) l
  let K₀ : IntermediateField k K := IntermediateField.adjoin k (Set.range f)
  have hf : ∀ t, f t ∈ K₀ := fun t => IntermediateField.subset_adjoin k _ ⟨t, rfl⟩
  refine ⟨K₀, IntermediateField.fg_adjoin_of_finite (Set.finite_range f), ?_⟩
  let p : Submodule K₀ A := Submodule.span K₀ (Set.range b)
  have h1 : (1 : A) ∈ p := LTS2204.mem_span_of_coords K₀ b 1 fun l => hf (.inr (.inl l))
  have hbb : ∀ i j, b i * b j ∈ p := fun i j =>
    LTS2204.mem_span_of_coords K₀ b _ fun l => hf (.inl (i, j, l))
  have hpp : p * p ≤ p := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact hbb i j
  have hmul : ∀ x y, x ∈ p → y ∈ p → x * y ∈ p := fun x y hx hy =>
    hpp (Submodule.mul_mem_mul hx hy)
  let A₀ : Subalgebra K₀ A := p.toSubalgebra h1 hmul
  refine ⟨A₀, ?_, ?_⟩
  · intro s hs
    exact LTS2204.mem_span_of_coords K₀ b s fun l => hf (.inr (.inr (⟨s, hs⟩, l)))
  let v : Fin n → A₀ := fun i => ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hli : LinearIndependent K₀ v := by
    have h : LinearIndependent K₀ (fun i => b i) := b.linearIndependent.restrict_scalars' K₀
    exact LinearIndependent.of_comp A₀.val.toLinearMap h
  have hsp : ⊤ ≤ Submodule.span K₀ (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ p := hx
    refine Submodule.span_induction
      (p := fun x hx => (⟨x, hx⟩ : A₀) ∈ Submodule.span K₀ (Set.range v)) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y hx hy ihx ihy
      exact Submodule.add_mem _ ihx ihy
    · intro c x hx ih
      exact Submodule.smul_mem _ c ih
  let b₀ : Module.Basis (Fin n) K₀ A₀ := Module.Basis.mk hli hsp
  let φ : K ⊗[K₀] A₀ →ₐ[K] A :=
    Algebra.TensorProduct.lift (Algebra.ofId K A) A₀.val (fun x y => Algebra.commutes x _)
  have hφ : ∀ (x : K) (a : A₀), φ (x ⊗ₜ a) = x • (a : A) := by
    intro x a
    exact (Algebra.TensorProduct.lift_tmul _ _ _ x a).trans (Algebra.smul_def x (a : A)).symm
  have hbij : Function.Bijective φ := by
    have e : φ.toLinearMap = ((b₀.baseChange K).equiv b (Equiv.refl _)).toLinearMap := by
      refine (b₀.baseChange K).ext fun i => ?_
      have hb : (b₀.baseChange K) i = 1 ⊗ₜ v i := by
        rw [Module.Basis.baseChange_apply, Module.Basis.mk_apply]
      show φ ((b₀.baseChange K) i) =
        ((b₀.baseChange K).equiv b (Equiv.refl _)) ((b₀.baseChange K) i)
      rw [Module.Basis.equiv_apply, hb, hφ, one_smul]
      rfl
    have e' : (φ : K ⊗[K₀] A₀ → A) = ((b₀.baseChange K).equiv b (Equiv.refl _)) := by
      funext z
      exact congrArg (fun g : K ⊗[K₀] A₀ →ₗ[K] A => g z) e
    rw [e']
    exact LinearEquiv.bijective _
  exact ⟨AlgEquiv.ofBijective φ hbij, fun x a => hφ x a⟩
