import OMAStatements.S_mo_474055

-- Problem: Which posets arise from closed, transitive relations?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_474055.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo474055

open Set

/-- If `S` is compact and the pulled-back order is closed in `S × S`, then the order of `P`
is closed for the quotient (coinduced) topology of a surjection `f : S → P`. -/
theorem order_closed_coinduced {S P : Type} [inst : TopologicalSpace S] [CompactSpace S]
    [PartialOrder P] [t : TopologicalSpace P] (f : S → P)
    (ht : t = TopologicalSpace.coinduced f inst) (hf : Function.Surjective f)
    (hcl : IsClosed {ab : S × S | f ab.1 ≤ f ab.2}) :
    IsClosed {uv : P × P | uv.1 ≤ uv.2} := by
  subst ht
  let t' : TopologicalSpace P := TopologicalSpace.coinduced f inst
  -- `f` is a closed map
  have clm : ∀ C : Set S, IsClosed C → IsClosed (f '' C) := by
    intro C hC
    rw [isClosed_coinduced]
    have hEq : f ⁻¹' (f '' C) = Prod.snd '' (({ab : S × S | ab.1 ∈ C} ∩
        {ab : S × S | f ab.1 ≤ f ab.2}) ∩ {ab : S × S | f ab.2 ≤ f ab.1}) := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨(x, y), ⟨⟨hx, hxy.le⟩, hxy.ge⟩, rfl⟩
      · rintro ⟨⟨x, y'⟩, ⟨⟨hx, h1⟩, h2⟩, rfl⟩
        exact ⟨x, hx, le_antisymm h1 h2⟩
    rw [hEq]
    exact isClosedMap_snd_of_compactSpace _
      (((hC.preimage continuous_fst).inter hcl).inter (hcl.preimage continuous_swap))
  -- fibres are compact
  have fibc : ∀ a0 : S, IsCompact (f ⁻¹' {f a0}) := by
    intro a0
    have hEq : f ⁻¹' {f a0} = (fun a : S => (a, a0)) ⁻¹' {ab : S × S | f ab.1 ≤ f ab.2} ∩
        (fun a : S => (a0, a)) ⁻¹' {ab : S × S | f ab.1 ≤ f ab.2} := by
      ext a
      constructor
      · intro h
        have h' : f a = f a0 := h
        exact ⟨h'.le, h'.ge⟩
      · rintro ⟨h1, h2⟩
        exact le_antisymm h1 h2
    rw [hEq]
    exact ((hcl.preimage (by fun_prop)).inter (hcl.preimage (by fun_prop))).isCompact
  rw [← isOpen_compl_iff, isOpen_prod_iff]
  intro p q hpq
  obtain ⟨a0, rfl⟩ := hf p
  obtain ⟨b0, rfl⟩ := hf q
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ :=
    generalized_tube_lemma (fibc a0) (fibc b0) hcl.isOpen_compl (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      have ha' : f a = f a0 := ha
      have hb' : f b = f b0 := hb
      intro hab
      apply hpq
      have hab' : f a ≤ f b := hab
      rw [ha', hb'] at hab'
      exact hab')
  refine ⟨(f '' uᶜ)ᶜ, (f '' vᶜ)ᶜ, (clm _ hu.isClosed_compl).isOpen_compl,
    (clm _ hv.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, hfa⟩
    exact ha (hau hfa)
  · rintro ⟨b, hb, hfb⟩
    exact hb (hbv hfb)
  · rintro ⟨p', q'⟩ ⟨hp', hq'⟩
    obtain ⟨a, rfl⟩ := hf p'
    obtain ⟨b, rfl⟩ := hf q'
    have ha : a ∈ u := by
      by_contra h
      exact hp' ⟨a, h, rfl⟩
    have hb : b ∈ v := by
      by_contra h
      exact hq' ⟨b, h, rfl⟩
    exact huv (show (a, b) ∈ u ×ˢ v from ⟨ha, hb⟩)

end Mo474055

theorem OMA.solution : type_of% @OMA.S_mo_474055.main := by
  intro X P _ _ _ _
  constructor
  · rintro ⟨R, hRc, hT, f, hf, h⟩
    have hD : IsClosed {x : X | R x x} :=
      hRc.preimage (f := fun x : X => (x, x)) (by fun_prop)
    have : CompactSpace {x : X // R x x} := isCompact_iff_compactSpace.mp hD.isCompact
    have hcl : IsClosed {ab : {x : X // R x x} × {x : X // R x x} | f ab.1 ≤ f ab.2} := by
      have hEq : {ab : {x : X // R x x} × {x : X // R x x} | f ab.1 ≤ f ab.2} =
          (fun ab : {x : X // R x x} × {x : X // R x x} => (ab.1.val, ab.2.val)) ⁻¹'
            {xy : X × X | R xy.1 xy.2} := by
        ext ab
        exact (h ab.1 ab.2).symm
      rw [hEq]
      exact hRc.preimage (by fun_prop)
    let t : TopologicalSpace P := TopologicalSpace.coinduced f inferInstance
    have hord : IsClosed {uv : P × P | uv.1 ≤ uv.2} :=
      Mo474055.order_closed_coinduced f rfl hf hcl
    have : OrderClosedTopology P := ⟨hord⟩
    exact ⟨{x : X | R x x}, t, hD, inferInstance, hord, f, continuous_coinduced_rng, hf⟩
  · rintro ⟨D, t, hD, hT2, hord, f, hfc, hfs⟩
    let : TopologicalSpace P := t
    have : T2Space P := hT2
    have : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
    refine ⟨fun x y => ∃ (hx : x ∈ D) (hy : y ∈ D), f ⟨x, hx⟩ ≤ f ⟨y, hy⟩, ?_, ?_, ?_⟩
    · have hEq : {xy : X × X | ∃ (hx : xy.1 ∈ D) (hy : xy.2 ∈ D), f ⟨xy.1, hx⟩ ≤ f ⟨xy.2, hy⟩} =
          (fun ab : D × D => (ab.1.val, ab.2.val)) '' {ab : D × D | f ab.1 ≤ f ab.2} := by
        ext xy
        constructor
        · rintro ⟨hx, hy, hle⟩
          exact ⟨(⟨xy.1, hx⟩, ⟨xy.2, hy⟩), hle, rfl⟩
        · rintro ⟨⟨a, b⟩, hle, rfl⟩
          exact ⟨a.2, b.2, hle⟩
      rw [hEq]
      have hc : IsClosed {ab : D × D | f ab.1 ≤ f ab.2} :=
        hord.preimage (f := fun ab : D × D => (f ab.1, f ab.2)) (by fun_prop)
      exact (hc.isCompact.image (by fun_prop)).isClosed
    · rintro x y z ⟨hx, hy, h1⟩ ⟨hy', hz, h2⟩
      exact ⟨hx, hz, h1.trans h2⟩
    · have hRD : ∀ x : X, (∃ (hx : x ∈ D) (hy : x ∈ D), f ⟨x, hx⟩ ≤ f ⟨x, hy⟩) → x ∈ D :=
        fun x hx => hx.1
      refine ⟨fun x => f ⟨x.1, hRD x.1 x.2⟩, ?_, ?_⟩
      · intro p
        obtain ⟨d, rfl⟩ := hfs p
        exact ⟨⟨d.1, d.2, d.2, le_rfl⟩, rfl⟩
      · intro x y
        constructor
        · rintro ⟨hx, hy, hle⟩
          exact hle
        · intro hle
          exact ⟨hRD x.1 x.2, hRD y.1 y.2, hle⟩
