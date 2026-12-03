import OMAStatements.S_mo_508014

-- Problem: Local conjugacy class of measure preserving transformations
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_508014.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_508014.main := by
  intro G _ _ _ _ t ht hd
  have ht1 : t ≠ 1 := by simpa using ht 1 one_pos
  obtain ⟨P, Q, hP, hQ, htP, h1Q, hPQ⟩ := t2_separation ht1
  have hg : Continuous (fun p : G × G => p.1⁻¹ * p.2) := by fun_prop
  have hop : IsOpen ((fun p : G × G => p.1⁻¹ * p.2) ⁻¹' Q) := hQ.preimage hg
  obtain ⟨S, T, hS, hT, htS, htT, hST⟩ := isOpen_prod_iff.mp hop t t (by simpa using h1Q)
  have hN : IsOpen (S ∩ T ∩ P) := (hS.inter hT).inter hP
  have hV : OMA.S_mo_508014.localClass t (closure (S ∩ T ∩ P))ᶜ
      = OMA.S_mo_508014.localClass t univ := by
    apply Subset.antisymm (image_mono (subset_univ _))
    rintro _ ⟨h, -, rfl⟩
    by_cases hh : h ∈ closure (S ∩ T ∩ P)
    · refine ⟨h * t, ?_, ?_⟩
      · intro hht
        have key : h⁻¹ * (h * t) ∈ closure Q :=
          map_mem_closure₂ (f := fun a b : G => a⁻¹ * b) hg hh hht
            (fun a ha b hb => hST (Set.mk_mem_prod ha.1.1 hb.1.2))
        rw [inv_mul_cancel_left] at key
        exact Set.disjoint_left.mp (hPQ.symm.closure_left hP) key htP
      · show h * t * t * (h * t)⁻¹ = h * t * h⁻¹
        group
    · exact ⟨h, hh, rfl⟩
  refine ⟨(closure (S ∩ T ∩ P))ᶜ, isClosed_closure.isOpen_compl, ?_, ?_, hV, ?_⟩
  · intro h1
    exact Set.disjoint_left.mp (hPQ.closure_left hQ)
      (closure_mono (inter_subset_right) h1) h1Q
  · rw [compl_compl]
    exact interior_maximal subset_closure hN ⟨⟨htS, htT⟩, htP⟩
  · rw [hV]; exact hd.closure_eq
