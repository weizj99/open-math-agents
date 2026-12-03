import OMAStatements.S_mo_507979

-- Problem: Normal Generation by a Single Elementary Transvection
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_507979.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo507979

open Matrix Matrix.SpecialLinearGroup

section general

variable {S : Type} [CommRing S] {n : ℕ}

lemma comm_rel {a b c : Fin n} (hac : a ≠ c) (hcb : c ≠ b) (hab : a ≠ b) (x y : S) :
    (transvection hab (x * y) : SpecialLinearGroup (Fin n) S) =
      transvection hac x * transvection hcb y * (transvection hac x)⁻¹ *
        (transvection hcb y)⁻¹ := by
  rw [transvection_inv, transvection_inv]
  apply Subtype.ext
  simp [transvection_coe, mul_add, add_mul, hac.symm, hcb.symm, hab.symm,
    single_mul_single_of_ne]
  ext p q
  simp only [Matrix.add_apply, single_apply]
  split_ifs <;> ring

variable (N : Subgroup (SpecialLinearGroup (Fin n) S)) [hN : N.Normal] {e : S} (he : e * e = e)

include hN he in
lemma col_move {a c : Fin n} (hac : a ≠ c) (h : transvection hac e ∈ N) {b : Fin n}
    (hab : a ≠ b) : transvection hab e ∈ N := by
  by_cases hcb : c = b
  · subst hcb; exact h
  · have key := comm_rel hac hcb hab e e
    rw [he] at key
    rw [key, mul_assoc, mul_assoc]
    refine N.mul_mem h ?_
    rw [← mul_assoc]
    exact hN.conj_mem _ (N.inv_mem h) _

include hN he in
lemma row_move {c b : Fin n} (hcb : c ≠ b) (h : transvection hcb e ∈ N) {a : Fin n}
    (hab : a ≠ b) : transvection hab e ∈ N := by
  by_cases hac : a = c
  · subst hac; exact h
  · have key := comm_rel hac hcb hab e e
    rw [he] at key
    rw [key]
    exact N.mul_mem (hN.conj_mem _ h _) (N.inv_mem h)

include hN he in
lemma all_mem (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) (h : transvection hij e ∈ N)
    {a b : Fin n} (hab : a ≠ b) : transvection hab e ∈ N := by
  by_cases hib : i = b
  · subst hib
    obtain ⟨c, hci, hca⟩ : ∃ c : Fin n, c ≠ i ∧ c ≠ a := by
      by_contra hcon
      push Not at hcon
      have h0 := hcon ⟨0, by omega⟩
      have h1 := hcon ⟨1, by omega⟩
      have h2 := hcon ⟨2, by omega⟩
      simp only [Fin.ext_iff, ne_eq] at h0 h1 h2
      omega
    have h1 : transvection (Ne.symm hci) e ∈ N := col_move N he hij h _
    have h2 : transvection (Ne.symm hca) e ∈ N := row_move N he _ h1 _
    exact col_move N he _ h2 _
  · have h1 : transvection hib e ∈ N := col_move N he hij h _
    exact row_move N he _ h1 _

end general

section prod

variable {R : Type} [CommRing R] {n : ℕ}

lemma map_fst_transvection {a b : Fin n} (h : a ≠ b) (c : ZMod 2) :
    SpecialLinearGroup.map (n := Fin n) (RingHom.fst R (ZMod 2))
      (transvection h ((0, c) : R × ZMod 2)) = 1 := by
  apply Subtype.ext
  ext p q
  simp [transvection_coe, Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> simp

lemma map_snd_transvection {a b : Fin n} (h : a ≠ b) (c : ZMod 2) :
    (SpecialLinearGroup.map (n := Fin n) (RingHom.snd R (ZMod 2))
      (transvection h ((0, c) : R × ZMod 2))).1 = Matrix.transvection a b c := by
  ext p q
  simp [transvection_coe, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs <;> simp

/-- lift of a transvection structure over `ZMod 2`. -/
noncomputable def U (ts : TransvectionStruct (Fin n) (ZMod 2)) :
    SpecialLinearGroup (Fin n) (R × ZMod 2) :=
  transvection ts.hij ((0, ts.c) : R × ZMod 2)

lemma map_fst_prod (L : List (TransvectionStruct (Fin n) (ZMod 2))) :
    SpecialLinearGroup.map (n := Fin n) (RingHom.fst R (ZMod 2)) (L.map U).prod = 1 := by
  induction L with
  | nil => simp
  | cons ts L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, mul_one]
    exact map_fst_transvection ts.hij ts.c

lemma map_snd_prod (L : List (TransvectionStruct (Fin n) (ZMod 2))) :
    (SpecialLinearGroup.map (n := Fin n) (RingHom.snd R (ZMod 2)) (L.map U).prod).1 =
      (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => simp
  | cons ts L ih =>
    have hm : ∀ X Y : SpecialLinearGroup (Fin n) (ZMod 2), (X * Y).1 = X.1 * Y.1 :=
      fun _ _ => rfl
    rw [List.map_cons, List.prod_cons, map_mul, hm, ih, List.map_cons, List.prod_cons]
    congr 1
    exact map_snd_transvection ts.hij ts.c

lemma ext_prod (A B : SpecialLinearGroup (Fin n) (R × ZMod 2))
    (h1 : SpecialLinearGroup.map (n := Fin n) (RingHom.fst R (ZMod 2)) A =
      SpecialLinearGroup.map (n := Fin n) (RingHom.fst R (ZMod 2)) B)
    (h2 : (SpecialLinearGroup.map (n := Fin n) (RingHom.snd R (ZMod 2)) A).1 =
      (SpecialLinearGroup.map (n := Fin n) (RingHom.snd R (ZMod 2)) B).1) : A = B := by
  apply Subtype.ext
  ext p q
  · have := congrArg (fun M : SpecialLinearGroup (Fin n) R => M.1 p q) h1
    simpa [map_apply_coe] using this
  · have := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M p q) h2
    simpa [map_apply_coe] using this

end prod

end Mo507979

open Matrix Matrix.SpecialLinearGroup in
theorem OMA.solution : type_of% @OMA.S_mo_507979.main := by
  intro R _ n hn i j t
  have hij : i ≠ j := by
    intro h; have := congrArg Fin.val h; simp [i, j] at this
  have ht : t = transvection hij ((0, 1) : R × ZMod 2) := rfl
  apply le_antisymm
  · intro A hA
    rw [MonoidHom.mem_ker] at hA
    set N := Subgroup.normalClosure {t} with hNdef
    have htN : transvection hij ((0, 1) : R × ZMod 2) ∈ N := by
      rw [← ht]; exact Subgroup.subset_normalClosure (Set.mem_singleton t)
    have he : ((0, 1) : R × ZMod 2) * (0, 1) = (0, 1) := by ext <;> simp
    have hU : ∀ ts : TransvectionStruct (Fin n) (ZMod 2), (Mo507979.U ts : SpecialLinearGroup (Fin n) (R × ZMod 2)) ∈ N := by
      intro ts
      have hc : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      unfold Mo507979.U
      rcases hc ts.c with h0 | h1
      · rw [h0]
        have : ((0, 0) : R × ZMod 2) = 0 := rfl
        rw [this, transvection_coeff_zero]
        exact N.one_mem
      · rw [h1]
        exact Mo507979.all_mem N he hn hij htN ts.hij
    set g : Matrix (Fin n) (Fin n) (ZMod 2) :=
      (SpecialLinearGroup.map (n := Fin n) (RingHom.snd R (ZMod 2)) A).1 with hg
    obtain ⟨L, L', D, hD⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec g
    have hdet : g.det = 1 := (SpecialLinearGroup.map (n := Fin n) (RingHom.snd R (ZMod 2)) A).2
    rw [hD, det_mul, det_mul, Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.TransvectionStruct.det_toMatrix_prod, det_diagonal, one_mul, mul_one] at hdet
    have hDone : D = fun _ => 1 := by
      funext k
      have hc : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      apply hc
      intro hk
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk] at hdet
      exact zero_ne_one hdet
    have hdiag : diagonal D = 1 := by rw [hDone]; exact diagonal_one
    rw [hdiag, mul_one] at hD
    have hAB : A = (L.map Mo507979.U).prod * (L'.map Mo507979.U).prod := by
      apply Mo507979.ext_prod
      · rw [hA, map_mul, Mo507979.map_fst_prod, Mo507979.map_fst_prod, mul_one]
      · have hm : ∀ X Y : SpecialLinearGroup (Fin n) (ZMod 2), (X * Y).1 = X.1 * Y.1 :=
          fun _ _ => rfl
        rw [map_mul, hm, Mo507979.map_snd_prod, Mo507979.map_snd_prod, ← hD]
    rw [hAB]
    exact N.mul_mem (Subgroup.list_prod_mem _ (by
      intro x hx
      obtain ⟨ts, -, rfl⟩ := List.mem_map.mp hx
      exact hU ts)) (Subgroup.list_prod_mem _ (by
      intro x hx
      obtain ⟨ts, -, rfl⟩ := List.mem_map.mp hx
      exact hU ts))
  · apply Subgroup.normalClosure_le_normal
    rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, ht]
    exact Mo507979.map_fst_transvection hij 1
