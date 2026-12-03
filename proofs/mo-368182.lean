import OMAStatements.S_mo_368182

-- Problem: Question about generalizing Cauchy identity
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_368182.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Aux368182
open Finset OMA.S_mo_368182

theorem term {R : Type} [CommSemiring R] (m n d : ℕ)
    (x : Fin m → Fin d → R) (y : Fin n → Fin d → R) (c : Fin m × Fin n → Option (Fin d)) :
    (∏ p : Fin m × Fin n, (c p).elim 1 (fun k => x p.1 k * y p.2 k)) =
      (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (degrees c).1 ik) *
        (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (degrees c).2 jk) := by
  have hT : ∀ p : Fin m × Fin n, (c p).elim 1 (fun k => x p.1 k * y p.2 k) =
      (∏ k, if c p = some k then x p.1 k else 1) *
        (∏ k, if c p = some k then y p.2 k else 1) := by
    intro p
    cases h : c p with
    | none => simp
    | some k0 => simp [Finset.prod_ite_eq]
  simp only [hT, Finset.prod_mul_distrib]
  congr 1
  · conv_lhs => rw [Fintype.prod_prod_type]
    conv_rhs => rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro i _
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl; intro k _
    simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl
  · conv_lhs => rw [Fintype.prod_prod_type_right]
    conv_rhs => rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl; intro j _
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl; intro k _
    simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rfl

end Aux368182

theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  have h0 : ∀ (i : Fin m) (j : Fin n), (1 + ∑ k, x i k * y j k) =
      ∑ o : Option (Fin d), o.elim 1 (fun k => x i k * y j k) := by
    intro i j; rw [Fintype.sum_option]; rfl
  calc (∏ i, ∏ j, (1 + ∑ k, x i k * y j k))
      = ∏ p : Fin m × Fin n, ∑ o : Option (Fin d),
          o.elim 1 (fun k => x p.1 k * y p.2 k) := by
        rw [Fintype.prod_prod_type]; simp only [h0]
    _ = ∑ c : Fin m × Fin n → Option (Fin d),
          ∏ p, (c p).elim 1 (fun k => x p.1 k * y p.2 k) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = ∑ c : Fin m × Fin n → Option (Fin d),
          (fun e : (Fin m × Fin d → ℕ) × (Fin n × Fin d → ℕ) =>
            (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk))
          (OMA.S_mo_368182.degrees c) := by
        apply Finset.sum_congr rfl; intro c _; exact Aux368182.term m n d x y c
    _ = _ := by
        have hs := Finset.sum_comp
          (s := (Finset.univ : Finset (Fin m × Fin n → Option (Fin d))))
          (fun e : (Fin m × Fin d → ℕ) × (Fin n × Fin d → ℕ) =>
            (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk))
          (OMA.S_mo_368182.degrees (m := m) (n := n) (d := d))
        rw [hs]
        apply Finset.sum_congr rfl; intro e _
        simp only [nsmul_eq_mul, mul_assoc]
