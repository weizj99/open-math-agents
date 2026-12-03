import OMAStatements.S_arxiv_1809_07191

-- Problem: Characterizations of Cancellable Groups
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_1809_07191.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace LTS1809

open OMA.S_arxiv_1809_07191

/-- The ring of rational multipliers preserving `G`. -/
def multRing (G : AddSubgroup ℚ) : Subring ℚ where
  carrier := {q | ∀ x ∈ G, q * x ∈ G}
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_assoc]
    exact ha _ (hb _ hx)
  one_mem' := by
    intro x hx
    rw [one_mul]
    exact hx
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact G.add_mem (ha _ hx) (hb _ hx)
  zero_mem' := by
    intro x _
    rw [zero_mul]
    exact G.zero_mem
  neg_mem' := by
    intro a ha x hx
    rw [neg_mul]
    exact G.neg_mem (ha _ hx)

theorem closure_le_mult (G : AddSubgroup ℚ) :
    Subring.closure (invertedPrimes G) ≤ multRing G := by
  rw [Subring.closure_le]
  rintro r ⟨p, _, rfl, h⟩ x hx
  have := h x hx 1
  rw [pow_one, div_eq_inv_mul] at this
  exact this

theorem inv_nat_mem (R : Subring ℚ) (b : ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ b → ((p : ℚ))⁻¹ ∈ R) → ((b : ℚ))⁻¹ ∈ R := by
  induction b using Nat.recOnMul with
  | zero => intro _; simp
  | one => intro _; simp
  | prime p hp => intro h; exact h p hp dvd_rfl
  | mul a b iha ihb =>
    intro h
    have h1 := iha (fun p hp hd => h p hp (hd.mul_right b))
    have h2 := ihb (fun p hp hd => h p hp (hd.mul_left a))
    have : (((a * b : ℕ) : ℚ))⁻¹ = (a : ℚ)⁻¹ * (b : ℚ)⁻¹ := by
      push_cast
      rw [mul_inv]
    rw [this]
    exact R.mul_mem h1 h2

theorem mult_mem_closure (G : AddSubgroup ℚ) (q : ℚ)
    (hq : ∀ x ∈ G, q * x ∈ G) : q ∈ Subring.closure (invertedPrimes G) := by
  have hpow : ∀ n : ℕ, ∀ x ∈ G, q ^ n * x ∈ G := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      have : q ^ (n + 1) * x = q * (q ^ n * x) := by ring
      rw [this]
      exact hq _ (ih x hx)
  have hb : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hqe : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  -- x / den^n ∈ G
  have hden : ∀ n : ℕ, ∀ x ∈ G, x / (q.den : ℚ) ^ n ∈ G := by
    intro n x hx
    have hcop : IsCoprime (q.num ^ n) ((q.den : ℤ) ^ n) :=
      (Rat.isCoprime_num_den q).pow
    obtain ⟨u, v, huv⟩ := hcop
    have hc : (u : ℚ) * (q.num : ℚ) ^ n + (v : ℚ) * (q.den : ℚ) ^ n = 1 := by
      exact_mod_cast huv
    have e : x / (q.den : ℚ) ^ n = u • (q ^ n * x) + v • x := by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      calc x / (q.den : ℚ) ^ n
          = ((u : ℚ) * (q.num : ℚ) ^ n + (v : ℚ) * (q.den : ℚ) ^ n) * x / (q.den : ℚ) ^ n := by
            rw [hc, one_mul]
        _ = (u : ℚ) * (((q.num : ℚ) / (q.den : ℚ)) ^ n * x) + (v : ℚ) * x := by
            rw [div_pow]
            field_simp
        _ = (u : ℚ) * (q ^ n * x) + (v : ℚ) * x := by rw [← hqe]
    rw [e]
    exact G.add_mem (G.zsmul_mem (hpow n x hx) u) (G.zsmul_mem hx v)
  have hinv : ((q.den : ℚ))⁻¹ ∈ Subring.closure (invertedPrimes G) := by
    apply inv_nat_mem
    intro p hp hd
    apply Subring.subset_closure
    refine ⟨p, hp, rfl, ?_⟩
    intro x hx n
    obtain ⟨c, hc⟩ := hd
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hc0 : (c : ℚ) ≠ 0 := by
      intro h0
      apply hb
      rw [hc]
      push_cast
      rw [h0, mul_zero]
    have e : x / (p : ℚ) ^ n = (c ^ n) • (x / (q.den : ℚ) ^ n) := by
      rw [nsmul_eq_mul, hc]
      push_cast
      rw [mul_pow]
      field_simp
    rw [e]
    exact G.nsmul_mem (hden n x hx) _
  have : q = (q.num : ℚ) * ((q.den : ℚ))⁻¹ := by
    rw [← div_eq_mul_inv]
    exact hqe
  rw [this]
  exact Subring.mul_mem _ (intCast_mem _ _) hinv

/-- Multiplication action of the closure on `G`. -/
def mulHom (G : AddSubgroup ℚ) :
    Subring.closure (invertedPrimes G) →+* AddMonoid.End G where
  toFun r := AddMonoidHom.mk'
    (fun x => ⟨r.1 * x.1, closure_le_mult G r.2 x.1 x.2⟩)
    (by intro x y; apply Subtype.ext; simp [mul_add])
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact one_mul x.1
  map_mul' := by
    intro r s
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact mul_assoc r.1 s.1 x.1
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact zero_mul x.1
  map_add' := by
    intro r s
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact add_mul r.1 s.1 x.1

theorem mulHom_apply (G : AddSubgroup ℚ) (r : Subring.closure (invertedPrimes G))
    (x : G) : ((mulHom G r x : G) : ℚ) = r.1 * x.1 := rfl

theorem end_eq_mul (G : AddSubgroup ℚ) (h1 : (1 : ℚ) ∈ G) (φ : AddMonoid.End G)
    (x : G) : ((φ x : G) : ℚ) = ((φ ⟨1, h1⟩ : G) : ℚ) * x.1 := by
  have hd : (x.1.den : ℚ) ≠ 0 := by exact_mod_cast x.1.den_nz
  have e : (x.1.den : ℤ) • x = x.1.num • (⟨1, h1⟩ : G) := by
    apply Subtype.ext
    push_cast
    simp only [zsmul_eq_mul, mul_one]
    have := Rat.mul_den_eq_num x.1
    rw [mul_comm]
    exact_mod_cast this
  have e2 := congrArg (fun y => ((φ y : G) : ℚ)) e
  simp only [map_zsmul] at e2
  push_cast at e2
  simp only [zsmul_eq_mul] at e2
  have hx : x.1 = (x.1.num : ℚ) / (x.1.den : ℚ) := (Rat.num_div_den x.1).symm
  have e3 : ((φ x : G) : ℚ) = (x.1.num : ℚ) * ((φ ⟨1, h1⟩ : G) : ℚ) / (x.1.den : ℚ) := by
    rw [eq_div_iff hd, mul_comm]
    exact_mod_cast e2
  rw [e3]
  conv_rhs => rw [hx]
  ring

end LTS1809

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := by
  intro G h1
  refine ⟨RingEquiv.ofBijective (LTS1809.mulHom G) ⟨?_, ?_⟩⟩
  · intro r s h
    have h2 : r.1 * 1 = s.1 * 1 :=
      congrArg (fun f : AddMonoid.End G => ((f ⟨1, h1⟩ : G) : ℚ)) h
    rw [mul_one, mul_one] at h2
    exact Subtype.ext h2
  · intro φ
    have hq : ((φ ⟨1, h1⟩ : G) : ℚ) ∈ Subring.closure (OMA.S_arxiv_1809_07191.invertedPrimes G) := by
      apply LTS1809.mult_mem_closure
      intro x hx
      have := LTS1809.end_eq_mul G h1 φ ⟨x, hx⟩
      rw [← this]
      exact (φ ⟨x, hx⟩).2
    refine ⟨⟨_, hq⟩, ?_⟩
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    exact (LTS1809.end_eq_mul G h1 φ x).symm
