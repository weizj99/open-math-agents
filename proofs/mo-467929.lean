import OMAStatements.S_mo_467929

-- Problem: Structural description of a particular set motivated by graph reconstruction
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_467929.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo467929

open Finset OMA.S_mo_467929

/-- A finite subset of a group closed under left multiplication by a subgroup `H`
is a union of right cosets of `H`, so its size is a multiple of `|H|`. -/
theorem card_dvd_of_closed {G : Type*} [Group G] [DecidableEq G]
    (H : Subgroup G) (T S : Finset G) (hT : ∀ p, p ∈ T ↔ p ∈ H)
    (hS : ∀ q ∈ H, ∀ p ∈ S, q * p ∈ S) : T.card ∣ S.card := by
  classical
  let f : G → Quotient (QuotientGroup.rightRel H) := fun p => Quotient.mk _ p
  have hsum := Finset.card_eq_sum_card_image f S
  rw [hsum]
  apply Finset.dvd_sum
  intro b hb
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hb
  have hEq : S.filter (fun p => f p = f p0) = T.image (fun q => q * p0) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, hfp⟩
      obtain ⟨y, hy⟩ := Quotient.exact hfp
      refine ⟨(y : G), (hT _).mpr y.2, ?_⟩
      exact hy
    · rintro ⟨q, hq, rfl⟩
      have hqH : q ∈ H := (hT q).mp hq
      refine ⟨hS q hqH p0 hp0, ?_⟩
      apply Quotient.sound
      exact ⟨⟨q, hqH⟩, rfl⟩
  rw [hEq, Finset.card_image_of_injective _ (mul_left_injective p0)]

/-- The automorphism group of the `i`-th relation. -/
def autGroup {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n) :
    Subgroup (Lab n) where
  carrier := {p | ∀ x y, A i (p x) (p y) = A i x y}
  mul_mem' := by
    intro a b ha hb x y
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [ha, hb]
  one_mem' := by
    intro x y
    simp
  inv_mem' := by
    intro a ha x y
    have h := ha (a⁻¹ x) (a⁻¹ y)
    have e1 : a (a⁻¹ x) = x := Equiv.apply_symm_apply a x
    have e2 : a (a⁻¹ y) = y := Equiv.apply_symm_apply a y
    rw [e1, e2] at h
    exact h.symm

theorem automs_dvd_matchCard {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool)
    (i : Vertex n) (t : EdgePos n → Mask n) : automs A i ∣ matchCard A i t := by
  unfold automs matchCard
  apply card_dvd_of_closed (autGroup A i)
  · intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  · intro q hq p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro e
    rw [hp e]
    have hq' : ∀ x y, A i (q x) (q y) = A i x y := hq
    simp only [entry, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hq']

theorem column_eq {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool)
    (t : EdgePos n → Mask n)
    (p : ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)})
    (e : EdgePos n) : column A (fun i => (p i).1) e = (t e).val := by
  ext i
  simp only [column, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((p i).2 e).symm

def fwd {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) (u : Coherent A) : Fiberwise A :=
  ⟨fun e => ⟨column A u.1 e, u.2 e⟩, fun i => ⟨u.1 i, fun e => by
    simp only [column, Finset.mem_filter, Finset.mem_univ, true_and]⟩⟩

def bwd {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) (x : Fiberwise A) : Coherent A :=
  ⟨fun i => (x.2 i).1, fun e => by
    rw [column_eq A x.1 x.2 e]
    exact (x.1 e).2⟩

theorem bwd_injective {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) :
    Function.Injective (bwd A) := by
  rintro ⟨t, p⟩ ⟨t', p'⟩ h
  have hv : (fun i => (p i).1) = (fun i => (p' i).1) := congrArg Subtype.val h
  have ht : t = t' := by
    funext e
    apply Subtype.ext
    rw [← column_eq A t p e, ← column_eq A t' p' e, hv]
  subst ht
  have hp : p = p' := by
    funext i
    apply Subtype.ext
    exact congrFun hv i
  rw [hp]

def theEquiv {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) : Coherent A ≃ Fiberwise A where
  toFun := fwd A
  invFun := bwd A
  left_inv := fun _ => rfl
  right_inv := fun _ => bwd_injective A rfl

theorem count_eq {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) :
    countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
  have h1 : countCoherent A = Fintype.card (Coherent A) := by
    unfold countCoherent
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr (theEquiv A), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  unfold matchCard
  rw [Fintype.card_subtype]

end Mo467929

theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  refine ⟨⟨Mo467929.theEquiv A⟩, Mo467929.count_eq A, ?_⟩
  rw [Mo467929.count_eq A]
  apply Finset.dvd_sum
  intro t _
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact Mo467929.automs_dvd_matchCard A i t
