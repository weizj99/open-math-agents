import OMAStatements.S_mo_11118

-- Problem: mo-11118
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_11118.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO11118

open Finset OMA.S_mo_11118
open scoped BigOperators

def edges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

theorem edges_card (n : ℕ) : (edges n).card = n.choose 2 := by
  classical
  simpa [edges, Fintype.card_subtype] using (Sym2.card_subtype_not_diag (α := Fin n))

theorem edges_card_le (n : ℕ) : (edges n).card ≤ n ^ 2 := by
  rw [edges_card, Nat.choose_two_right]
  exact (Nat.div_le_self _ _).trans (by have := Nat.sub_le n 1; nlinarith)

theorem le_edges_card (m : ℕ) : m ≤ (edges (3*m)).card := by
  rw [edges_card, Nat.choose_two_right]
  cases m with
  | zero => simp
  | succ m =>
    have h : 3*(m+1)-1 = 3*m+2 := by omega
    rw [h]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith

private noncomputable def bern {α : Type*} (p : ℝ) (s : Finset α)
    (f : Finset α → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, p^t.card * (1-p)^(s.card-t.card) * f t

private theorem bern_insert {α : Type*} [DecidableEq α] (p : ℝ) {a : α}
    {s : Finset α} (ha : a ∉ s) (f : Finset α → ℝ) :
    bern p (insert a s) f =
      (1-p)*bern p s f + p*bern p s (fun t => f (insert a t)) := by
  unfold bern
  rw [Finset.sum_powerset_insert ha]
  simp only [Finset.card_insert_of_notMem ha, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro t ht
  · have hc := Finset.card_le_card (Finset.mem_powerset.mp ht)
    rw [show s.card+1-t.card = (s.card-t.card)+1 by omega, pow_succ]
    ring
  · have hat : a ∉ t := fun ha' => ha (Finset.mem_powerset.mp ht ha')
    rw [Finset.card_insert_of_notMem hat, Nat.add_sub_add_right, pow_succ]
    ring

private theorem bern_one {α : Type*} (p : ℝ) (s : Finset α) :
    bern p s (fun _ => 1) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bern]
  | insert a s ha ih => rw [bern_insert p ha]; simp [ih]

private theorem bern_mono {α : Type*} {p : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ 1-p)
    {s : Finset α} {f g : Finset α → ℝ} (h : ∀ t, f t ≤ g t) :
    bern p s f ≤ bern p s g := by
  apply Finset.sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (h t) (by positivity)

private theorem bern_zero {α : Type*} (p : ℝ) (s : Finset α) :
    bern p s (fun _ => 0) = 0 := by simp [bern]

private theorem bern_three {α : Type*} [DecidableEq α] {p : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ 1-p) {s : Finset α} {a b c : α}
    (ha : a ∉ insert b (insert c s)) (hb : b ∉ insert c s) (hc : c ∉ s)
    (f : Finset α → ℝ) (hf : Antitone f)
    (hz : ∀ t, f (insert a (insert b (insert c t))) = 0) :
    bern p (insert a (insert b (insert c s))) f ≤ (1-p^3)*bern p s f := by
  let B := bern p s f
  have he : (fun t => f (insert a (insert b (insert c t)))) = (fun _ => 0) := funext hz
  calc
    _ ≤ (1-p)*((1-p)*((1-p)*B+p*B)+p*((1-p)*B+p*B)) +
        p*((1-p)*((1-p)*B+p*B)+p*((1-p)*B+p*0)) := by
      simp only [bern_insert p ha, bern_insert p hb, bern_insert p hc, he, bern_zero]
      dsimp only [B]
      gcongr <;> apply bern_mono hp hq <;> intro t <;> apply hf <;> intro x hx <;> simp [hx]
    _ = _ := by dsimp [B]; ring

private def vertex {m : ℕ} (i : Fin m) (a : Fin 3) : Fin (3*m) :=
  ⟨3*i.val+a.val, by have := i.isLt; have := a.isLt; omega⟩

private theorem vertex_eq {m : ℕ} {i j : Fin m} {a b : Fin 3} :
    vertex i a = vertex j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have hh := congrArg Fin.val h
    change 3*i.val+a.val = 3*j.val+b.val at hh
    have := a.isLt
    have := b.isLt
    constructor <;> apply Fin.ext <;> omega
  · rintro ⟨rfl,rfl⟩; rfl

private def eA {m : ℕ} (i : Fin m) := s(vertex i 0, vertex i 1)
private def eB {m : ℕ} (i : Fin m) := s(vertex i 0, vertex i 2)
private def eC {m : ℕ} (i : Fin m) := s(vertex i 1, vertex i 2)
private def tri {m : ℕ} (i : Fin m) : Finset (Sym2 (Fin (3*m))) := {eA i, eB i, eC i}

private theorem tri_inside {m : ℕ} (i : Fin m) : tri i ⊆ edges (3*m) := by
  intro x hx
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp [edges, eA, eB, eC, Sym2.mk_isDiag_iff, vertex_eq]

private theorem tri_sep {m : ℕ} {i j : Fin m} (h : i ≠ j) : Disjoint (tri i) (tri j) := by
  apply Finset.disjoint_left.mpr
  intro x hx
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> simp [eA, eB, eC, vertex_eq, h]

private theorem tri_clique {m : ℕ} {i : Fin m} {t : Finset (Sym2 (Fin (3*m)))}
    (ht : tri i ⊆ t) : HasClique 3 t := by
  refine ⟨{vertex i 0,vertex i 1,vertex i 2}, ?_, ?_⟩
  · simp [vertex_eq]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro u (rfl | rfl | rfl) v (rfl | rfl | rfl) h <;> first
      | exact (h rfl).elim
      | apply ht; simp [tri, eA, eB, eC, vertex_eq]

private noncomputable def bad {n : ℕ} (t : Finset (Sym2 (Fin n))) : ℝ := by
  classical
  exact if HasClique 3 t then 0 else 1

private theorem bad_anti (n : ℕ) : Antitone (@bad n) := by
  classical
  intro s t hst
  have hh : HasClique 3 s → HasClique 3 t := by
    rintro ⟨v,hv,h⟩
    exact ⟨v,hv,fun a ha b hb hab => hst (h a ha b hb hab)⟩
  unfold bad
  split_ifs <;> norm_num
  tauto

private theorem bern_bound {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ 1-p)
    (J : Finset (Fin m)) (s : Finset (Sym2 (Fin (3*m))))
    (hs : ∀ i ∈ J, tri i ⊆ s) : bern p s bad ≤ (1-p^3)^J.card := by
  classical
  induction J using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    rw [← bern_one p s]
    exact bern_mono hp hq fun t => by unfold bad; split_ifs <;> norm_num
  | insert i J hi ih =>
    let t := s \ tri i
    have his := hs i (Finset.mem_insert_self _ _)
    have hcover : insert (eA i) (insert (eB i) (insert (eC i) t)) = s := by
      have hu : tri i ∪ t = s := Finset.union_sdiff_of_subset his
      simpa only [tri, Finset.insert_union, Finset.singleton_union] using hu
    have ha : eA i ∉ insert (eB i) (insert (eC i) t) := by
      simp [t, tri, eA, eB, eC, vertex_eq]
    have hb : eB i ∉ insert (eC i) t := by
      simp [t, tri, eA, eB, eC, vertex_eq]
    have hc : eC i ∉ t := by simp [t, tri]
    have hh : ∀ j ∈ J, tri j ⊆ t := by
      intro j hj x hx
      refine Finset.mem_sdiff.mpr ⟨hs j (Finset.mem_insert_of_mem hj) hx, ?_⟩
      exact fun he => Finset.disjoint_left.mp (tri_sep (i := j) (j := i)
        (fun hj' => hi (hj' ▸ hj))) hx he
    have hz : ∀ E, bad (insert (eA i) (insert (eB i) (insert (eC i) E))) = 0 := by
      intro E
      have h := tri_clique (i := i) (t := insert (eA i) (insert (eB i) (insert (eC i) E)))
          (by simp [tri])
      simp [bad,h]
    have hpos : 0 ≤ 1-p^3 := by
      have h1 : p ≤ 1 := by linarith
      have := pow_le_pow_left₀ hp h1 3
      norm_num at this
      linarith
    calc
      _ = bern p (insert (eA i) (insert (eB i) (insert (eC i) t))) bad := by rw [hcover]
      _ ≤ (1-p^3)*bern p t bad := bern_three hp hq ha hb hc bad (bad_anti _) hz
      _ ≤ (1-p^3)*(1-p^3)^J.card := mul_le_mul_of_nonneg_left (ih t hh) hpos
      _ = _ := by rw [Finset.card_insert_of_notMem hi, pow_succ (1-p^3), mul_comm]


theorem cliqueFree_bound (m M : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hM : M ≤ (edges (3*m)).card) :
    (1 - cliqueProb (3*m) 3 M) * (((edges (3*m)).card.choose M : ℕ) : ℝ) *
      p^M * (1-p)^((edges (3*m)).card-M) ≤ (1-p^3)^m := by
  classical
  let s := edges (3*m)
  let H := s.powersetCard M
  let K := H.filter (fun E => ¬ HasClique 3 E)
  have hcard : H.card = s.card.choose M := Finset.card_powersetCard _ _
  have hpos : (H.card : ℝ) ≠ 0 := by
    exact_mod_cast (hcard ▸ (Nat.choose_pos hM).ne')
  have heq : (((H.filter (HasClique 3)).card : ℕ) : ℝ) + (K.card : ℝ) = (H.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := H) (p := HasClique 3))
  have hk : (1-cliqueProb (3*m) 3 M) * ((s.card.choose M : ℕ) : ℝ) = (K.card : ℝ) := by
    change (1-((H.filter (HasClique 3)).card : ℝ)/(H.card : ℝ)) * _ = _
    rw [← hcard, sub_mul, one_mul, div_mul_cancel₀ _ hpos]
    linarith
  have hq : 0 ≤ 1-p := by linarith
  calc
    _ = (K.card : ℝ)*(p^M*(1-p)^(s.card-M)) := by rw [← mul_assoc, hk]
    _ = ∑ t ∈ K, p^M*(1-p)^(s.card-M) := by simp
    _ = ∑ t ∈ K, p^t.card*(1-p)^(s.card-t.card)*bad t := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨htH, hbad⟩ := Finset.mem_filter.mp (show t ∈ H.filter _ from ht)
      have := (Finset.mem_powersetCard.mp htH).2
      simp [this,bad,hbad]
    _ ≤ bern p s bad := by
      unfold bern
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
      · intro t _ _
        unfold bad
        split_ifs <;> positivity
    _ ≤ _ := by
      simpa using bern_bound hp.le hq (Finset.univ : Finset (Fin m)) s (fun i _ => tri_inside i)

end MO11118

open Finset Filter
open OMA.S_mo_11118

namespace MO11118

private def term (N b i : ℕ) := N.choose i * b ^ (N-i)

private lemma term_step {N b i : ℕ} (hi : i < N) :
    term N b (i+1) * ((i+1)*b) = term N b i * (N-i) := by
  have he : N-i = (N-(i+1))+1 := by omega
  unfold term
  conv_rhs => enter [1,2,2]; rw [he]
  rw [pow_succ]
  calc
    _ = (N.choose (i+1) * (i+1)) * (b^(N-(i+1))*b) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

private lemma term_mode {N b : ℕ} (hb : 0 < b) :
    let M := (N+1)/(b+1)
    ∀ i ≤ N, term N b i ≤ term N b M := by
  intro M
  have hMN : M ≤ N := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b+1)).2
    nlinarith
  have rise (i : ℕ) (hi : i < M) : term N b i ≤ term N b (i+1) := by
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < b+1)).1 (show i+1 ≤ (N+1)/(b+1) from hi)
    have hN : i < N := by omega
    have hsub := Nat.sub_add_cancel hN.le
    have hc : (i+1)*b ≤ N-i := by nlinarith
    apply le_of_mul_le_mul_right (a := (i+1)*b) _ (by positivity)
    rw [term_step hN]
    exact Nat.mul_le_mul_left _ hc
  have fall (i : ℕ) (hi : M ≤ i) (hN : i < N) : term N b (i+1) ≤ term N b i := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < b+1)).1 (show (N+1)/(b+1) < i+1 from by omega)
    have hsub := Nat.sub_add_cancel hN.le
    have hc : N-i ≤ (i+1)*b := by nlinarith
    apply le_of_mul_le_mul_right (a := (i+1)*b) _ (by positivity)
    rw [term_step hN]
    exact Nat.mul_le_mul_left _ hc
  have up (j : ℕ) : j ≤ M → ∀ i ≤ j, term N b i ≤ term N b j := by
    induction j with
    | zero =>
      intro _ i hi
      rw [Nat.eq_zero_of_le_zero hi]
    | succ j ih =>
      intro hj i hi
      obtain hj' | rfl := Nat.lt_or_eq_of_le hi
      · exact (ih (by omega) i (by omega)).trans (rise j hj)
      · rfl
  intro i hi
  by_cases h : i ≤ M
  · exact up M le_rfl i h
  · have down (j : ℕ) : M ≤ j → j ≤ N → term N b j ≤ term N b M := by
      induction j with
      | zero =>
        intro hj _
        rw [Nat.eq_zero_of_le_zero hj]
      | succ j ih =>
        intro hj hN
        obtain hj' | he := Nat.lt_or_eq_of_le hj
        · exact (fall j (by omega) (by omega)).trans (ih (by omega) (by omega))
        · rw [he]
    exact down i (by omega) hi

lemma mass_at_mode {N b : ℕ} (hb : 0 < b) :
    let M := (N+1)/(b+1)
    let p : ℝ := 1/(b+1 : ℝ)
    1 ≤ ((N:ℝ)+1) * ((N.choose M : ℕ) : ℝ) * p^M * (1-p)^(N-M) := by
  intro M p
  have hb' : (0:ℝ) < b+1 := by positivity
  have hm : M ≤ N := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b+1)).2
    nlinarith
  have total : (b+1)^N = ∑ i ∈ range (N+1), term N b i := by
    simpa [term, Nat.add_comm b 1, mul_comm] using (add_pow (1:ℕ) b N)
  have hn : (b+1)^N ≤ (N+1)*term N b M := by
    rw [total]
    calc
      _ ≤ ∑ _i ∈ range (N+1), term N b M := sum_le_sum fun i hi => term_mode hb i (by simpa using mem_range.mp hi)
      _ = _ := by simp
  have hr : ((b:ℝ)+1)^N ≤ ((N:ℝ)+1) * (N.choose M : ℝ) * (b:ℝ)^(N-M) := by
    unfold term at hn
    exact_mod_cast (show (b+1)^N ≤ (N+1)*N.choose M*b^(N-M) by simpa [mul_assoc] using hn)
  have hq : 1-p = (b:ℝ)/(b+1) := by dsimp [p]; field_simp; ring
  rw [hq]
  dsimp [p]
  rw [div_pow, div_pow, one_pow]
  calc
    1 ≤ (((N:ℝ)+1) * (N.choose M:ℝ) * (b:ℝ)^(N-M)) / ((b:ℝ)+1)^N :=
      (one_le_div (by positivity)).2 hr
    _ = _ := by
      conv_lhs => enter [2,2]; rw [← Nat.add_sub_of_le hm]
      rw [pow_add]
      ring

lemma tail_blocks {q t m : ℕ} (hq : 2 ≤ q) (hm : q^3*t ≤ m) :
    (1-(1/(q:ℝ))^3)^m ≤ (1/2:ℝ)^t := by
  let x : ℝ := (1/(q:ℝ))^3
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    exact (div_le_one (by linarith)).2 hqr
  have hp : (1-x)*(1+x) ≤ 1 := by nlinarith [sq_nonneg x]
  have hpow := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ 1-x) (by linarith : 0 ≤ 1+x)) hp (q^3)
  rw [mul_pow,one_pow] at hpow
  have hbern := one_add_mul_le_pow (by linarith : -2 ≤ x) (q^3)
  have hcancel : (q^3 : ℕ) * x = (1:ℝ) := by
    change ((q^3:ℕ):ℝ) * (1/(q:ℝ))^3 = 1
    push_cast
    field_simp
  rw [hcancel] at hbern
  have hbase : (1-x)^(q^3) ≤ 1/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith : 0 ≤ 1-x) (q^3))]
  calc
    (1-x)^m ≤ (1-x)^(q^3*t) := pow_le_pow_of_le_one (by linarith) (by linarith) hm
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hbase t

lemma prob_le_one (n k j : ℕ) : cliqueProb n k j ≤ 1 := by
  classical
  unfold cliqueProb
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast Finset.card_filter_le _ _

end MO11118

namespace MO11118

open OMA.S_mo_11118 Filter Topology

lemma impossible_gain (d n₀ : ℕ)
    (gain : ∀ n M : ℕ, n₀ ≤ n → 6 ≤ M → (M:ℝ) ≤ (n:ℝ)^(9/5:ℝ) →
      1/(n:ℝ)^d ≤ cliqueProb n 3 (M+1) - cliqueProb n 3 M)
    (edgeCount : ℕ → ℕ)
    (edgeLow : ∀ m, m ≤ edgeCount (3*m))
    (edgeHigh : ∀ n, edgeCount n ≤ n^2)
    (countBound : ∀ (m M : ℕ) (p : ℝ), 0 < p → p < 1 → M ≤ edgeCount (3*m) →
      (1-cliqueProb (3*m) 3 M) * ((edgeCount (3*m)).choose M : ℝ) *
        p^M * (1-p)^(edgeCount (3*m)-M) ≤ (1-p^3)^m) : False := by
  let K := 5*(d+2)
  let C : ℝ := 2*3^K
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one K (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).const_mul C
  have hev : ∀ᶠ t : ℕ in atTop, C*((t:ℝ)^K*(1/2:ℝ)^t) < 1 := by
    exact hlim.eventually_lt_const (by simp)
  obtain ⟨t, hsmall, ht⟩ := (hev.and (eventually_ge_atTop (max 2 n₀))).exists
  have ht2 : 2 ≤ t := (le_max_left ..).trans ht
  have ht0 : n₀ ≤ t := (le_max_right ..).trans ht
  let q := 3*t
  let m := 81*t^5
  let n := 3*m
  let N := edgeCount n
  let b := q-1
  let M := (N+1)/q
  let p : ℝ := 1/(q:ℝ)
  have hn : n = q^5 := by dsimp [n,m,q]; ring
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hbq : b+1 = q := by dsimp [b]; omega
  have hqR : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by dsimp [p]; exact (div_lt_one (by linarith)).2 hqR
  have ht5 : t ≤ t^5 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 5))
  have ht45 : t^4 ≤ t^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmt : q^3*t ≤ m := by
    calc
      (3*t)^3*t = 27*t^4 := by ring
      _ ≤ 81*t^5 := Nat.mul_le_mul (by decide) ht45
  have hN0 : m ≤ N := edgeLow m
  have hN2 : N ≤ n^2 := edgeHigh n
  have hn₀ : n₀ ≤ n := by dsimp [n,m]; omega
  have h6 : 6 ≤ M := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
    calc
      6*q = 18*t := by dsimp [q]; ring
      _ ≤ m := Nat.mul_le_mul (by decide) ht5
      _ ≤ N+1 := by omega
  have hMN : M ≤ N := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).2
    nlinarith only [Nat.mul_le_mul_left (N+1) hq]
  have hcap : M ≤ q^9 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).2
    rw [hn] at hN2
    nlinarith only [hN2, hq]
  have hexp : (q:ℝ)^9 = (n:ℝ)^(9/5:ℝ) := by
    rw [hn, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hMcap : (M:ℝ) ≤ (n:ℝ)^(9/5:ℝ) := by
    rw [← hexp]
    exact_mod_cast hcap
  have hgain := gain n M hn₀ h6 hMcap
  have hprob := prob_le_one n 3 (M+1)
  have hnpos : 0 < n := by omega
  have hden : 0 < (n:ℝ)^d := by positivity
  have hgap : 1 ≤ (1-cliqueProb n 3 M)*(n:ℝ)^d := by
    apply (div_le_iff₀ hden).1
    linarith
  have hbin := mass_at_mode (N:=N) hb
  dsimp only at hbin
  have hbR : (b:ℝ)+1 = q := by exact_mod_cast hbq
  rw [hbq,hbR] at hbin
  change 1 ≤ ((N:ℝ)+1) * (N.choose M:ℝ) * p^M * (1-p)^(N-M) at hbin
  have hcount := countBound m M p hp hp1 hMN
  change (1-cliqueProb n 3 M) * (N.choose M:ℝ) * p^M * (1-p)^(N-M) ≤ (1-p^3)^m at hcount
  have htail := tail_blocks hq hmt
  change (1-p^3)^m ≤ (1/2:ℝ)^t at htail
  have hmain : 1 ≤ (n:ℝ)^d*((N:ℝ)+1)*(1/2:ℝ)^t := by
    calc
      1 = 1*1 := by ring
      _ ≤ ((1-cliqueProb n 3 M)*(n:ℝ)^d) * (((N:ℝ)+1) * (N.choose M:ℝ) * p^M * (1-p)^(N-M)) :=
        mul_le_mul hgap hbin (by norm_num) (by linarith)
      _ = (n:ℝ)^d*((N:ℝ)+1)*((1-cliqueProb n 3 M)*(N.choose M:ℝ)*p^M*(1-p)^(N-M)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcount.trans htail) (by positivity)
  have hn2R : (N:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hN2
  have hn1R : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hnpos)
  have hcoef : (n:ℝ)^d*((N:ℝ)+1) ≤ C*(t:ℝ)^K := by
    calc
      _ ≤ (n:ℝ)^d*(2*(n:ℝ)^2) := by gcongr; nlinarith [sq_nonneg ((n:ℝ)-1)]
      _ = 2*(n:ℝ)^(d+2) := by rw [pow_add]; ring
      _ = _ := by
        dsimp [C,K]
        rw [hn, Nat.cast_pow, ← pow_mul]
        simp only [q, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
        ring
  have hend := hmain.trans (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (1/2:ℝ)^t))
  rw [mul_assoc] at hend
  exact (not_lt_of_ge hend) hsmall

end MO11118

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_11118.main) := by
  intro h
  obtain ⟨d,n₀,hgain⟩ := h 3 (by decide) (9/5) (by norm_num) (by norm_num)
  exact MO11118.impossible_gain d n₀ hgain (fun n => (MO11118.edges n).card)
    MO11118.le_edges_card MO11118.edges_card_le MO11118.cliqueFree_bound
