import OMAStatements.S_oeis_a129112

-- Problem: oeis-a129112
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a129112.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.NumberTheory.Bertrand

namespace A129112

open Finset Filter
open OMA.S_oeis_a129112

def width (n : ℕ) := (Nat.digits 10 n).length
def decimal (n : ℕ) := (Nat.digits 10 n).reverse
def selected (B : ℕ) := (range (B+1)).filter IsSemiprime
def stream (B : ℕ) := (((List.range (B+1)).filter
  (fun s => decide (IsSemiprime s))).flatMap decimal)
def volume (B : ℕ) := (stream B).length

theorem selected_mem {B s : ℕ} : s ∈ selected B ↔ s ≤ B ∧ IsSemiprime s := by
  simp [selected]

theorem stream_succ (B : ℕ) : stream (B+1) = stream B ++
    (if IsSemiprime (B+1) then decimal (B+1) else []) := by
  unfold stream
  rw [List.range_succ]
  by_cases h : IsSemiprime (B+1) <;> simp [h]

theorem stream_extends {B C : ℕ} (h : B ≤ C) : ∃ t, stream C = stream B ++ t := by
  induction C, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ C h ih =>
    obtain ⟨t, ht⟩ := ih
    rw [stream_succ, ht, List.append_assoc]
    exact ⟨_, rfl⟩

theorem volume_mono : Monotone volume := by
  intro B C h
  obtain ⟨t, ht⟩ := stream_extends h
  simp [volume, ht]

theorem volume_sum (B : ℕ) : volume B = ∑ n ∈ selected B, width n := by
  induction B with
  | zero =>
    have hz : ¬ IsSemiprime 0 := by simp [IsSemiprime]
    simp [volume, stream, selected, Finset.sum_filter, hz]
  | succ B ih =>
    change (stream (B+1)).length = _
    rw [stream_succ, List.length_append, ← volume, ih]
    simp only [selected, Finset.sum_filter, Finset.sum_range_succ]
    by_cases h : IsSemiprime (B+1) <;> simp [h, decimal, width, add_comm]

theorem twice_prime {p : ℕ} (hp : p.Prime) : IsSemiprime (2*p) := by
  simpa [IsSemiprime, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime Nat.prime_two]
    using (Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0) hp.ne_zero).length_eq

theorem width_pos {s : ℕ} (hs : IsSemiprime s) : 0 < width s := by
  apply (Nat.lt_digits_length_iff (by decide : 1 < 10) s).2
  simp only [pow_zero]
  by_contra! h
  have : s = 0 := by omega
  simp [this, IsSemiprime] at hs

theorem selected_le_volume (B : ℕ) : (selected B).card ≤ volume B := by
  rw [volume_sum]
  simpa only [sum_const, smul_eq_mul, mul_one] using
    (sum_le_sum (s := selected B) (f := fun _ => 1) (g := width) fun s hs => width_pos (selected_mem.mp hs).2)

theorem selected_pow (i : ℕ) : i+1 ≤ (selected (2^(i+2))).card := by
  induction i with
  | zero =>
    have h := twice_prime Nat.prime_two
    apply Finset.card_pos.mpr
    exact ⟨4, selected_mem.mpr ⟨by decide,h⟩⟩
  | succ i ih =>
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(i+1)) (by positivity)
    have h₁ : 2^(i+2) < 2*p := by rw [pow_succ]; omega
    have h₂ : 2*p ≤ 2^(i+1+2) := by
      change 2*p ≤ 2^((i+1)+1+1)
      rw [pow_succ, pow_succ (2:ℕ) (i+1)]
      omega
    have hsub : selected (2^(i+2)) ⊂ selected (2^(i+1+2)) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun n hn => selected_mem.mpr ⟨by have := (selected_mem.mp hn).1; omega,
        (selected_mem.mp hn).2⟩, ?_⟩
      intro eqs
      have hm := (selected_mem (B := 2^(i+1+2))).mpr ⟨h₂,twice_prime hp⟩
      rw [← eqs] at hm
      have := (selected_mem.mp hm).1
      omega
    have := Finset.card_lt_card hsub
    omega

theorem getD_left {u : List ℕ} (v : List ℕ) {i : ℕ} (hi : i < u.length) :
    (u++v).getD i 0 = u.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi]

theorem getD_right (u v : List ℕ) (i : ℕ) :
    (u++v).getD (u.length+i) 0 = v.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

theorem digit_stream {B i : ℕ} (hi : i < volume B) :
    digit i = (stream B).getD i 0 := by
  change (stream (2^(i+2))).getD i 0 = _
  rcases le_total B (2^(i+2)) with h | h
  · obtain ⟨t,ht⟩ := stream_extends h
    rw [ht]
    exact getD_left t hi
  · obtain ⟨t,ht⟩ := stream_extends h
    rw [ht]
    exact (getD_left t ((selected_pow i).trans (selected_le_volume _))).symm

def hit {k : ℕ} (w : Fin k → Fin 10) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if ∀ j, f (i+j.val) = (w j).val then 1 else 0

def inside {k : ℕ} (w : Fin k → Fin 10) (s : List ℕ) : ℕ :=
  ∑ i ∈ range (s.length+1-k), hit w (fun z => s.getD z 0) i

theorem hit_congr {k : ℕ} (w : Fin k → Fin 10) {f g : ℕ → ℕ} {a b : ℕ}
    (h : ∀ j : Fin k, f (a+j.val) = g (b+j.val)) : hit w f a = hit w g b := by
  simp only [hit, h]

theorem hit_le {k : ℕ} (w : Fin k → Fin 10) (f : ℕ → ℕ) (i : ℕ) : hit w f i ≤ 1 := by
  unfold hit
  split <;> omega

theorem split_count (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 1) {a b : ℕ} (h : a ≤ b) :
    (∑ i ∈ range a, f i) ≤ ∑ i ∈ range b, f i ∧
    (∑ i ∈ range b, f i) ≤ (∑ i ∈ range a, f i)+(b-a) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add]
  have hb : (∑ i ∈ range d, f (a+i)) ≤ ∑ _i ∈ range d, 1 := sum_le_sum fun _ _ => hf _
  simp at hb
  omega

theorem inside_append {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10) (u v : List ℕ) :
    inside w u + inside w v ≤ inside w (u++v) ∧
    inside w (u++v) ≤ inside w u + inside w v + (k-1) := by
  let f := hit w (fun z => (u++v).getD z 0)
  let a := u.length+1-k
  let b := min u.length (u.length+v.length+1-k)
  have hab : a ≤ b := by dsimp [a,b]; omega
  have hd : b-a ≤ k-1 := by dsimp [a,b]; omega
  have hs := split_count f (hit_le w _) hab
  have hu : (∑ i ∈ range a, f i) = inside w u := by
    apply sum_congr rfl
    intro i hi
    apply hit_congr
    intro j
    have hx := mem_range.mp hi
    apply getD_left
    dsimp [a] at hx
    omega
  have hv : (∑ i ∈ range (v.length+1-k), f (b+i)) = inside w v := by
    apply sum_congr rfl
    intro i hi
    have hx := mem_range.mp hi
    have hb : b = u.length := by dsimp [b]; omega
    apply hit_congr
    intro j
    rw [hb, Nat.add_assoc]
    apply getD_right
  have hall : inside w (u++v) = (∑ i ∈ range b, f i) + inside w v := by
    unfold inside
    rw [List.length_append, show u.length+v.length+1-k = b+(v.length+1-k) by dsimp [b]; omega,
      sum_range_add]
    exact congrArg (_ + ·) hv
  rw [hu] at hs
  rw [hall]
  omega

theorem block_sum {k : ℕ} (w : Fin k → Fin 10) (N : ℕ) :
    blockCount k w N = ∑ i ∈ range N, hit w digit i := by
  classical
  simp only [blockCount, Finset.card_filter, hit]

theorem block_bounds {k : ℕ} (w : Fin k → Fin 10) {N N' : ℕ} (h : N ≤ N') :
    blockCount k w N ≤ blockCount k w N' ∧ blockCount k w N' ≤ blockCount k w N + (N'-N) := by
  simpa only [block_sum] using split_count (hit w digit) (hit_le w _) h

theorem inside_volume {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10) (B : ℕ) :
    inside w (stream B) ≤ blockCount k w (volume B) ∧
    blockCount k w (volume B) ≤ inside w (stream B) + (k-1) := by
  let n := volume B + 1 - k
  have hn : n ≤ volume B := by dsimp [n]; omega
  have h := split_count (hit w digit) (hit_le w _) hn
  have he : (∑ i ∈ range n, hit w digit i) = inside w (stream B) := by
    apply sum_congr rfl
    intro i hi
    apply hit_congr
    intro j
    apply digit_stream
    have := mem_range.mp hi
    dsimp [n] at this
    omega
  rw [he, ← block_sum] at h
  have hd : volume B - n ≤ k-1 := by dsimp [n]; omega
  omega

theorem zero_limit (w : Fin 0 → Fin 10) :
    Tendsto (fun N : ℕ => (blockCount 0 w N : ℝ) / N) atTop (nhds (1/(10:ℝ)^0)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [blockCount, Nat.ne_of_gt (show 0 < n by omega)]


theorem width_mono : Monotone width := fun _ _ h => Nat.le_length_digits_le 10 _ _ h

theorem below_power (n : ℕ) : n < 10 ^ width n :=
  (Nat.digits_length_le_iff (by decide : 1 < 10) n).1 le_rfl

theorem width_succ (n : ℕ) : width (n+1) ≤ width n + 1 := by
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).2
  rw [pow_succ]
  have := below_power n
  omega

theorem volume_step (B : ℕ) : volume (B+1) ≤ volume B + width (B+1) := by
  simp only [volume, stream_succ, List.length_append]
  split <;> simp [decimal, width]

theorem binomial_lower (n : ℕ) (hn : 4 ≤ n) :
    4^n < (2*n)^(((range (2*n+1)).filter Nat.Prime).card+1) := by
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  let T := (range (2*n+1)).filter Nat.Prime
  have hc : n.centralBinom = ∏ p ∈ T, f p := by
    rw [← Nat.prod_pow_factorization_centralBinom]
    symm
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro p hp h
    have hnp : ¬ p.Prime := by simpa [T, hp] using h
    simp [f, Nat.factorization_eq_zero_of_not_prime _ hnp]
  have hbound : n.centralBinom ≤ (2*n)^T.card := by
    rw [hc, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    exact Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
  calc
    4^n < n*n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn
    _ ≤ (2*n)^T.card * (2*n) := by rw [Nat.mul_comm n]; gcongr; omega
    _ = _ := (pow_succ _ _).symm

theorem prime_injection (B : ℕ) :
    ((range (2*(B/4)+1)).filter Nat.Prime).card ≤ (selected B).card := by
  apply Finset.card_le_card_of_injOn (fun p => 2*p)
  · intro p hp
    obtain ⟨hl, hpr⟩ := Finset.mem_filter.mp hp
    have := Finset.mem_range.mp hl
    exact selected_mem.mpr ⟨by change 2*p ≤ B; omega, twice_prime hpr⟩
  · intro p hp q hq h
    dsimp at h
    omega

theorem density_nat {B : ℕ} (hB : 16 ≤ B) :
    10 ^ width B ≤ 400 * width B * (selected B).card := by
  let n := B / 4
  let P := (selected B).card
  let M := width B
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hpi := prime_injection B
  have hp : 1 ≤ P := by
    apply Finset.card_pos.mpr
    exact ⟨4, selected_mem.mpr ⟨by omega, twice_prime Nat.prime_two⟩⟩
  have hm : 1 ≤ M := by
    apply (Nat.lt_digits_length_iff (by decide : 1 < 10) B).2
    simpa using (by omega : 1 ≤ B)
  have hu : 2*n ≤ 10^M := by
    have := below_power B
    dsimp [n,M]
    omega
  have he : 2^n < 2^(4*M*(P+1)) := calc
    2^n ≤ 4^n := Nat.pow_le_pow_left (by decide) _
    _ < _ := binomial_lower n hn
    _ ≤ (2*n)^(P+1) := Nat.pow_le_pow_right (by omega) (by dsimp [n,P]; omega)
    _ ≤ (10^M)^(P+1) := Nat.pow_le_pow_left hu _
    _ ≤ (((2:ℕ)^4)^M)^(P+1) := by gcongr; decide
    _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
  have hn' : n < 4*M*(P+1) := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) h)) he
  have hx := Nat.base_pow_length_digits_le 10 B (by decide) (by omega)
  change 10^M ≤ 10*B at hx
  have hr : B ≤ 4*n + 3 := by dsimp [n]; omega
  have hh : M ≤ M*P := by simpa using Nat.mul_le_mul_left M hp
  change 10^M ≤ 400*M*P
  nlinarith

theorem small_cutoff (B h : ℕ) :
    h * (selected B).card ≤ h * 10^h + volume B := by
  let T := selected B
  let U := T.filter (fun n => n < 10^h)
  let V := T.filter (fun n => ¬ n < 10^h)
  have hc : U.card + V.card = T.card := Finset.card_filter_add_card_filter_not _
  have hu : U.card ≤ 10^h := by
    rw [← Finset.card_range (10^h)]
    apply Finset.card_le_card
    exact fun n hn => Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  have hv : V.card * h ≤ volume B := by
    rw [volume_sum, ← Finset.sum_const_nat (m := h) (s := V) (f := fun _ => h) (fun _ _ => rfl)]
    apply le_trans (Finset.sum_le_sum (g := width) ?_)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    · intro n hn
      have hh := Nat.le_of_not_gt (Finset.mem_filter.mp hn).2
      exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 hh).le
  change h*T.card ≤ _
  rw [← hc, Nat.mul_add]
  nlinarith [Nat.mul_le_mul_left h hu]

theorem short_power {h : ℕ} (hh : 5 ≤ h) : 800*(2*h+1) ≤ 10^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih => rw [pow_succ]; omega

theorem volume_density {B : ℕ} (hM : 10 ≤ width B) :
    10 ^ width B ≤ 2400 * volume B := by
  let M := width B
  let h := M/2
  let P := (selected B).card
  have h₀ : 5 ≤ h := by dsimp [h,M]; omega
  have h₁ : M ≤ 2*h+1 := by dsimp [h]; omega
  have h₂ : h+h ≤ M := by dsimp [h]; omega
  have h₃ : M ≤ 3*h := by omega
  have hB : 16 ≤ B := by
    have hh := (Nat.lt_digits_length_iff (k := 2) (by decide : 1 < 10) B).1 (by exact lt_of_lt_of_le (by decide : 2 < 10) hM)
    norm_num at hh
    omega
  have hd : 10^M ≤ 400*M*P := density_nat hB
  have hs : 800*M ≤ 10^h := (Nat.mul_le_mul_left 800 h₁).trans (short_power h₀)
  have hpow : 800*M*10^h ≤ 10^M := calc
    _ ≤ 10^h * 10^h := Nat.mul_le_mul_right _ hs
    _ = 10^(h+h) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) h₂
  have ht := small_cutoff B h
  change h*P ≤ h*10^h + volume B at ht
  have hlarge : 2*10^h ≤ P := by
    by_contra! hf
    have hpos : 0 < 400*M := by omega
    have := Nat.mul_lt_mul_of_pos_left hf hpos
    nlinarith
  have hh' := Nat.mul_le_mul_left h hlarge
  have hP := Nat.mul_le_mul_right P h₃
  nlinarith


def wordList {k : ℕ} (w : Fin k → Fin 10) := List.ofFn (fun j => (w j).val)
def wordCode {k : ℕ} (w : Fin k → Fin 10) := Nat.ofDigits 10 (wordList w).reverse

theorem word_valid {k : ℕ} (w : Fin k → Fin 10) :
    (wordList w).reverse.length = k ∧ ∀ x ∈ (wordList w).reverse, x < 10 := by
  constructor
  · simp [wordList]
  · intro x hx
    simp only [List.mem_reverse, wordList, List.mem_ofFn] at hx
    obtain ⟨j,rfl⟩ := hx
    exact (w j).isLt

theorem code_lt {k : ℕ} (w : Fin k → Fin 10) : wordCode w < 10^k :=
  Nat.mapsTo_ofDigits (by decide : 1 < 10) k (word_valid w)

theorem encoded_window {k : ℕ} (w : Fin k → Fin 10) (n i : ℕ)
    (hi : i+k ≤ width n) :
    (∀ j : Fin k, (decimal n).getD (i+j.val) 0 = (w j).val) ↔
      n / 10^(width n-k-i) % 10^k = wordCode w := by
  let d := Nat.digits 10 n
  let e := width n-k-i
  let l := (d.drop e).take k
  have hd : d.length = width n := rfl
  have hl : l.length = k := by dsimp [l]; rw [List.length_take, List.length_drop, hd]; dsimp [e]; omega
  have hmem : ∀ x ∈ l, x < 10 := fun x hx =>
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hval : n / 10^e % 10^k = Nat.ofDigits 10 l := by
    rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10),
      Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide : 0 < 10)]
    intro x hx
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)
  change _ ↔ n / 10^e % 10^k = _
  rw [hval]
  have hidx (j : Fin k) : (decimal n).getD (i+j.val) 0 =
      l.reverse[j.val]'(by simp [hl]) := by
    have hj := j.isLt
    have hlen : (decimal n).length = width n := by simp [decimal,width]
    have hpos : i+j.val < (decimal n).length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    simp only [decimal, List.getElem_reverse, hl, l, List.getElem_take, List.getElem_drop]
    change d[_]'_ = d[_]'_
    congr 1
    dsimp [e]
    have heq : (Nat.digits 10 n).length = width n := rfl
    omega
  have inj := Nat.injOn_ofDigits (by decide : 1 < 10) k
  constructor
  · intro H
    have heq : l.reverse = wordList w := by
      apply List.ext_getElem
      · simp [hl,wordList]
      · intro j hj hj'
        have hjk : j < k := by simpa [hl] using hj
        have h := (hidx ⟨j,hjk⟩).symm.trans (H ⟨j,hjk⟩)
        simpa [wordList] using h
    have hh := congrArg List.reverse heq
    simpa [wordCode] using congrArg (Nat.ofDigits 10) (show l = (wordList w).reverse by simpa using hh)
  · intro H j
    have h := inj ⟨hl,hmem⟩ (word_valid w) H
    have hr : l.reverse = wordList w := by simp [h]
    rw [hidx j]
    simp [hr,wordList]

theorem inside_arith {k : ℕ} (w : Fin k → Fin 10) (n : ℕ) :
    inside w (decimal n) = ∑ e ∈ range (width n+1-k),
      if n / 10^e % 10^k = wordCode w then 1 else 0 := by
  let t := width n+1-k
  have hh : (decimal n).length = width n := by simp [decimal,width]
  unfold inside
  rw [hh]
  change _ = ∑ e ∈ range t, _
  rw [← Finset.sum_range_reflect (fun e => if n / 10^e % 10^k = wordCode w then 1 else 0) t]
  apply sum_congr rfl
  intro i hi
  have hm := Finset.mem_range.mp hi
  change i < width n+1-k at hm
  have hki : i+k ≤ width n := by omega
  have hi' : t-1-i = width n-k-i := by dsimp [t]; omega
  simp only [hit, encoded_window w n i hki, hi']


def arithOcc (k W m n : ℕ) : ℕ :=
  ∑ e ∈ range (m + 1 - k), if n / 10 ^ e % 10 ^ k = W then 1 else 0

theorem sum_digits_split {R : Type*} [AddCommMonoid R] (a b : ℕ) (f : ℕ → ℕ → R) :
    ∑ i ∈ range (a * b), f (i / a) (i % a) =
      ∑ q ∈ range b, ∑ r ∈ range a, f q r := by
  by_cases ha : a = 0
  · subst a
    simp
  have ha' : 0 < a := Nat.pos_of_ne_zero ha
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro r hr
    have hr' := mem_range.mp hr
    rw [Nat.add_comm (a*b) r, Nat.add_mul_div_left _ _ ha', Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt hr', Nat.mod_eq_of_lt hr', Nat.zero_add]

noncomputable def centeredDigit (a W r : ℕ) : ℝ :=
  if r = W then (a : ℝ) - 1 else -1

noncomputable def alignedScore (a W : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | L + 1, n => alignedScore a W L (n / a) + centeredDigit a W (n % a)

theorem sum_digit_choices {a W : ℕ} (hW : W < a) (F : ℝ → ℝ) (x : ℝ) :
    ∑ r ∈ range a, F (x + centeredDigit a W r) =
      F (x + ((a : ℝ) - 1)) + ((a : ℝ) - 1) * F (x - 1) := by
  calc
    _ = ∑ r ∈ range a, ((if r = W then F (x + ((a : ℝ) - 1)) - F (x - 1)
              else 0) + F (x - 1)) := by
        apply sum_congr rfl
        intro r _
        by_cases h : r = W <;> simp [centeredDigit, h, sub_eq_add_neg]
    _ = _ := by
        rw [sum_add_distrib]
        simp [hW, nsmul_eq_mul]
        ring

theorem sum_score_succ {a W : ℕ} (hW : W < a) (L t : ℕ) (F : ℝ → ℝ) :
    ∑ n ∈ range (a ^ (L+1) * t), F (alignedScore a W (L+1) n) =
      ∑ q ∈ range (a ^ L * t),
       (F (alignedScore a W L q + ((a : ℝ) - 1)) +
          ((a : ℝ) - 1) * F (alignedScore a W L q - 1)) := by
  rw [pow_succ', mul_assoc]
  calc
    _ = ∑ q ∈ range (a ^ L * t), ∑ r ∈ range a,
        F (alignedScore a W L q + centeredDigit a W r) :=
      sum_digits_split _ _ _
    _ = _ := sum_congr rfl fun q _ => sum_digit_choices hW F _

noncomputable def fourthIncrement (a : ℕ) : ℝ := ((a : ℝ) - 1) ^ 4 + ((a : ℝ) - 1)

theorem aligned_moments {a W : ℕ} (hW : W < a) (L t : ℕ) :
    (∑ n ∈ range (a^L*t), alignedScore a W L n) = 0 ∧
    (∑ n ∈ range (a^L*t), (alignedScore a W L n)^2) =
      (a:ℝ)^L*t * L * ((a:ℝ)-1) ∧
    (∑ n ∈ range (a^L*t), (alignedScore a W L n)^4) * a =
      (a:ℝ)^L*t * ((L:ℝ)*fourthIncrement a +
         3*(L:ℝ)*((L:ℝ)-1)*a*((a:ℝ)-1)^2) := by
  induction L with
  | zero => simp [alignedScore]
  | succ L ih =>
    obtain ⟨h1,h2,h4⟩ := ih
    have shift1 (x : ℝ) :
       x+((a:ℝ)-1) + ((a:ℝ)-1)*(x-1) = (a:ℝ)*x := by ring
    have shift2 (x : ℝ) :
       (x+((a:ℝ)-1))^2 + ((a:ℝ)-1)*(x-1)^2 =
        (a:ℝ)*x^2 + (a:ℝ)*((a:ℝ)-1) := by ring
    have shift4 (x : ℝ) :
       (x+((a:ℝ)-1))^4 + ((a:ℝ)-1)*(x-1)^4 =
        (a:ℝ)*x^4 + 6*(a:ℝ)*((a:ℝ)-1)*x^2 +
        4*(a:ℝ)*((a:ℝ)-1)*((a:ℝ)-2)*x + fourthIncrement a := by
      unfold fourthIncrement
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [sum_score_succ hW L t (fun x => x)]
      simp only [shift1, ← mul_sum, h1, mul_zero]
    · rw [sum_score_succ hW L t (fun x => x^2)]
      simp only [shift2]
      simp only [sum_add_distrib, ← mul_sum, h2, sum_const,
        card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_succ, pow_succ (a:ℝ) L]
      ring
    · rw [sum_score_succ hW L t (fun x => x^4)]
      simp only [shift4]
      simp only [sum_add_distrib, ← mul_sum, h1, h2, sum_const,
        card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_succ, pow_succ (a:ℝ) L]
      linear_combination (a:ℝ) * h4

theorem sum_positions {R : Type*} [AddCommMonoid R] {k m : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (F : ℕ → R) :
    ∑ e ∈ range (m+1-k), F e =
      ∑ r ∈ range k, ∑ q ∈ range ((m-r)/k), F (r + k*q) := by
  rw [sum_sigma']
  apply sum_nbij' (fun e => ⟨e%k, e/k⟩) (fun p => p.1 + k*p.2)
  · intro e he
    have h := mem_range.mp he
    have hr := Nat.mod_lt e hk
    have heq := Nat.mod_add_div e k
    simp only [mem_sigma, mem_range]
    refine ⟨hr, ?_⟩
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.succ_mul, Nat.mul_comm (e/k) k]
    omega
  · intro p hp
    simp only [mem_sigma, mem_range] at hp ⊢
    obtain ⟨hr,hq⟩ := hp
    have hq' := (Nat.le_div_iff_mul_le hk).mp (show p.2+1 ≤ (m-p.1)/k from hq)
    rw [Nat.succ_mul, Nat.mul_comm p.2 k] at hq'
    omega
  · intro e _
    exact Nat.mod_add_div e k
  · rintro ⟨r,q⟩ h
    obtain ⟨hr,_⟩ := mem_sigma.mp h
    have hr' := mem_range.mp hr
    simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hk,
      Nat.mod_eq_of_lt hr', Nat.div_eq_of_lt hr']
  · intro e _
    simp [Nat.mod_add_div]

theorem alignedScore_sum (a W L n : ℕ) :
    alignedScore a W L n = ∑ q ∈ range L, centeredDigit a W (n / a^q % a) := by
  induction L generalizing n with
  | zero => simp [alignedScore]
  | succ L ih =>
    rw [alignedScore, ih, sum_range_succ']
    simp [Nat.div_div_eq_div_mul, pow_succ', add_comm]

theorem arith_score_sum {k m : ℕ} (hk : 0 < k) (hm : k ≤ m) (W n : ℕ) :
    ∑ r ∈ range k, alignedScore (10^k) W ((m-r)/k) (n/10^r) =
      (10:ℝ)^k * (arithOcc k W m n : ℝ) - ((m+1-k : ℕ) : ℝ) := by
  have regroup := sum_positions hk hm (fun e => centeredDigit (10^k) W (n / 10^e % 10^k))
  simp_rw [alignedScore_sum, Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add]
  rw [← regroup]
  have term (e : ℕ) : centeredDigit (10^k) W (n/10^e%10^k) =
       (10:ℝ)^k * (if n/10^e%10^k = W then (1:ℝ) else 0) - 1 := by
    unfold centeredDigit
    split <;> simp_all
  simp_rw [term]
  rw [sum_sub_distrib, ← mul_sum]
  simp [arithOcc]

noncomputable def fourthCoeff (a : ℕ) : ℝ :=
  fourthIncrement a + 3 * a * ((a:ℝ)-1)^2

theorem aligned_moment_bound {a W : ℕ} (hW : W < a) {L m : ℕ}
    (hL : L ≤ m) (hm : 0 < m) (t : ℕ) :
    ∑ n ∈ range (a^L*t), (alignedScore a W L n)^4 ≤
      ((a:ℝ)^L*t) * ((m:ℝ)^2 * fourthCoeff a) := by
  have ha : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hL' : (L:ℝ) ≤ m := by exact_mod_cast hL
  have hU : (L:ℝ) ≤ (m:ℝ)^2 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ m by positivity) (sub_nonneg.mpr hm')]
  have hV : (L:ℝ)*((L:ℝ)-1) ≤ (m:ℝ)^2 := by
    calc
      _ ≤ (L:ℝ)*L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (m:ℝ)*m := by gcongr
      _ = _ := by ring
  have hF : 0 ≤ fourthIncrement a :=
    add_nonneg (by positivity) (sub_nonneg.mpr ha)
  have hG : 0 ≤ 3*(a:ℝ)*((a:ℝ)-1)^2 := by positivity
  calc
    _ ≤ (∑ n ∈ range (a^L*t), (alignedScore a W L n)^4) * a :=
          le_mul_of_one_le_right (sum_nonneg fun _ _ => by positivity) ha
    _ = _ := (aligned_moments hW L t).2.2
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold fourthCoeff
      have hA := mul_le_mul_of_nonneg_right hU hF
      have hB := mul_le_mul_of_nonneg_right hV hG
      linarith only [hA, hB]

theorem residue_fourth_bound {k W m r : ℕ} (hk : 0 < k) (hm : k ≤ m)
    (hr : r < k) (hW : W < 10^k) :
    ∑ n ∈ range (10^m), (alignedScore (10^k) W ((m-r)/k) (n/10^r))^4 ≤
      (10:ℝ)^m * ((m:ℝ)^2 * fourthCoeff (10^k)) := by
  let L := (m-r)/k
  let t := 10^(m-r-k*L)
  have hl : k*L ≤ m-r := Nat.mul_div_le _ _
  have hx : r+(k*L + (m-r-k*L)) = m := by omega
  have hp : 10^m = 10^r * ((10^k)^L * t) := by
    dsimp [t]
    rw [← pow_mul, ← pow_add, ← pow_add, hx]
  have hp' : (10:ℝ)^m = (10:ℝ)^r * (((10:ℝ)^k)^L * t) := by exact_mod_cast hp
  have hlm : L ≤ m := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hbound := aligned_moment_bound hW hlm (hk.trans_le hm) t
  change (∑ n ∈ range (10^m), (alignedScore (10^k) W L (n/10^r))^4) ≤ _
  rw [hp]
  calc
    _ = ∑ q ∈ range ((10^k)^L*t), ∑ _r ∈ range (10^r), (alignedScore (10^k) W L q)^4 :=
      sum_digits_split _ _ _
    _ = (10:ℝ)^r * ∑ q ∈ range ((10^k)^L*t), (alignedScore (10^k) W L q)^4 := by
      simp [nsmul_eq_mul, mul_sum]
    _ ≤ _ := by
      rw [hp', mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast hbound

theorem arith_concentration {k W : ℕ} (hk : 0 < k) (hW : W < 10^k)
    {eps : ℝ} (he : 0 < eps) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, k ≤ m →
      (((range (10^m)).filter (fun n => eps * m <
        |(arithOcc k W m n : ℝ) - ((m+1-k : ℕ) : ℝ)/(10:ℝ)^k|)).card : ℝ) ≤
          C*(10:ℝ)^m/(m:ℝ)^2 := by
  classical
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have ha : (1:ℝ) ≤ (10:ℝ)^k := one_le_pow₀ (by norm_num)
  have hC : 0 ≤ fourthCoeff (10^k) := by
    have hu : (1:ℝ) ≤ ((10:ℕ)^k : ℕ) := by simpa using ha
    unfold fourthCoeff fourthIncrement
    exact add_nonneg (add_nonneg (by positivity) (sub_nonneg.mpr hu)) (by positivity)
  let C := (k:ℝ)^5*(fourthCoeff (10^k)+1)/eps^4
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let D := eps*m/(k:ℝ)
  let S := fun r n : ℕ => alignedScore (10^k) W ((m-r)/k) (n/10^r)
  let bad := fun n : ℕ => eps*m < |(arithOcc k W m n : ℝ)- ((m+1-k : ℕ) : ℝ)/(10:ℝ)^k|
  have hD : 0 < D := by dsimp [D]; positivity
  have point (n : ℕ) :
      (if bad n then D^4 else 0) ≤ ∑ r ∈ range k, (S r n)^4 := by
    split_ifs with hbad
    · have hsum : |∑ r ∈ range k, S r n| =
          (10:ℝ)^k * |(arithOcc k W m n : ℝ) - ((m+1-k : ℕ):ℝ)/(10:ℝ)^k| := by
        dsimp only [S]
        rw [arith_score_sum hk hm]
        have heq : (10:ℝ)^k * (arithOcc k W m n : ℝ) - ((m+1-k : ℕ):ℝ) =
            (10:ℝ)^k * ((arithOcc k W m n : ℝ) - ((m+1-k : ℕ):ℝ)/(10:ℝ)^k) := by field_simp
        rw [heq, abs_mul, abs_of_pos (show 0<(10:ℝ)^k by positivity)]
      have hlarge : eps*m < |∑ r ∈ range k, S r n| := by
        rw [hsum]
        exact (le_mul_of_one_le_left (by positivity) ha).trans_lt
          (mul_lt_mul_of_pos_left hbad (by positivity))
      obtain ⟨r, hr, hbig⟩ : ∃ r ∈ range k, D < |S r n| := by
        by_contra! h
        have hsmall : |∑ r ∈ range k, S r n| ≤ eps*m := calc
          _ ≤ ∑ r ∈ range k, |S r n| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ range k, D := sum_le_sum h
          _ = _ := by simp [D, nsmul_eq_mul]; field_simp
        exact (not_lt_of_ge hsmall) hlarge
      have hp := pow_le_pow_left₀ hD.le hbig.le 4
      rw [← abs_pow, abs_of_nonneg (show 0 ≤ (S r n)^4 by positivity)] at hp
      exact hp.trans (single_le_sum (f := fun r => (S r n)^4) (fun _ _ => by positivity) hr)
    · exact sum_nonneg fun _ _ => by positivity
  have bound : (((range (10^m)).filter bad).card : ℝ) * D^4 ≤
       (k:ℝ) * ((10:ℝ)^m * ((m:ℝ)^2 * fourthCoeff (10^k))) := by
    calc
      _ = ∑ n ∈ range (10^m), if bad n then D^4 else 0 := by
        rw [← sum_filter]
        simp [nsmul_eq_mul]
      _ ≤ ∑ n ∈ range (10^m), ∑ r ∈ range k, (S r n)^4 := sum_le_sum fun n _ => point n
      _ = ∑ r ∈ range k, ∑ n ∈ range (10^m), (S r n)^4 := sum_comm
      _ ≤ ∑ _r ∈ range k, (10:ℝ)^m * ((m:ℝ)^2 * fourthCoeff (10^k)) :=
        sum_le_sum fun r hr => residue_fourth_bound hk hm (mem_range.mp hr) hW
      _ = _ := by simp [nsmul_eq_mul]
  change (((range (10^m)).filter bad).card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos hD 4)
  refine bound.trans ?_
  have hfactor :
      C*(10:ℝ)^m/(m:ℝ)^2 * D^4 =
       (k:ℝ) * ((10:ℝ)^m * ((m:ℝ)^2 * (fourthCoeff (10^k)+1))) := by
    dsimp [C,D]
    field_simp
  rw [hfactor]
  gcongr
  linarith

theorem bad_volume_bound {k W : ℕ} (hk : 0 < k) (hW : W < 10^k)
    {eps : ℝ} (he : 0 < eps) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, ∀ M : ℕ, (∑ m ∈ range (M+1), (m:ℝ) *
      (((range (10^m)).filter (fun n => eps*m < |(arithOcc k W m n:ℝ) -
        ((m+1-k:ℕ):ℝ)/(10:ℝ)^k|)).card : ℝ)) ≤ K + δ*(10:ℝ)^M := by
  classical
  let B := fun m : ℕ => (((range (10^m)).filter (fun n => eps*m <
    |(arithOcc k W m n:ℝ) - ((m+1-k:ℕ):ℝ)/(10:ℝ)^k|)).card : ℝ)
  obtain ⟨C, hC, hc⟩ := arith_concentration hk hW he
  obtain ⟨L,hL⟩ := exists_nat_gt (2*C/δ)
  let T := max k L
  let K := ∑ m ∈ range T, (m:ℝ)*B m
  have hh (m : ℕ) (hm : T ≤ m) : (m:ℝ)*B m ≤ (δ/2)*(10:ℝ)^m := by
    have hkm := (le_max_left k L).trans hm
    have hLm := (le_max_right k L).trans hm
    have hm' : (0:ℝ) < m := by exact_mod_cast (hk.trans_le hkm)
    have hdelta : C / (m:ℝ) ≤ δ / 2 := by
      apply (div_le_iff₀ hm').mpr
      have hstar := (div_lt_iff₀ hd).mp hL
      have hL' : (L:ℝ) ≤ m := by exact_mod_cast hLm
      nlinarith [mul_le_mul_of_nonneg_right hL' hd.le]
    calc
      _ ≤ (m:ℝ)*(C*(10:ℝ)^m/(m:ℝ)^2) := mul_le_mul_of_nonneg_left (hc m hkm) hm'.le
      _ = (C/(m:ℝ))*(10:ℝ)^m := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdelta (by positivity)
  have geom (M : ℕ) : ∑ m ∈ range (M+1), (10:ℝ)^m ≤ 2*(10:ℝ)^M := by
    induction M with
    | zero => norm_num
    | succ M ih =>
      rw [sum_range_succ, pow_succ (10:ℝ) M]
      nlinarith [pow_pos (by norm_num : (0:ℝ)<10) M]
  refine ⟨K, fun M => ?_⟩
  change (∑ m ∈ range (M+1), (m:ℝ)*B m) ≤ _
  have low : (∑ m ∈ range (M+1), if m<T then (m:ℝ)*B m else 0) ≤ K := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hx
      exact mem_range.mpr (mem_filter.mp hx).2
    · intro m _ _
      dsimp [B]
      positivity
  calc
    _ ≤ ∑ m ∈ range (M+1), ((if m<T then (m:ℝ)*B m else 0) + (δ/2)*(10:ℝ)^m) := by
      apply sum_le_sum
      intro m _
      by_cases h : m<T
      · simp only [if_pos h, le_add_iff_nonneg_right]
        positivity
      · simpa [h] using hh m (le_of_not_gt h)
    _ = (∑ m ∈ range (M+1), if m<T then (m:ℝ)*B m else 0) +
            (δ/2)*(∑ m ∈ range (M+1), (10:ℝ)^m) := by rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by
      apply add_le_add low
      have hf := mul_le_mul_of_nonneg_left (geom M) (by positivity : 0 ≤ δ/2)
      linarith

noncomputable def exceptional (k W m : ℕ) (u : ℝ) : Finset ℕ :=
  (range (10^m)).filter (fun n => u*m <
    |(arithOcc k W m n : ℝ) - ((m+1-k : ℕ) : ℝ)/(10:ℝ)^k|)

noncomputable def cost {k : ℕ} (w : Fin k → Fin 10) (s : ℕ) : ℝ :=
  |(inside w (decimal s) : ℝ) - (width s : ℝ)/(10:ℝ)^k| + k

theorem selected_sum_step {R : Type*} [AddCommMonoid R] (f : ℕ → R) (B : ℕ) :
    (∑ n ∈ selected (B+1), f n) =
    (∑ n ∈ selected B, f n) + (if IsSemiprime (B+1) then f (B+1) else 0) := by
  simp only [selected, sum_filter, sum_range_succ]

theorem combined_cost {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10) (B : ℕ) :
    |(inside w (stream B) : ℝ) - (volume B : ℝ)/(10:ℝ)^k| ≤
      ∑ n ∈ selected B, cost w n := by
  induction B with
  | zero =>
    have hz : ¬ IsSemiprime 0 := by simp [IsSemiprime]
    simp [volume,stream,inside,selected,sum_filter,hz,show 1-k = 0 by omega]
  | succ B ih =>
    rw [selected_sum_step]
    by_cases h : IsSemiprime (B+1)
    · rw [if_pos h]
      have hlen : volume (B+1) = volume B + width (B+1) := by
        simp only [volume,stream_succ,h,if_true,List.length_append,decimal,List.length_reverse,width]
      have hst := stream_succ B
      rw [if_pos h] at hst
      have hh := inside_append hk w (stream B) (decimal (B+1))
      have a : (inside w (stream B) : ℝ) + inside w (decimal (B+1)) ≤ inside w (stream (B+1)) := by
        rw [hst]; exact_mod_cast hh.1
      have b : (inside w (stream (B+1)) : ℝ) ≤ inside w (stream B) + (inside w (decimal (B+1)) : ℝ) + k := by
        rw [hst]
        exact_mod_cast (hh.2.trans (Nat.add_le_add_left (Nat.sub_le k 1) _))
      rw [hlen, Nat.cast_add, add_div]
      dsimp only [cost] at ih ⊢
      apply abs_le.mpr
      obtain ⟨hl,hu⟩ := abs_le.mp ih
      have hd := le_abs_self ((inside w (decimal (B+1)) : ℝ) - ↑(width (B+1))/(10:ℝ)^k)
      have hd' := neg_abs_le ((inside w (decimal (B+1)) : ℝ) - ↑(width (B+1))/(10:ℝ)^k)
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    · have hst : stream (B+1) = stream B := by simp [stream_succ, h]
      simpa only [if_neg h, add_zero, volume, hst] using ih

theorem internal_le {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10) (s : ℕ) :
    inside w (decimal s) ≤ width s := by
  unfold inside
  apply le_trans (sum_le_sum (g := fun _ => 1) fun _ _ => hit_le w _ _)
  simp [decimal,width]
  omega

theorem cost_bound {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10) {u : ℝ} (hu : 0 ≤ u) (s : ℕ) :
    cost w s ≤ u * width s + 2*k +
      (if s ∈ exceptional k (wordCode w) (width s) u then (width s : ℝ) else 0) := by
  let m := width s
  let a := (10:ℝ)^k
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' : 0 < a := by linarith
  have hi : (inside w (decimal s) : ℝ) ≤ m := by exact_mod_cast internal_le hk w s
  have hdiv : (m:ℝ)/a ≤ m := div_le_self (by positivity) ha
  have hdiv' : 0 ≤ (m:ℝ)/a := by positivity
  change |(inside w (decimal s):ℝ) - (m:ℝ)/a| + k ≤ u*m + 2*k + _
  by_cases hb : s ∈ exceptional k (wordCode w) m u
  · rw [if_pos hb]
    have hnon : 0 ≤ u * m := mul_nonneg hu (Nat.cast_nonneg _)
    have h' : |(inside w (decimal s):ℝ) - (m:ℝ)/a| ≤ m := by
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (inside w (decimal s))]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [if_neg hb, add_zero]
    have hs : s ∈ range (10^m) := mem_range.mpr (below_power s)
    have hg : |(arithOcc k (wordCode w) m s:ℝ) - ((m+1-k:ℕ):ℝ)/a| ≤ u*m := by
      simpa [exceptional,hs,a] using hb
    have hc : inside w (decimal s) = arithOcc k (wordCode w) m s := inside_arith w s
    rw [← hc] at hg
    have h₁ : m+1-k ≤ m := by omega
    have h₂ : m ≤ (m+1-k)+k := by omega
    have h₃ : ((m+1-k:ℕ):ℝ)/a ≤ m/a := by gcongr
    have h₄ : (m:ℝ)/a ≤ ((m+1-k:ℕ):ℝ)/a + k := calc
      _ ≤ (((m+1-k:ℕ):ℝ)+k)/a := by gcongr; exact_mod_cast h₂
      _ ≤ _ := by rw [add_div]; gcongr; exact div_le_self (by positivity) ha
    obtain ⟨hl,hh⟩ := abs_le.mp hg
    have hw : |(inside w (decimal s):ℝ) - (m:ℝ)/a| ≤ u*m + k := by
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith

theorem bad_weight (k W B : ℕ) (u : ℝ) :
    (∑ n ∈ selected B, if n ∈ exceptional k W (width n) u then (width n : ℝ) else 0) ≤
    ∑ m ∈ range (width B+1), (m:ℝ) * ((exceptional k W m u).card:ℝ) := by
  classical
  let f := fun n m : ℕ => if width n = m ∧ n ∈ exceptional k W m u then (m:ℝ) else 0
  have h1 (n : ℕ) (hn : n ∈ selected B) :
      (if n ∈ exceptional k W (width n) u then (width n : ℝ) else 0) =
      ∑ m ∈ range (width B+1), f n m := by
    have hm : width n ∈ range (width B+1) := mem_range.mpr (Nat.lt_succ_of_le (width_mono (selected_mem.mp hn).1))
    rw [Finset.sum_eq_single_of_mem (width n) hm]
    · simp [f]
    · intro m hm' hne
      simp [f,Ne.symm hne]
  rw [sum_congr rfl h1, Finset.sum_comm]
  apply sum_le_sum
  intro m hm
  let T := (selected B).filter (fun n => width n=m ∧ n ∈ exceptional k W m u)
  have hT : T ⊆ exceptional k W m u := fun n hn => (mem_filter.mp hn).2.2
  have H : (∑ n ∈ selected B, f n m) = (T.card : ℝ) * m := by
    simp only [f, ← sum_filter, sum_const, nsmul_eq_mul, T]
  rw [H,mul_comm (m:ℝ)]
  gcongr

theorem uniform_density (B : ℕ) : (10:ℝ)^(width B) ≤ 10^10 + 2400*(volume B:ℝ) := by
  by_cases h : 10 ≤ width B
  · have hh : (10:ℝ)^width B ≤ 2400*(volume B:ℝ) := by exact_mod_cast volume_density h
    linarith
  · have hh : (10:ℝ)^width B ≤ 10^10 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [Nat.cast_nonneg (α := ℝ) (volume B)]

theorem count_penalty (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ B : ℕ, 2*(k:ℝ)*(selected B).card ≤ C + u*volume B := by
  obtain ⟨h,hh⟩ := exists_nat_ge (2*(k:ℝ)/u)
  have h' : 2*(k:ℝ) ≤ u*h := by linarith [(div_le_iff₀ hu).mp hh]
  refine ⟨u*(h*(10:ℝ)^h), fun B => ?_⟩
  have hc : (h:ℝ)*(selected B).card ≤ h*(10:ℝ)^h + volume B := by exact_mod_cast small_cutoff B h
  calc
    _ ≤ u*h*(selected B).card := by gcongr
    _ = u*(h*(selected B).card) := by ring
    _ ≤ u*(h*(10:ℝ)^h + volume B) := by gcongr
    _ = _ := by ring

theorem stream_error {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10) {u : ℝ} (hu : 0 < u)
    {K : ℝ} (hK : ∀ M : ℕ, (∑ m ∈ range (M+1), (m:ℝ) * ((exceptional k (wordCode w) m u).card : ℝ)) ≤
      K + u*(10:ℝ)^M) :
    ∃ D : ℝ, ∀ B : ℕ, |(inside w (stream B) : ℝ) - (volume B : ℝ)/(10:ℝ)^k| ≤
      D + 2402*u*volume B := by
  obtain ⟨C,hC⟩ := count_penalty k hu
  refine ⟨C+K+u*10^10, fun B => ?_⟩
  have hs := (combined_cost hk w B).trans (sum_le_sum (fun n _ => cost_bound hk w hu.le n))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hsum : (∑ n ∈ selected B, (width n:ℝ)) = volume B := by
    rw [volume_sum, Nat.cast_sum]
  rw [hsum] at hs
  have hb := (bad_weight k (wordCode w) B u).trans (hK (width B))
  have hd := mul_le_mul_of_nonneg_left (uniform_density B) hu.le
  nlinarith [hC B]


theorem enclosure (N : ℕ) : ∃ B, volume B ≤ N ∧ N < volume (B+1) := by
  have hex : ∃ B, N < volume (B+1) :=
    ⟨2^(N+2), (selected_pow N).trans ((selected_le_volume _).trans (volume_mono (Nat.le_succ _)))⟩
  let b := Nat.find hex
  refine ⟨b, ?_, Nat.find_spec hex⟩
  cases hb : b with
  | zero => simp [volume,stream,IsSemiprime]
  | succ a =>
    have ha : a < Nat.find hex := by change a < b; omega
    exact Nat.le_of_not_gt (Nat.find_min hex ha)

theorem width_allowance {u : ℝ} (hu : 0 < u) : ∃ D : ℝ, ∀ m : ℕ, (m:ℝ) ≤ D + u*10^m := by
  obtain ⟨L,hL⟩ := exists_nat_ge (1/u)
  refine ⟨L, fun m => ?_⟩
  have hsq (n : ℕ) : n^2+2*n+1 ≤ 10^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ (10:ℕ)]; nlinarith
  by_cases hm : m ≤ L
  · have hh : (m:ℝ) ≤ L := by exact_mod_cast hm
    linarith [show 0 ≤ u*10^m by positivity]
  · have h₁ : 1 ≤ u*m := by
      rw [mul_comm u]
      apply (div_le_iff₀ hu).mp
      exact hL.trans (by exact_mod_cast (by omega : L ≤ m))
    have h₂ : (m:ℝ)^2 ≤ 10^m := by exact_mod_cast (show m^2 ≤ 10^m by have := hsq m; omega)
    nlinarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) m),
      mul_le_mul_of_nonneg_left h₂ hu.le, Nat.cast_nonneg (α := ℝ) L]

theorem all_error {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10) {u : ℝ} (hu : 0 < u)
    {D : ℝ} (hD : ∀ B : ℕ, |(inside w (stream B):ℝ) - (volume B:ℝ)/(10:ℝ)^k| ≤
      D + 2402*u*volume B) :
    ∃ E : ℝ, ∀ N : ℕ, |(blockCount k w N:ℝ) - (N:ℝ)/(10:ℝ)^k| ≤ E+7202*u*N := by
  obtain ⟨F,hF⟩ := width_allowance hu
  refine ⟨D+k+2*(F+u*10^10+1), fun N => ?_⟩
  obtain ⟨B,h₁,h₂⟩ := enclosure N
  have hgap : N ≤ volume B + width B + 1 := by
    have := volume_step B
    have := width_succ B
    omega
  have hcount := block_bounds w h₁
  have hin := inside_volume hk w B
  have hc₁ : (inside w (stream B):ℝ) ≤ blockCount k w N := by exact_mod_cast hin.1.trans hcount.1
  have hc₂ : (blockCount k w N : ℝ) ≤ (inside w (stream B):ℝ) + k + width B + 1 := by
    exact_mod_cast (show blockCount k w N ≤ inside w (stream B)+k+width B+1 by omega)
  have h₁' : (volume B:ℝ) ≤ N := by exact_mod_cast h₁
  have h₂' : (N:ℝ) ≤ volume B + (width B:ℝ) + 1 := by exact_mod_cast hgap
  let a := (10:ℝ)^k
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha' : 0 < a := by linarith
  have h₃ : (volume B:ℝ)/a ≤ N/a := by gcongr
  have h₄ : (N:ℝ)/a ≤ (volume B:ℝ)/a + (width B:ℝ) + 1 := calc
    _ ≤ ((volume B:ℝ) + width B + 1)/a := by gcongr
    _ = (volume B:ℝ)/a + (width B:ℝ)/a + 1/a := by rw [add_div, add_div]
    _ ≤ _ := by linarith [div_le_self (a := (width B:ℝ)) (by positivity) ha,
                          div_le_self (a := (1:ℝ)) (by norm_num) ha]
  have hwidth := (hF (width B)).trans (add_le_add_right (mul_le_mul_of_nonneg_left (uniform_density B) hu.le) F)
  have huv := mul_le_mul_of_nonneg_left h₁' hu.le
  obtain ⟨hl,hh⟩ := abs_le.mp (hD B)
  change |(blockCount k w N:ℝ) - N/a| ≤ _
  change -(D+2402*u*volume B) ≤ (inside w (stream B):ℝ) - (volume B:ℝ)/a at hl
  change (inside w (stream B):ℝ) - (volume B:ℝ)/a ≤ D+2402*u*volume B at hh
  apply abs_le.mpr
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (width B)]

theorem positive_limit {k : ℕ} (hk : 0 < k) (w : Fin k → Fin 10)
    (H : ∀ u : ℝ, 0 < u → ∃ K : ℝ, ∀ M : ℕ,
      (∑ m ∈ range (M+1), (m:ℝ) * ((exceptional k (wordCode w) m u).card:ℝ)) ≤ K + u*10^M) :
    Tendsto (fun N : ℕ => (blockCount k w N:ℝ)/N) atTop (nhds (1/(10:ℝ)^k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let u := ε/10000
  have hu : 0 < u := by dsimp [u]; positivity
  obtain ⟨K,hK⟩ := H u hu
  obtain ⟨D,hD⟩ := stream_error hk w hu hK
  obtain ⟨E,hE⟩ := all_error hk w hu hD
  obtain ⟨L,hL⟩ := exists_nat_gt (max 0 (E/u))
  refine ⟨L, fun N hN => ?_⟩
  have hn : (0:ℝ) < N := (lt_of_le_of_lt (le_max_left _ _) hL).trans_le (by exact_mod_cast hN)
  have hE' : E < (N:ℝ)*u := (div_lt_iff₀ hu).mp
    ((lt_of_le_of_lt (le_max_right _ _) hL).trans_le (by exact_mod_cast hN))
  rw [Real.dist_eq]
  have hid : (blockCount k w N:ℝ)/N - 1/(10:ℝ)^k =
      ((blockCount k w N:ℝ) - (N:ℝ)/(10:ℝ)^k)/N := by field_simp
  rw [hid,abs_div,abs_of_pos hn]
  apply (div_lt_iff₀ hn).mpr
  have heq : ε = 10000*u := by dsimp [u]; ring
  calc
    _ ≤ E+7202*u*N := hE N
    _ < ε*N := by rw [heq]; nlinarith [mul_pos hu hn]

end A129112

theorem OMA.solution : type_of% @OMA.S_oeis_a129112.main := by
  intro k w
  cases k with
  | zero => exact A129112.zero_limit w
  | succ k =>
    apply A129112.positive_limit (Nat.succ_pos k) w
    intro u hu
    exact A129112.bad_volume_bound (Nat.succ_pos k) (A129112.code_lt w) hu hu
