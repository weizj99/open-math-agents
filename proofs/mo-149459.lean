import OMAStatements.S_mo_149459

-- Problem: Stable matchings when switches have costs
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_149459.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO149459

open OMA.S_mo_149459

/-! ### Generic facts about ranking by sorted keys -/

theorem rank_lt {n : ℕ} (f : Fin n → ℕ) {a b : Fin n} (h : f a < f b) :
    (Tuple.sort f).symm a < (Tuple.sort f).symm b := by
  by_contra hc
  have hmono := Tuple.monotone_sort f (not_lt.mp hc)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono
  omega

theorem card_le_rank {n : ℕ} (f : Fin n → ℕ) (p : Fin n) (S : Finset (Fin n))
    (h : ∀ l ∈ S, f l < f p) : S.card ≤ ((Tuple.sort f).symm p).val := by
  have h1 : S.image (Tuple.sort f).symm ⊆ Finset.Iio ((Tuple.sort f).symm p) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨l, hl, rfl⟩
    exact Finset.mem_Iio.mpr (rank_lt f (h l hl))
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ (Tuple.sort f).symm.injective, Fin.card_Iio] at h2
  exact h2

theorem inj_le_rank {n N : ℕ} (f : Fin n → ℕ) (p : Fin n) (g : Fin N → Fin n)
    (hg : Function.Injective g) (h : ∀ x, f (g x) < f p) :
    N ≤ ((Tuple.sort f).symm p).val := by
  have h1 := card_le_rank f p (Finset.univ.image g) (by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨x, _, rfl⟩
    exact h x)
  rwa [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin] at h1

theorem rank_le_key {n : ℕ} (f : Fin n → ℕ) (hf : Function.Injective f) (a : Fin n) :
    ((Tuple.sort f).symm a).val ≤ f a := by
  have h1 : (Finset.Iio ((Tuple.sort f).symm a)).image (fun q => f (Tuple.sort f q)) ⊆
      Finset.range (f a) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
    have hq' : q < (Tuple.sort f).symm a := Finset.mem_Iio.mp hq
    have hle := Tuple.monotone_sort f hq'.le
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle
    have hne : f (Tuple.sort f q) ≠ f a := by
      intro he
      have h2 := hf he
      rw [← h2, Equiv.symm_apply_apply] at hq'
      exact lt_irrefl _ hq'
    exact Finset.mem_range.mpr (by omega)
  have h2 := Finset.card_le_card h1
  have hinj : Function.Injective (fun q => f (Tuple.sort f q)) :=
    fun a b h => (Tuple.sort f).injective (hf h)
  rw [Finset.card_image_of_injective _ hinj, Fin.card_Iio, Finset.card_range] at h2
  exact h2

theorem pigeon {α : Type} [Fintype α] (N : ℕ) (F : α → ℕ) (hF : Function.Injective F)
    (hlt : ∀ a, F a < N) : Fintype.card α ≤ N := by
  have h := Fintype.card_le_of_injective (fun a => (⟨F a, hlt a⟩ : Fin N)) (by
    intro a b h
    exact hF (congrArg Fin.val h))
  simpa using h

/-! ### The profile -/

def cyc (s a b : ℕ) : ℕ := if a ≤ b then b - a else b + s - a

theorem cyc_lt (s a b : ℕ) (hb : b < s) : cyc s a b < s := by
  unfold cyc; split_ifs <;> omega

theorem cyc_cyc (s d x : ℕ) (hd : d < s) (hx : x < s) : cyc s (cyc s d x) x = d := by
  unfold cyc; split_ifs <;> omega

theorem cyc_inj (s d d' x : ℕ) (hd : d < s) (hd' : d' < s) (hx : x < s)
    (h : cyc s d x = cyc s d' x) : d = d' := by
  unfold cyc at h; split_ifs at h <;> omega

def key (n s i j : ℕ) : ℕ :=
  if j = i then 2 * s + n
  else if i < 3 * s ∧ j < 3 * s ∧ j % 3 = (i + 1) % 3 then cyc s (i / 3) (j / 3)
  else if i < 3 * s ∧ j < 3 * s ∧ j % 3 = (i + 2) % 3 then s + cyc s (j / 3) (i / 3)
  else 2 * s + j

theorem key_inj {n s i j j' : ℕ} (hj : j < n) (hj' : j' < n)
    (h : key n s i j = key n s i j') : j = j' := by
  unfold key cyc at h
  split_ifs at h <;> omega

theorem key_lt_s {n s i j : ℕ} (hi : i < 3 * s) (hj : j < 3 * s) (h3 : j % 3 = (i + 1) % 3) :
    key n s i j < s := by
  unfold key cyc; split_ifs <;> omega

theorem key_lt_2s {n s i j : ℕ} (hi : i < 3 * s) (hj : j < 3 * s)
    (h3 : j % 3 = (i + 1) % 3 ∨ j % 3 = (i + 2) % 3) : key n s i j < 2 * s := by
  unfold key cyc; split_ifs <;> omega

theorem key_ge_s {n s i j : ℕ} (h : ¬ (j < 3 * s ∧ j % 3 = (i + 1) % 3)) :
    s ≤ key n s i j := by
  unfold key cyc; split_ifs <;> omega

theorem key_ge_2s {n s i j : ℕ} (h : ¬ (j < 3 * s ∧ j % 3 = (i + 1) % 3))
    (h' : ¬ (j < 3 * s ∧ j % 3 = (i + 2) % 3)) : 2 * s ≤ key n s i j := by
  unfold key cyc; split_ifs <;> omega

theorem key_lt_self {n s i j : ℕ} (hne : j ≠ i) (hj : j < n) :
    key n s i j < key n s i i := by
  have h : key n s i i = 2 * s + n := if_pos rfl
  rw [h]
  unfold key cyc; split_ifs <;> omega

def prof (n s : ℕ) : Profile n :=
  fun i => (Tuple.sort (fun j : Fin n => key n s i.val j.val)).symm

theorem keyfun_inj (n s : ℕ) (i : Fin n) :
    Function.Injective (fun j : Fin n => key n s i.val j.val) := by
  intro a b h
  exact Fin.ext (key_inj a.isLt b.isLt h)

theorem prof_valid (n s : ℕ) : Valid (prof n s) := by
  intro i
  have h := card_le_rank (fun j : Fin n => key n s i.val j.val) i (Finset.univ.erase i) (by
    intro l hl
    have hne : l ≠ i := Finset.ne_of_mem_erase hl
    exact key_lt_self (fun h => hne (Fin.ext h)) l.isLt)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h
  have h2 := ((prof n s i) i).isLt
  have h' : n - 1 ≤ ((prof n s i) i).val := h
  show ((prof n s i) i).val + 1 = n
  omega

theorem U1 {n s : ℕ} (i j : Fin n) (x y : ℕ) (hi : i.val < 3 * s) (hj : j.val < 3 * s)
    (h3 : j.val % 3 = (i.val + 1) % 3) (hx : i.val / 3 = x) (hy : j.val / 3 = y) :
    ((prof n s i) j).val ≤ cyc s x y := by
  have h := rank_le_key _ (keyfun_inj n s i) j
  have hk : key n s i.val j.val = cyc s x y := by
    unfold key
    rw [if_neg (by omega), if_pos ⟨hi, hj, h3⟩, hx, hy]
  rw [← hk]; exact h

theorem U2 {n s : ℕ} (i j : Fin n) (x y : ℕ) (hi : i.val < 3 * s) (hj : j.val < 3 * s)
    (h3 : j.val % 3 = (i.val + 2) % 3) (hx : i.val / 3 = x) (hy : j.val / 3 = y) :
    ((prof n s i) j).val ≤ s + cyc s y x := by
  have h := rank_le_key _ (keyfun_inj n s i) j
  have hk : key n s i.val j.val = s + cyc s y x := by
    unfold key
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hi, hj, h3⟩, hx, hy]
  rw [← hk]; exact h

theorem L1 {n s : ℕ} (hsn : 3 * s ≤ n) (i p : Fin n) (hi : i.val < 3 * s)
    (hp : ¬ (p.val < 3 * s ∧ p.val % 3 = (i.val + 1) % 3)) :
    s ≤ ((prof n s i) p).val := by
  refine inj_le_rank (fun j : Fin n => key n s i.val j.val) p
    (fun x : Fin s => (⟨3 * x.val + (i.val + 1) % 3, by have := x.isLt; omega⟩ : Fin n)) ?_ ?_
  · intro a b h
    have h' : 3 * a.val + (i.val + 1) % 3 = 3 * b.val + (i.val + 1) % 3 := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro x
    have hx := x.isLt
    have h1 : key n s i.val (3 * x.val + (i.val + 1) % 3) < s :=
      key_lt_s hi (by omega) (by omega)
    have h2 : s ≤ key n s i.val p.val := key_ge_s hp
    show key n s i.val (3 * x.val + (i.val + 1) % 3) < key n s i.val p.val
    omega

theorem L2 {n s : ℕ} (hsn : 3 * s ≤ n) (i p : Fin n) (hi : i.val < 3 * s)
    (hp : ¬ (p.val < 3 * s ∧ p.val % 3 = (i.val + 1) % 3))
    (hp' : ¬ (p.val < 3 * s ∧ p.val % 3 = (i.val + 2) % 3)) :
    2 * s ≤ ((prof n s i) p).val := by
  refine inj_le_rank (fun j : Fin n => key n s i.val j.val) p
    (fun e : Fin (2 * s) =>
      (⟨3 * (e.val / 2) + (i.val + 1 + e.val % 2) % 3, by have := e.isLt; omega⟩ : Fin n)) ?_ ?_
  · intro a b h
    have h' : 3 * (a.val / 2) + (i.val + 1 + a.val % 2) % 3 =
        3 * (b.val / 2) + (i.val + 1 + b.val % 2) % 3 := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro e
    have he := e.isLt
    have h1 : key n s i.val (3 * (e.val / 2) + (i.val + 1 + e.val % 2) % 3) < 2 * s :=
      key_lt_2s hi (by omega) (by omega)
    have h2 : 2 * s ≤ key n s i.val p.val := key_ge_2s hp hp'
    show key n s i.val (3 * (e.val / 2) + (i.val + 1 + e.val % 2) % 3) < key n s i.val p.val
    omega

/-! ### Named agents -/

def el (n : ℕ) (i : Fin n) (a : ℕ) : Fin n := if h : a < n then ⟨a, h⟩ else i

theorem el_val {n : ℕ} (i : Fin n) (a : ℕ) (h : a < n) : (el n i a).val = a := by
  unfold el; rw [dif_pos h]

def jd (n s : ℕ) (i : Fin n) (d : ℕ) : Fin n :=
  el n i (3 * cyc s d (i.val / 3) + (i.val + 2) % 3)

def ad (n s : ℕ) (i : Fin n) (y d : ℕ) : Fin n :=
  el n i (3 * cyc s d y + i.val % 3)

def bk (n : ℕ) (i : Fin n) (y : ℕ) : Fin n := el n i (3 * y + (i.val + 1) % 3)

theorem jd_val {n s : ℕ} (i : Fin n) (d : ℕ) (hsn : 3 * s ≤ n) (hi : i.val < 3 * s) :
    (jd n s i d).val = 3 * cyc s d (i.val / 3) + (i.val + 2) % 3 := by
  have h := cyc_lt s d (i.val / 3) (by omega)
  exact el_val i _ (by omega)

theorem ad_val {n s : ℕ} (i : Fin n) (y d : ℕ) (hsn : 3 * s ≤ n) (hy : y < s) :
    (ad n s i y d).val = 3 * cyc s d y + i.val % 3 := by
  have h := cyc_lt s d y hy
  exact el_val i _ (by omega)

theorem bk_val {n s : ℕ} (i : Fin n) (y : ℕ) (hsn : 3 * s ≤ n) (hy : y < s) :
    (bk n i y).val = 3 * y + (i.val + 1) % 3 :=
  el_val i _ (by omega)

def code (i v : ℕ) : ℕ := 2 * (v / 3) + (v + 2 * i) % 3 / 2

theorem code_inj {i v w : ℕ} (hv : v % 3 ≠ (i + 1) % 3) (hw : w % 3 ≠ (i + 1) % 3)
    (h : code i v = code i w) : v = w := by
  have h1 : (v + 2 * i) % 3 = 0 ∨ (v + 2 * i) % 3 = 2 := by omega
  have h2 : (w + 2 * i) % 3 = 0 ∨ (w + 2 * i) % 3 = 2 := by omega
  unfold code at h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h <;> omega

theorem code_lt {i v s : ℕ} (hv : v < 3 * s) : code i v < 2 * s := by
  unfold code; omega

/-! ### Clause 1 -/

theorem no_stable (n t s : ℕ) (ht : 1 ≤ t) (hs : s = 2 * t - 1) (hsn : 3 * s + 2 ≤ n)
    (m : Fin n → Fin n) (hst : Stable (prof n s) t m) : False := by
  obtain ⟨hm1, hstab⟩ := hst
  have hne : ∀ v, m v ≠ v := fun v => (hm1 v).1
  have hinv : ∀ v, m (m v) = v := fun v => (hm1 v).2
  have hmi : ∀ v w : Fin n, m v = w → m w = v := by
    intro v w h; rw [← h, hinv]
  have hminj : ∀ v w : Fin n, m v = m w → v = w := by
    intro v w h
    have h2 := congrArg m h
    rwa [hinv, hinv] at h2
  -- Step 0: a core agent matched outside its two neighbouring groups
  obtain ⟨i, hi, hsad1, hsad2⟩ : ∃ i : Fin n, i.val < 3 * s ∧
      ¬ ((m i).val < 3 * s ∧ (m i).val % 3 = (i.val + 1) % 3) ∧
      ¬ ((m i).val < 3 * s ∧ (m i).val % 3 = (i.val + 2) % 3) := by
    by_contra hno
    have hcore : ∀ v : Fin n, v.val < 3 * s → (m v).val < 3 * s := by
      intro v hv
      by_contra h
      exact hno ⟨v, hv, fun h' => h h'.1, fun h' => h h'.1⟩
    obtain ⟨top, htop⟩ : ∃ top : Fin n, top.val = 3 * s := ⟨⟨3 * s, by omega⟩, rfl⟩
    have hsum : ∑ _v ∈ Finset.Iio top, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun a _ => m a) ?_ ?_ ?_ ?_
      · intro a _; decide
      · intro a _ _; exact hne a
      · intro a ha
        have ha' : a < top := Finset.mem_Iio.mp ha
        have ha2 : a.val < top.val := ha'
        have ha3 : (m a).val < top.val := by
          rw [htop]
          exact hcore a (by omega)
        exact Finset.mem_Iio.mpr ha3
      · intro a _; exact hinv a
    rw [Finset.sum_const, Fin.card_Iio, nsmul_one] at hsum
    have h2 : 2 ∣ top.val := (ZMod.natCast_eq_zero_iff _ _).mp hsum
    omega
  have hx : i.val / 3 < s := by omega
  have hjv : ∀ d, (jd n s i d).val = 3 * cyc s d (i.val / 3) + (i.val + 2) % 3 :=
    fun d => jd_val i d (by omega) hi
  have hjlt : ∀ d, cyc s d (i.val / 3) < s := fun d => cyc_lt s d _ hx
  have hL2i := L2 (s := s) (by omega) i (m i) hi hsad1 hsad2
  -- Step 1
  have hC : ∀ d, d < t →
      (m (jd n s i d)).val < 3 * s ∧ (m (jd n s i d)).val % 3 = i.val % 3 := by
    intro d hd
    have hj := hjv d
    have hclt := hjlt d
    by_contra hcon
    have hL := L1 (s := s) (by omega) (jd n s i d) (m (jd n s i d)) (by omega) (by omega)
    have hU1 := U1 (jd n s i d) i (cyc s d (i.val / 3)) (i.val / 3) (by omega) hi (by omega)
      (by omega) rfl
    have hU2 := U2 i (jd n s i d) (i.val / 3) (cyc s d (i.val / 3)) hi (by omega) (by omega)
      rfl (by omega)
    have hcc := cyc_cyc s d (i.val / 3) (by omega) hx
    rw [hcc] at hU1 hU2
    refine hstab i (jd n s i d) ?_ ?_ ⟨by omega, by omega⟩
    · intro h
      have h' := congrArg Fin.val h
      omega
    · intro h
      have h' := congrArg Fin.val h
      omega
  -- Step 2
  have hB : ∀ k : Fin n, k.val < 3 * s → k.val % 3 = (i.val + 1) % 3 →
      (m k).val < 3 * s ∧ (m k).val % 3 ≠ k.val % 3 := by
    intro k hk hk3
    by_contra hcon
    have hy : k.val / 3 < s := by omega
    have hLk := L2 (s := s) (by omega) k (m k) hk (by omega) (by omega)
    have hav : ∀ d, (ad n s i (k.val / 3) d).val = 3 * cyc s d (k.val / 3) + i.val % 3 :=
      fun d => ad_val i _ d (by omega) hy
    have halt : ∀ d, cyc s d (k.val / 3) < s := fun d => cyc_lt s d _ hy
    obtain ⟨d, hd, hma⟩ : ∃ d, d < t ∧ ¬ ((m (ad n s i (k.val / 3) d)).val < 3 * s ∧
        (m (ad n s i (k.val / 3) d)).val % 3 = (i.val + 1) % 3) := by
      by_contra hall
      have hall' : ∀ d, d < t → ((m (ad n s i (k.val / 3) d)).val < 3 * s ∧
          (m (ad n s i (k.val / 3) d)).val % 3 = (i.val + 1) % 3) := by
        intro d hd
        by_contra h
        exact hall ⟨d, hd, h⟩
      have hpg := pigeon s
        (Sum.elim (fun _ : Unit => i.val / 3)
          (Sum.elim (fun d : Fin t => (m (jd n s i d.val)).val / 3)
            (fun d : Fin t => cyc s d.val (k.val / 3)))) ?_ ?_
      · simp at hpg
        omega
      · refine Function.Injective.sumElim (fun _ _ _ => rfl)
          (Function.Injective.sumElim ?_ ?_ ?_) ?_
        · intro d d' h
          have h' : (m (jd n s i d.val)).val / 3 = (m (jd n s i d'.val)).val / 3 := h
          have h1 := hC d.val d.isLt
          have h2 := hC d'.val d'.isLt
          have h3 : m (jd n s i d.val) = m (jd n s i d'.val) := Fin.ext (by omega)
          have h4 := congrArg Fin.val (hminj _ _ h3)
          rw [hjv, hjv] at h4
          have hd := d.isLt
          have hd' := d'.isLt
          exact Fin.ext (cyc_inj s d.val d'.val (i.val / 3) (by omega) (by omega) hx (by omega))
        · intro d d' h
          have h' : cyc s d.val (k.val / 3) = cyc s d'.val (k.val / 3) := h
          have hd := d.isLt
          have hd' := d'.isLt
          exact Fin.ext (cyc_inj s d.val d'.val (k.val / 3) (by omega) (by omega) hy h')
        · intro d d' h
          have h' : (m (jd n s i d.val)).val / 3 = cyc s d'.val (k.val / 3) := h
          have h1 := hC d.val d.isLt
          have h2 := hall' d'.val d'.isLt
          have h5 := hav d'.val
          have h3 : m (jd n s i d.val) = ad n s i (k.val / 3) d'.val := Fin.ext (by omega)
          have h4 := hmi _ _ h3
          rw [h4] at h2
          have h6 := hjv d.val
          omega
        · rintro u (d | d) h
          · have h' : i.val / 3 = (m (jd n s i d.val)).val / 3 := h
            have h1 := hC d.val d.isLt
            have h3 : m (jd n s i d.val) = i := Fin.ext (by omega)
            have h4 := hmi _ _ h3
            have h6 := hjv d.val
            have h7 := hjlt d.val
            have h8 := congrArg Fin.val h4
            omega
          · have h' : i.val / 3 = cyc s d.val (k.val / 3) := h
            have h2 := hall' d.val d.isLt
            have h5 := hav d.val
            have h3 : ad n s i (k.val / 3) d.val = i := Fin.ext (by omega)
            rw [h3] at h2
            omega
      · rintro (u | d | d)
        · exact hx
        · have h1 := hC d.val d.isLt
          show (m (jd n s i d.val)).val / 3 < s
          omega
        · exact halt d.val
    have ha := hav d
    have hal := halt d
    have hL := L1 (s := s) (by omega) (ad n s i (k.val / 3) d) (m (ad n s i (k.val / 3) d)) (by omega)
      (by omega)
    have hU1 := U1 (ad n s i (k.val / 3) d) k (cyc s d (k.val / 3)) (k.val / 3) (by omega) hk
      (by omega) (by omega) rfl
    have hU2 := U2 k (ad n s i (k.val / 3) d) (k.val / 3) (cyc s d (k.val / 3)) hk (by omega)
      (by omega) rfl (by omega)
    have hcc := cyc_cyc s d (k.val / 3) (by omega) hy
    rw [hcc] at hU1 hU2
    refine hstab k (ad n s i (k.val / 3) d) ?_ ?_ ⟨by omega, by omega⟩
    · intro h
      have h' := congrArg Fin.val h
      omega
    · intro h
      have h' := congrArg Fin.val h
      omega
  -- Step 3
  have hbv : ∀ y : Fin s, (bk n i y.val).val = 3 * y.val + (i.val + 1) % 3 :=
    fun y => bk_val i y.val (by omega) y.isLt
  have hBy : ∀ y : Fin s, (m (bk n i y.val)).val < 3 * s ∧
      (m (bk n i y.val)).val % 3 ≠ (i.val + 1) % 3 := by
    intro y
    have h1 := hbv y
    have hy := y.isLt
    have h2 := hB (bk n i y.val) (by omega) (by omega)
    omega
  have hpg := pigeon (2 * s)
    (Sum.elim (fun _ : Unit => code i.val i.val)
      (Sum.elim (fun d : Fin t => code i.val (m (jd n s i d.val)).val)
        (Sum.elim (fun d : Fin t => code i.val (jd n s i d.val).val)
          (fun y : Fin s => code i.val (m (bk n i y.val)).val)))) ?_ ?_
  · simp at hpg
    omega
  · refine Function.Injective.sumElim (fun _ _ _ => rfl)
      (Function.Injective.sumElim ?_ (Function.Injective.sumElim ?_ ?_ ?_) ?_) ?_
    · intro d d' h
      have h' : code i.val (m (jd n s i d.val)).val = code i.val (m (jd n s i d'.val)).val := h
      have h1 := hC d.val d.isLt
      have h2 := hC d'.val d'.isLt
      have h3 : m (jd n s i d.val) = m (jd n s i d'.val) :=
        Fin.ext (code_inj (by omega) (by omega) h')
      have h4 := congrArg Fin.val (hminj _ _ h3)
      rw [hjv, hjv] at h4
      have hd := d.isLt
      have hd' := d'.isLt
      exact Fin.ext (cyc_inj s d.val d'.val (i.val / 3) (by omega) (by omega) hx (by omega))
    · intro d d' h
      have h' : code i.val (jd n s i d.val).val = code i.val (jd n s i d'.val).val := h
      have h1 := hjv d.val
      have h2 := hjv d'.val
      have h4 : (jd n s i d.val).val = (jd n s i d'.val).val :=
        code_inj (by omega) (by omega) h'
      have hd := d.isLt
      have hd' := d'.isLt
      exact Fin.ext (cyc_inj s d.val d'.val (i.val / 3) (by omega) (by omega) hx (by omega))
    · intro y y' h
      have h' : code i.val (m (bk n i y.val)).val = code i.val (m (bk n i y'.val)).val := h
      have h1 := hBy y
      have h2 := hBy y'
      have h3 : m (bk n i y.val) = m (bk n i y'.val) :=
        Fin.ext (code_inj (by omega) (by omega) h')
      have h4 := congrArg Fin.val (hminj _ _ h3)
      rw [hbv, hbv] at h4
      exact Fin.ext (by omega)
    · intro d y h
      have h' : code i.val (jd n s i d.val).val = code i.val (m (bk n i y.val)).val := h
      have h1 := hjv d.val
      have h2 := hBy y
      have h3 : m (bk n i y.val) = jd n s i d.val :=
        Fin.ext (code_inj (by omega) (by omega) h'.symm)
      have h4 := congrArg Fin.val (hmi _ _ h3)
      have h5 := hC d.val d.isLt
      have h6 := hbv y
      omega
    · rintro d (d' | y) h
      · have h' : code i.val (m (jd n s i d.val)).val = code i.val (jd n s i d'.val).val := h
        have h1 := hC d.val d.isLt
        have h2 := hjv d'.val
        have h3 : (m (jd n s i d.val)).val = (jd n s i d'.val).val :=
          code_inj (by omega) (by omega) h'
        omega
      · have h' : code i.val (m (jd n s i d.val)).val = code i.val (m (bk n i y.val)).val := h
        have h1 := hC d.val d.isLt
        have h2 := hBy y
        have h3 : m (jd n s i d.val) = m (bk n i y.val) :=
          Fin.ext (code_inj (by omega) (by omega) h')
        have h4 := congrArg Fin.val (hminj _ _ h3)
        have h5 := hjv d.val
        have h6 := hbv y
        omega
    · rintro u (d | d | y) h
      · have h' : code i.val i.val = code i.val (m (jd n s i d.val)).val := h
        have h1 := hC d.val d.isLt
        have h3 : m (jd n s i d.val) = i := Fin.ext (code_inj (by omega) (by omega) h'.symm)
        have h4 := congrArg Fin.val (hmi _ _ h3)
        have h6 := hjv d.val
        have h7 := hjlt d.val
        omega
      · have h' : code i.val i.val = code i.val (jd n s i d.val).val := h
        have h1 := hjv d.val
        have h3 : i.val = (jd n s i d.val).val := code_inj (by omega) (by omega) h'
        omega
      · have h' : code i.val i.val = code i.val (m (bk n i y.val)).val := h
        have h1 := hBy y
        have h3 : m (bk n i y.val) = i := Fin.ext (code_inj (by omega) (by omega) h'.symm)
        have h4 := congrArg Fin.val (hmi _ _ h3)
        have h6 := hbv y
        have hy := y.isLt
        omega
  · rintro (u | d | d | y)
    · exact code_lt hi
    · exact code_lt (hC d.val d.isLt).1
    · have h1 := hjv d.val
      have h2 := hjlt d.val
      exact code_lt (by omega)
    · exact code_lt (hBy y).1

theorem clause1 (n t : ℕ) (ht : 1 ≤ t) (h8 : 8 * t ≤ n + 2) :
    ∃ r : Profile n, Valid r ∧ ¬ ∃ m, Stable r t m := by
  refine ⟨prof n (2 * t - 1), prof_valid n _, ?_⟩
  rintro ⟨m, hm⟩
  exact no_stable n t (2 * t - 1) ht rfl (by omega) m hm

/-! ### Clause 2 -/

theorem clause2 (n : ℕ) (hn : Even n) (r : Profile n) : ∃ m, Stable r (n / 2) m := by
  classical
  obtain ⟨c, hc⟩ := hn
  let P : (Fin n → Fin n) → Prop := fun m => ∀ i, m i ≠ i ∧ m (m i) = i
  let G : (Fin n → Fin n) → Finset (Fin n) := fun m =>
    Finset.univ.filter (fun v => ((r v) (m v)).val < n / 2 ∧ ((r (m v)) v).val < n / 2)
  have hne : (Finset.univ.filter P).Nonempty := by
    refine ⟨fun v => ⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by
      have := v.isLt
      split_ifs <;> omega⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro i
    constructor
    · intro h
      have h' := congrArg Fin.val h
      simp only at h'
      split_ifs at h' <;> omega
    · apply Fin.ext
      simp only
      split_ifs <;> omega
  obtain ⟨m, hmP, hmax⟩ :=
    Finset.exists_max_image (Finset.univ.filter P) (fun m => (G m).card) hne
  have hP : ∀ i, m i ≠ i ∧ m (m i) = i := (Finset.mem_filter.mp hmP).2
  refine ⟨m, hP, ?_⟩
  intro i j hij hmij hblk
  obtain ⟨hb1, hb2⟩ := hblk
  have hinv : ∀ v, m (m v) = v := fun v => (hP v).2
  have hri := ((r i) (m i)).isLt
  have hrj := ((r j) (m j)).isLt
  -- the swapped matching
  let σ : Equiv.Perm (Fin n) := Equiv.swap (m i) j
  let m' : Fin n → Fin n := fun v => σ (m (σ v))
  have hσσ : ∀ v, σ (σ v) = v := fun v => Equiv.swap_apply_self _ _ v
  have hP' : m' ∈ Finset.univ.filter P := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro v
    constructor
    · intro h
      have h1 : σ (σ (m (σ v))) = σ v := congrArg σ h
      rw [hσσ] at h1
      exact (hP (σ v)).1 h1
    · show σ (m (σ (σ (m (σ v))))) = v
      rw [hσσ, hinv, hσσ]
  have hm'i : m' i = j := by
    show σ (m (σ i)) = j
    have h1 : σ i = i := Equiv.swap_apply_of_ne_of_ne (fun h => (hP i).1 h.symm) hij
    rw [h1]
    exact Equiv.swap_apply_left _ _
  have hsub : G m ⊆ G m' := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := (Finset.mem_filter.mp hv).2
    have hvi : v ≠ i := by rintro rfl; omega
    have hvj : v ≠ j := by rintro rfl; omega
    have hvmi : v ≠ m i := by
      rintro rfl
      rw [hinv] at hv2
      omega
    have hvmj : v ≠ m j := by
      rintro rfl
      rw [hinv] at hv2
      omega
    have h1 : σ v = v := Equiv.swap_apply_of_ne_of_ne hvmi hvj
    have h2 : σ (m v) = m v := by
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
      · intro h
        have h3 := congrArg m h
        rw [hinv, hinv] at h3
        exact hvi h3
      · intro h
        have h3 := congrArg m h
        rw [hinv] at h3
        exact hvmj h3
    have h3 : m' v = m v := by
      show σ (m (σ v)) = m v
      rw [h1, h2]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [h3]
    exact ⟨hv1, hv2⟩
  have hi' : i ∈ G m' := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hm'i]
    constructor <;> omega
  have hi : i ∉ G m := by
    intro h
    have h1 := (Finset.mem_filter.mp h).2.1
    omega
  have hlt : (G m).card < (G m').card :=
    Finset.card_lt_card ⟨hsub, fun h => hi (h hi')⟩
  have := hmax m' hP'
  omega

end MO149459

theorem OMA.solution : type_of% @OMA.S_mo_149459.main := by
  refine ⟨fun n t _ ht h8 => MO149459.clause1 n t ht h8,
    fun n hn r _ => MO149459.clause2 n hn r, fun n t r m => ?_⟩
  unfold OMA.S_mo_149459.solutions
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ m)
