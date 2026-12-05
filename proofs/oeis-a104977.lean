import OMAStatements.S_oeis_a104977

-- Problem: oeis-a104977
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a104977.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.RingTheory.PowerSeries.Expand

namespace A104977

open OMA.S_oeis_a104977

private def goodParts (u : Finset ℕ) : Prop :=
  ∀ x ∈ u, (u.filter (· < x)).sum id ≤ x

private def positiveParts (u : Finset ℕ) : Prop :=
  ∀ x ∈ u, 0 < x

private def exactParts (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter
    (fun s => s.sum id = n ∧ ∀ x ∈ s, (s.filter (· < x)).sum id ≤ x)

private def boundedParts (j : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 j).powerset.filter
    (fun s => s.sum id ≤ j ∧ ∀ x ∈ s, (s.filter (· < x)).sum id ≤ x)

private lemma le_parts_sum {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    x ≤ s.sum id :=
  Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hx

private lemma mem_exactParts {u : Finset ℕ} {n : ℕ} :
    u ∈ exactParts n ↔ positiveParts u ∧ u.sum id = n ∧ goodParts u := by
  simp only [exactParts, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hu, hs, hg⟩
    exact ⟨fun x hx => (Finset.mem_Icc.mp (hu hx)).1, hs, hg⟩
  · rintro ⟨hp, hs, hg⟩
    exact ⟨fun x hx => Finset.mem_Icc.mpr ⟨hp x hx, hs ▸ le_parts_sum hx⟩, hs, hg⟩

private lemma mem_boundedParts {u : Finset ℕ} {j : ℕ} :
    u ∈ boundedParts j ↔ positiveParts u ∧ u.sum id ≤ j ∧ goodParts u := by
  simp only [boundedParts, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hu, hs, hg⟩
    exact ⟨fun x hx => (Finset.mem_Icc.mp (hu hx)).1, hs, hg⟩
  · rintro ⟨hp, hs, hg⟩
    exact ⟨fun x hx => Finset.mem_Icc.mpr ⟨hp x hx, (le_parts_sum hx).trans hs⟩, hs, hg⟩

private lemma bounded_succ (j : ℕ) :
    (boundedParts (j+1)).card = (boundedParts j).card + nonSquash (j+1) := by
  have heq : boundedParts (j+1) = boundedParts j ∪ exactParts (j+1) := by
    ext u
    simp only [Finset.mem_union, mem_boundedParts, mem_exactParts]
    grind
  have hd : Disjoint (boundedParts j) (exactParts (j+1)) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h₁ := (mem_boundedParts.mp hu).2.1
    have h₂ := (mem_exactParts.mp hv).2.1
    omega
  exact heq ▸ Finset.card_union_of_disjoint hd

private def tails (n : ℕ) : Finset (Finset ℕ) :=
  (boundedParts (n / 2)).filter (fun u => n - u.sum id ∉ u)

private lemma tail_bounds {n : ℕ} {u : Finset ℕ} (hu : u ∈ tails n) :
    positiveParts u ∧ u.sum id ≤ n / 2 ∧ goodParts u ∧
      n-u.sum id ∉ u ∧ ∀ x ∈ u, x < n-u.sum id := by
  obtain ⟨hb, hnm⟩ := Finset.mem_filter.mp hu
  obtain ⟨hp, hs, hg⟩ := mem_boundedParts.mp hb
  refine ⟨hp, hs, hg, hnm, ?_⟩
  intro x hx
  have hle := le_parts_sum hx
  have hne : x ≠ n - u.sum id := fun h => hnm (h ▸ hx)
  omega

private lemma tails_card {n : ℕ} (hn : 0 < n) : (tails n).card = nonSquash n := by
  change (tails n).card = (exactParts n).card
  apply Finset.card_bij (fun u _ => insert (n - u.sum id) u)
  · intro u hu
    obtain ⟨hp, hs, hg, hnm, hlt⟩ := tail_bounds hu
    apply mem_exactParts.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxu
      · omega
      · exact hp x hxu
    · rw [Finset.sum_insert hnm]
      change n-u.sum id + u.sum id = n
      omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxu
      · have hfilter :
            ((insert (n-u.sum id) u).filter (· < n-u.sum id)) = u := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hy, hy'⟩
            · omega
            · exact hy
          · exact fun hy => ⟨Or.inr hy, hlt y hy⟩
        rw [hfilter]
        omega
      · have hfilter : ((insert (n-u.sum id) u).filter (· < x)) = u.filter (· < x) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert]
          have hxlt := hlt x hxu
          grind
        rw [hfilter]
        exact hg x hxu
  · intro u hu v hv he
    obtain ⟨_, _, _, hnu, hlu⟩ := tail_bounds hu
    obtain ⟨_, _, _, hnv, hlv⟩ := tail_bounds hv
    have h₁ : n-u.sum id ∈ insert (n-v.sum id) v := he ▸ Finset.mem_insert_self _ _
    have h₂ : n-v.sum id ∈ insert (n-u.sum id) u := he.symm ▸ Finset.mem_insert_self _ _
    have hm : n-u.sum id = n-v.sum id := by
      rcases Finset.mem_insert.mp h₁ with h | h
      · exact h
      rcases Finset.mem_insert.mp h₂ with h' | h'
      · exact h'.symm
      have := hlu _ h'
      have := hlv _ h
      omega
    rw [← hm] at he hnv
    simpa only [Finset.erase_insert hnu, Finset.erase_insert hnv] using
      congrArg (fun t : Finset ℕ => t.erase (n-u.sum id)) he
  · intro w hw
    obtain ⟨hp, hs, hg⟩ := mem_exactParts.mp hw
    have hne : w.Nonempty := by
      by_contra! h
      simp [h] at hs
      omega
    let p := w.max' hne
    let u := w.erase p
    have hpm : p ∈ w := w.max'_mem hne
    have hpn : p ∉ u := Finset.notMem_erase _ _
    have hmax (x : ℕ) (hx : x ∈ w) : x ≤ p := w.le_max' x hx
    have hsum : u.sum id + p = n := (Finset.sum_erase_add w id hpm).trans hs
    have hparts : w.filter (· < p) = u := by
      ext x
      simp only [Finset.mem_filter, u, Finset.mem_erase]
      constructor
      · rintro ⟨hw',hlt⟩
        exact ⟨ne_of_lt hlt, hw'⟩
      · rintro ⟨hne', hw'⟩
        exact ⟨hw', lt_of_le_of_ne (hmax x hw') hne'⟩
    have hu_le : u.sum id ≤ p := hparts ▸ hg p hpm
    have hdiff : n-u.sum id = p := by omega
    refine ⟨u, Finset.mem_filter.mpr ⟨mem_boundedParts.mpr ⟨?_, by omega, ?_⟩, hdiff ▸ hpn⟩, ?_⟩
    · exact fun x hx => hp x (Finset.mem_of_mem_erase hx)
    · intro x hx
      have hxw := Finset.mem_of_mem_erase hx
      have hxle := hmax x hxw
      have hf : u.filter (· < x) = w.filter (· < x) := by
        ext y
        simp only [Finset.mem_filter, u, Finset.mem_erase]
        grind
      rw [hf]
      exact hg x hxw
    · rw [hdiff]
      exact Finset.insert_erase hpm

private lemma odd_parts_card (j : ℕ) : nonSquash (2*j+1) = (boundedParts j).card := by
  have heq : tails (2*j+1) = boundedParts j := by
    ext u
    simp only [tails, Finset.mem_filter, show (2*j+1)/2 = j by omega, and_iff_left_iff_imp]
    intro hu hx
    have hs := (mem_boundedParts.mp hu).2.1
    have := le_parts_sum hx
    omega
  rw [← tails_card (by omega : 0 < 2*j+1), heq]

private lemma even_parts_card (j : ℕ) (hj : 0 < j) :
    nonSquash (2*j) + 1 = (boundedParts j).card := by
  have hsing : {j} ∈ boundedParts j := by
    apply mem_boundedParts.mpr
    refine ⟨by simpa [positiveParts] using hj, by simp, ?_⟩
    intro x hx
    have hxj : x = j := Finset.mem_singleton.mp hx
    subst x
    have hem : ({j} : Finset ℕ).filter (· < j) = ∅ := by
      ext y
      simp <;> omega
    rw [hem]
    simp
  have heq : tails (2*j) = (boundedParts j).erase {j} := by
    ext u
    simp only [tails, Finset.mem_filter, show (2*j)/2 = j by omega, Finset.mem_erase]
    constructor
    · rintro ⟨hb, hn⟩
      refine ⟨?_, hb⟩
      rintro rfl
      simp [show 2*j-j = j by omega] at hn
    · rintro ⟨hne, hb⟩
      refine ⟨hb, ?_⟩
      intro hx
      obtain ⟨hp, hs, hg⟩ := mem_boundedParts.mp hb
      have hle := le_parts_sum hx
      have hsum : u.sum id = j := by omega
      rw [hsum, show 2*j-j = j by omega] at hx
      have hm : j ∈ u := hx
      have hz := Finset.sum_erase_add u id hm
      change (u.erase j).sum id + j = u.sum id at hz
      have hzero : (u.erase j).sum id = 0 := by omega
      apply hne
      ext x
      constructor
      · intro hxu
        apply Finset.mem_singleton.mpr
        by_contra hneq
        have herase : x ∈ u.erase j := Finset.mem_erase.mpr ⟨hneq, hxu⟩
        have := hp x hxu
        have := le_parts_sum herase
        omega
      · simpa using fun h : x = j => h ▸ hm
  rw [← tails_card (by omega : 0 < 2*j), heq]
  exact Finset.card_erase_add_one hsing

theorem b_first : b 1 = -1 := by decide

theorem b_pair_sum (j : ℕ) (hj : 0 < j) : b (2*j) + b (2*j-1) = 0 := by
  have he := even_parts_card j hj
  have ho := odd_parts_card j
  have hkey : nonSquash (2*j+1) = nonSquash (2*j)+1 := by omega
  simp only [b, A090678, show 2*j-1+1 = 2*j by omega, hkey]
  rcases Nat.mod_two_eq_zero_or_one (nonSquash (2*j)) with h | h
  · norm_num [h, show (nonSquash (2*j)+1)%2 = 1 by omega]
  · norm_num [h, show (nonSquash (2*j)+1)%2 = 0 by omega]

theorem b_pair_mul (j : ℕ) (hj : 0 < j) : b (2*j) * b (2*j+1) = -b j := by
  have he := even_parts_card (j+1) (by omega)
  have ho := odd_parts_card j
  have hs := bounded_succ j
  rw [show 2*(j+1) = 2*j+1+1 by omega] at he
  simp only [b, A090678]
  rcases Nat.mod_two_eq_zero_or_one (nonSquash (2*j+1)) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one (nonSquash (j+1)) with h' | h'
  · norm_num [h, h', show nonSquash (2*j+1+1)%2 = 1 by omega]
  · norm_num [h, h', show nonSquash (2*j+1+1)%2 = 0 by omega]
  · norm_num [h, h', show nonSquash (2*j+1+1)%2 = 0 by omega]
  · norm_num [h, h', show nonSquash (2*j+1+1)%2 = 1 by omega]

end A104977

namespace A104977

open OMA.S_oeis_a104977 PowerSeries

private abbrev Series := PowerSeries ℚ

theorem cf_constant (m k : ℕ) : constantCoeff (cf m k) = 1 := by
  cases k <;> simp [cf]

private theorem inverse_expand (f : Series) (hf : constantCoeff f = 1) :
    expand 2 (by decide) f⁻¹ = (expand 2 (by decide) f)⁻¹ := by
  apply (eq_inv_iff_mul_eq_one (by simp [hf])).2
  rw [← map_mul, PowerSeries.inv_mul_cancel f (by simp [hf]), map_one]

private theorem tail_inverse (f e v : Series) (hf : constantCoeff f = 1)
    (he : constantCoeff e = 1) (hv : constantCoeff v = 0) (h : f + v = e) :
    (1 + v * f⁻¹)⁻¹ = 1 - v * e⁻¹ := by
  have hf' := PowerSeries.mul_inv_cancel f (by simp [hf])
  have he' := PowerSeries.mul_inv_cancel e (by simp [he])
  apply (inv_eq_iff_mul_eq_one (by simp [hv])).2
  calc
    (1 - v * e⁻¹) * (1 + v * f⁻¹) =
        (e * e⁻¹ - v * e⁻¹) * (f * f⁻¹ + v * f⁻¹) := by rw [hf', he']
    _ = (e - v) * (f + v) * f⁻¹ * e⁻¹ := by ring
    _ = (f * f⁻¹) * (e * e⁻¹) := by rw [show e - v = f by rw [← h]; ring, h]; ring
    _ = 1 := by rw [hf', he', one_mul]

section

variable (hs : ∀ j : ℕ, 1 ≤ j → b (2*j) + b (2*j-1) = 0)
variable (hp : ∀ j : ℕ, 1 ≤ j → b (2*j) * b (2*j+1) = -b j)

include hs hp

theorem contracted_tail (t j : ℕ) (hj : 1 ≤ j) :
    cf (2*j) (2*t+1) + C (b (2*j-1)) * X = expand 2 (by decide) (cf j t) := by
  induction t generalizing j with
  | zero =>
    have hz : (C (b (2*j)) : Series) + C (b (2*j-1)) = 0 := by
      rw [← map_add, hs j hj, map_zero]
    simp only [cf, map_one]
    rw [show (1 : Series)⁻¹ = 1 by apply (inv_eq_iff_mul_eq_one (by simp)).2; simp]
    linear_combination X * hz
  | succ t ih =>
    let f := cf (2*(j+1)) (2*t+1)
    let e := expand 2 (by decide) (cf (j+1) t)
    have hfe : f + C (b (2*j+1)) * X = e := by
      simpa only [f, e, show 2*(j+1)-1 = 2*j+1 by omega] using ih (j+1) (by omega)
    have hi := tail_inverse f e (C (b (2*j+1)) * X) (cf_constant ..)
      (by simp [e, cf_constant]) (by simp) hfe
    have hz : (C (b (2*j)) : Series) + C (b (2*j-1)) = 0 := by
      rw [← map_add, hs j hj, map_zero]
    have hprod : (C (b (2*j)) : Series) * C (b (2*j+1)) = -C (b j) := by
      rw [← map_mul, hp j hj, map_neg]
    rw [show 2*(t+1)+1 = (2*t+1)+1+1 by omega, cf, cf, cf,
      show 2*j+1+1 = 2*(j+1) by omega]
    change 1 + C (b (2*j)) * X * (1 + C (b (2*j+1)) * X * f⁻¹)⁻¹ +
      C (b (2*j-1)) * X = _
    conv_rhs => rw [cf]
    rw [hi, map_add, map_one, map_mul, map_mul, expand_C, expand_X,
      inverse_expand _ (cf_constant ..)]
    change _ = 1 + C (b j) * X ^ 2 * e⁻¹
    linear_combination X * hz - X ^ 2 * e⁻¹ * hprod

theorem contracted_inverse (h1 : b 1 = -1) (t : ℕ) :
    (cf 1 (2*t+2))⁻¹ = 1 + X * expand 2 (by decide) (cf 1 t)⁻¹ := by
  let f := cf 2 (2*t+1)
  let e := expand 2 (by decide) (cf 1 t)
  have h := contracted_tail hs hp t 1 (by omega)
  have hi := tail_inverse f e (C (b 1) * X) (cf_constant ..)
    (by simp [e, cf_constant]) (by simp) h
  change (1 + C (b 1) * X * f⁻¹)⁻¹ = _
  rw [hi, inverse_expand _ (cf_constant ..), h1]
  simp [e]

end

theorem inverse_precision {f g : Series} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) {n : ℕ} (h : X ^ n ∣ f - g) :
    X ^ n ∣ f⁻¹ - g⁻¹ := by
  obtain ⟨r, hr⟩ := h
  refine ⟨-r * f⁻¹ * g⁻¹, ?_⟩
  calc
    f⁻¹ - g⁻¹ = f⁻¹ * (g * g⁻¹) - g⁻¹ * (f * f⁻¹) := by
      rw [PowerSeries.mul_inv_cancel f (by simp [hf]), PowerSeries.mul_inv_cancel g (by simp [hg])]
      ring
    _ = -(f-g) * f⁻¹ * g⁻¹ := by ring
    _ = _ := by rw [hr]; ring

theorem depth_precision (n m k l : ℕ) (hk : n ≤ k) (hl : n ≤ l) :
    (X : Series) ^ (n+1) ∣ cf m k - cf m l := by
  induction n generalizing m k l with
  | zero => simp [X_dvd_iff, cf_constant]
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    obtain ⟨r, hr⟩ := inverse_precision (cf_constant (m+1) k) (cf_constant (m+1) l)
      (ih (m+1) k l (by omega) (by omega))
    refine ⟨C (b m) * r, ?_⟩
    simp only [cf]
    calc
      _ = C (b m) * X * ((cf (m+1) k)⁻¹ - (cf (m+1) l)⁻¹) := by ring
      _ = _ := by rw [hr, pow_succ (X : Series) (n+1)]; ring

private theorem coeff_agree {f g : Series} {n : ℕ} (h : X ^ (n+1) ∣ f-g) :
    coeff n f = coeff n g := by
  have he := X_pow_dvd_iff.mp h n (by omega)
  simpa using sub_eq_zero.mp (by simpa only [map_sub] using he)

private theorem den_zero : coeff 0 den = 1 := by simp [den]
private theorem den_const : constantCoeff den = 1 := by
  simpa only [coeff_zero_eq_constantCoeff_apply] using den_zero

private theorem den_odd (m : ℕ) : coeff (2*m+1) den = coeff m den := by
  simp only [den, coeff_mk]
  rw [show 2*m+1+1 = (m+1)*2 by omega, Nat.log_mul_base (by decide) (by omega), pow_succ]
  simp

private theorem den_even (m : ℕ) : coeff (2*m+2) den = 0 := by
  simp only [den, coeff_mk, ite_eq_right_iff]
  intro h
  cases ht : Nat.log 2 (2*m+2+1) with
  | zero => rw [ht, pow_zero] at h; omega
  | succ t => rw [ht, pow_succ] at h; omega

theorem inverse_coefficients
    (h1 : b 1 = -1)
    (hs : ∀ j : ℕ, 1 ≤ j → b (2*j) + b (2*j-1) = 0)
    (hp : ∀ j : ℕ, 1 ≤ j → b (2*j) * b (2*j+1) = -b j)
    (n : ℕ) : ∀ k, n ≤ k → coeff n (cf 1 k)⁻¹ = coeff n den := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk
    have he := coeff_agree (inverse_precision (cf_constant 1 k) (cf_constant 1 (2*n+2))
      (depth_precision n 1 k (2*n+2) hk (by omega)))
    rw [he, contracted_inverse hs hp h1]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, den_const]
    | succ n =>
      simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add]
      rw [show X * expand 2 (by decide) (cf 1 (n+1))⁻¹ =
        (X : Series)^1 * expand 2 (by decide) (cf 1 (n+1))⁻¹ by rw [pow_one],
        coeff_X_pow_mul]
      by_cases h : 2 ∣ n
      · obtain ⟨m, rfl⟩ := h
        rw [coeff_expand_mul, den_odd]
        exact ih m (by omega) _ (by omega)
      · obtain ⟨m, hm⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
        rw [coeff_expand_of_not_dvd _ _ _ h, hm, den_even]

theorem recover_fraction
    (h1 : b 1 = -1)
    (hs : ∀ j : ℕ, 1 ≤ j → b (2*j) + b (2*j-1) = 0)
    (hp : ∀ j : ℕ, 1 ≤ j → b (2*j) * b (2*j+1) = -b j)
    (n k : ℕ) (hk : n ≤ k) : coeff n (cf 1 k) = a n := by
  have hm : (X : Series) ^ (n+1) ∣ (cf 1 k)⁻¹ - den := by
    apply X_pow_dvd_iff.mpr
    intro m h
    rw [map_sub, inverse_coefficients h1 hs hp m k (by omega), sub_self]
  have hi := coeff_agree (inverse_precision (by simp [cf_constant]) den_const hm)
  have hinv : ((cf 1 k)⁻¹)⁻¹ = cf 1 k := by
    apply (inv_eq_iff_mul_eq_one (by simp [cf_constant])).2
    exact PowerSeries.mul_inv_cancel _ (by simp [cf_constant])
  simpa only [hinv, a] using hi

end A104977

theorem OMA.solution : type_of% @OMA.S_oeis_a104977.main :=
  A104977.recover_fraction A104977.b_first A104977.b_pair_sum A104977.b_pair_mul
