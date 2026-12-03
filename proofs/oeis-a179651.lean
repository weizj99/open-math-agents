import OMAStatements.S_oeis_a179651

-- Problem: A179651: Difference between consecutive practical numbers.
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a179651.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology

namespace PracGap

open OMA.S_oeis_a179651

theorem not_zero : ¬ IsPractical 0 := fun h => lt_irrefl 0 h.1

theorem one_prac : IsPractical 1 := by simpa using two_pow_isPractical 0

/-- If `n` is practical and `1 ≤ m ≤ n + 1` then `n * m` is practical. -/
theorem mul_prac {n m : ℕ} (hn : IsPractical n) (hm : 0 < m) (hmn : m ≤ n + 1) :
    IsPractical (n * m) := by
  obtain ⟨hn0, hrep⟩ := hn
  refine ⟨Nat.mul_pos hn0 hm, fun x hx => ?_⟩
  have hq : x / m ≤ n := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact hx
  have hr : x % m < m := Nat.mod_lt _ hm
  obtain ⟨s1, hs1, hsum1⟩ := hrep (x / m) hq
  obtain ⟨s2, hs2, hsum2⟩ := hrep (x % m) (by omega)
  have hinj : Function.Injective (fun d : ℕ => d * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_right hm h
  refine ⟨s1.image (fun d => d * m) ∪ s2, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      have := Nat.mem_divisors.mp (hs1 hd)
      exact Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul this.1 (dvd_refl m), (Nat.mul_pos hn0 hm).ne'⟩
    · have := Nat.mem_divisors.mp (hs2 ht)
      exact Nat.mem_divisors.mpr ⟨this.1.mul_right m, (Nat.mul_pos hn0 hm).ne'⟩
  · have hdisj : Disjoint (s1.image (fun d => d * m)) s2 := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors (hs1 hd)
      have hle : d * m ≤ ∑ i ∈ s2, i :=
        Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) ht2
      have : m ≤ d * m := Nat.le_mul_of_pos_left m hdpos
      omega
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj h),
      ← Finset.sum_mul, hsum1, hsum2]
    exact Nat.div_add_mod' x m

/-- A practical number larger than `1` is even. -/
theorem even_of_prac {n : ℕ} (hn : IsPractical n) (h1 : 1 < n) : 2 ∣ n := by
  obtain ⟨s, hs, hsum⟩ := hn.2 2 h1
  by_cases h2 : 2 ∈ s
  · exact (Nat.mem_divisors.mp (hs h2)).1
  · exfalso
    have hsub : s ⊆ {1} := by
      intro i hi
      have hle : i ≤ ∑ j ∈ s, j :=
        Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
      have hpos : 0 < i := Nat.pos_of_mem_divisors (hs hi)
      have hne : i ≠ 2 := fun h => h2 (h ▸ hi)
      rw [Finset.mem_singleton]
      omega
    have := Finset.sum_le_sum_of_subset (f := fun j => j) hsub
    simp at this
    omega

/-- A window of `G` consecutive non-practical numbers. -/
theorem not_prac_window (G k : ℕ) (hk1 : 1 ≤ k) (hkG : k ≤ G) :
    ¬ IsPractical (((G + 1) * (G + 1)).factorial + k) := by
  intro h
  obtain ⟨X, hX⟩ : ∃ X, X = (G + 1) * (G + 1) := ⟨_, rfl⟩
  rw [← hX] at h
  have hXle : X ≤ X.factorial + k := (Nat.self_le_factorial X).trans (Nat.le_add_right _ _)
  obtain ⟨s, hs, hsum⟩ := h.2 X hXle
  have hsub : s ⊆ Finset.range (G + 1) := by
    intro d hd
    have hle : d ≤ ∑ j ∈ s, j :=
      Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hd
    have hpos : 0 < d := Nat.pos_of_mem_divisors (hs hd)
    have hdvd : d ∣ X.factorial + k := (Nat.mem_divisors.mp (hs hd)).1
    have hdf : d ∣ X.factorial := Nat.dvd_factorial hpos (by omega)
    have hdk : d ∣ k := (Nat.dvd_add_right hdf).mp hdvd
    have := Nat.le_of_dvd (by omega) hdk
    rw [Finset.mem_range]
    omega
  have h1 : ∑ j ∈ s, j ≤ ∑ j ∈ Finset.range (G + 1), j :=
    Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ j ∈ Finset.range (G + 1), j ≤ (G + 1) * G := by
    have := Finset.sum_le_card_nsmul (Finset.range (G + 1)) (fun j => j) G
      (fun j hj => by rw [Finset.mem_range] at hj; omega)
    simpa using this
  have h3 : (G + 1) * G < X := by rw [hX]; nlinarith
  omega

/-- The twin family: `Q i` and `Q i + 2 = 2 * 3 ^ (2 ^ i)`. -/
def Q (i : ℕ) : ℕ := 2 * (3 ^ (2 ^ i) - 1)

theorem three_le (i : ℕ) : 3 ≤ 3 ^ (2 ^ i) := by
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ (2 ^ i) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem Q_succ (i : ℕ) : Q (i + 1) = Q i * (3 ^ (2 ^ i) + 1) := by
  unfold Q
  have h : 3 ^ (2 ^ (i + 1)) = 3 ^ (2 ^ i) * 3 ^ (2 ^ i) := by
    rw [pow_succ, pow_mul, sq]
  obtain ⟨s, hs⟩ : ∃ s, 3 ^ (2 ^ i) = s + 1 :=
    ⟨3 ^ (2 ^ i) - 1, by have := three_le i; omega⟩
  rw [h, hs]
  have h2 : (s + 1) * (s + 1) - 1 = s * (s + 2) := by
    have : (s + 1) * (s + 1) = s * (s + 2) + 1 := by ring
    omega
  rw [h2, Nat.add_sub_cancel]
  ring

theorem Q_prac (i : ℕ) : IsPractical (Q i) := by
  induction i with
  | zero =>
    have : Q 0 = 2 ^ 2 := by norm_num [Q]
    rw [this]
    exact two_pow_isPractical 2
  | succ i ih =>
    rw [Q_succ]
    refine mul_prac ih (Nat.succ_pos _) ?_
    have := three_le i
    unfold Q
    omega

theorem two_three_prac (j : ℕ) : IsPractical (2 * 3 ^ j) := by
  induction j with
  | zero => simpa using two_pow_isPractical 1
  | succ j ih =>
    have h : 2 * 3 ^ (j + 1) = (2 * 3 ^ j) * 3 := by ring
    rw [h]
    refine mul_prac ih (by norm_num) ?_
    have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega

theorem Q_add_two (i : ℕ) : Q i + 2 = 2 * 3 ^ (2 ^ i) := by
  have := three_le i
  unfold Q
  omega

theorem Q_ge (i : ℕ) : i ≤ Q i := by
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i < 3 ^ (2 ^ i) := Nat.lt_pow_self (by norm_num)
  unfold Q
  omega

theorem nth_sm : StrictMono (Nat.nth IsPractical) := Nat.nth_strictMono infinite_practicals

theorem nth_prac (n : ℕ) : IsPractical (Nat.nth IsPractical n) :=
  Nat.nth_mem_of_infinite infinite_practicals n

theorem exists_idx {m : ℕ} (hm : IsPractical m) : ∃ k, Nat.nth IsPractical k = m := by
  classical
  exact ⟨Nat.count IsPractical m, Nat.nth_count hm⟩

theorem nth_zero_eq : Nat.nth IsPractical 0 = 1 := by
  classical
  have h := Nat.nth_count one_prac
  have hc : Nat.count IsPractical 1 = 0 := by
    simp [Nat.count_succ, not_zero]
  rwa [hc] at h

/-- All gaps after the first are at least `2`. -/
theorem two_le_a (n : ℕ) (hn : 1 ≤ n) : 2 ≤ a n := by
  have h0 : Nat.nth IsPractical 0 < Nat.nth IsPractical n := nth_sm (by omega)
  have h1 : Nat.nth IsPractical n < Nat.nth IsPractical (n + 1) := nth_sm (by omega)
  rw [nth_zero_eq] at h0
  have e1 := even_of_prac (nth_prac n) h0
  have e2 := even_of_prac (nth_prac (n + 1)) (by omega)
  unfold a practical
  omega

/-- Infinitely many gaps equal `2`. -/
theorem exists_a_eq_two (N : ℕ) : ∃ n, N ≤ n ∧ a n = 2 := by
  obtain ⟨i, hi⟩ : ∃ i, Nat.nth IsPractical N ≤ Q i := ⟨_, Q_ge _⟩
  obtain ⟨k, hk⟩ := exists_idx (Q_prac i)
  have hp2 : IsPractical (Q i + 2) := by
    rw [Q_add_two]
    exact two_three_prac _
  obtain ⟨j, hj⟩ := exists_idx hp2
  have hNk : N ≤ k := nth_sm.le_iff_le.mp (by rw [hk]; exact hi)
  have hkj : k < j := nth_sm.lt_iff_lt.mp (by rw [hk, hj]; omega)
  have hle : Nat.nth IsPractical (k + 1) ≤ Q i + 2 := by
    rw [← hj]
    exact nth_sm.monotone hkj
  have hgt : Q i < Nat.nth IsPractical (k + 1) := by
    rw [← hk]
    exact nth_sm (by omega)
  have hne : Nat.nth IsPractical (k + 1) ≠ Q i + 1 := by
    intro h
    have hp := nth_prac (k + 1)
    rw [h] at hp
    have h3 := three_le i
    have := even_of_prac hp (by unfold Q; omega)
    unfold Q at this
    omega
  refine ⟨k, hNk, ?_⟩
  unfold a practical
  rw [hk]
  omega

/-- Arbitrarily large gaps. -/
theorem exists_a_gt (G : ℕ) : ∃ n, G < a n := by
  obtain ⟨N, hN⟩ : ∃ N, N = ((G + 1) * (G + 1)).factorial := ⟨_, rfl⟩
  have hNpos : 1 ≤ N := by rw [hN]; exact Nat.factorial_pos _
  have hex : ∃ k, N < Nat.nth IsPractical k := ⟨N + 1, nth_sm.le_apply⟩
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k, N < Nat.nth IsPractical k ∧
      ∀ l, l < k → ¬ N < Nat.nth IsPractical l :=
    ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [nth_zero_eq] at hk
    omega
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hl := hmin l (by omega)
  have hbig : N + G < Nat.nth IsPractical (l + 1) := by
    by_contra hcon
    have hp := nth_prac (l + 1)
    have heq : Nat.nth IsPractical (l + 1) = N + (Nat.nth IsPractical (l + 1) - N) := by omega
    rw [heq, hN] at hp
    exact not_prac_window G _ (by omega) (by omega) hp
  refine ⟨l, ?_⟩
  unfold a practical
  omega

end PracGap

theorem OMA.solution : type_of% @OMA.S_oeis_a179651.main := by
  constructor
  · have hev : ∀ᶠ n in atTop, (2 : ℝ) ≤ (OMA.S_oeis_a179651.a n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact_mod_cast PracGap.two_le_a n hn
    have hfr : ∃ᶠ n in atTop, (OMA.S_oeis_a179651.a n : ℝ) ≤ 2 := by
      rw [frequently_atTop]
      intro N
      obtain ⟨n, hn, h2⟩ := PracGap.exists_a_eq_two N
      exact ⟨n, hn, by rw [h2]; norm_num⟩
    have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (OMA.S_oeis_a179651.a n : ℝ)) :=
      ⟨2, by simpa using hev⟩
    have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => (OMA.S_oeis_a179651.a n : ℝ)) :=
      IsCobounded.of_frequently_le (l := 2) (Filter.frequently_map.mpr hfr)
    apply le_antisymm
    · exact liminf_le_of_frequently_le hfr hbdd
    · exact le_liminf_of_le hcob hev
  · rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := PracGap.exists_a_gt B
    have := hB (Set.mem_range_self n)
    omega
