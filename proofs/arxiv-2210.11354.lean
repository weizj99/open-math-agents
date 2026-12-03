import OMAStatements.S_arxiv_2210_11354

-- Problem: Klt varieties of conjecturally minimal volume
-- Upstream: formal-conjectures :0 (declaration OMA.S_arxiv_2210_11354.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Totaro

open OMA.S_arxiv_2210_11354

theorem s_succ (n : ℕ) : s (n + 1) = s n * (s n - 1) + 1 := rfl

theorem s_ge2 : ∀ n, 2 ≤ s n
  | 0 => by decide
  | n + 1 => by
    have h := s_ge2 n
    have h1 : 1 ≤ s n - 1 := by omega
    have h2 := Nat.mul_le_mul h h1
    rw [s_succ]
    omega

theorem s_ge7 : ∀ n, 7 ≤ s (n + 2)
  | 0 => by decide
  | n + 1 => by
    have h := s_ge7 n
    have h1 : 1 ≤ s (n + 2) - 1 := by omega
    have h2 := Nat.mul_le_mul h h1
    rw [s_succ]
    omega

theorem pred_succ (n : ℕ) : s (n + 1) - 1 = s n * (s n - 1) := by
  rw [s_succ]
  omega

theorem dvd_pred : ∀ n i, i < n → s i ∣ s n - 1
  | 0, i, h => by omega
  | n + 1, i, h => by
    rw [pred_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · exact dvd_mul_of_dvd_right (dvd_pred n i h') _
    · subst h'
      exact dvd_mul_right _ _

theorem cop (n : ℕ) : Nat.Coprime (s n) (s n - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, s n = k + 1 := ⟨s n - 1, by have := s_ge2 n; omega⟩
  rw [hk]
  show Nat.gcd (k + 1) (k + 1 - 1) = 1
  rw [Nat.add_sub_cancel]
  have h1 : Nat.gcd (k + 1) k ∣ k + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (k + 1) k ∣ k := Nat.gcd_dvd_right _ _
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).1 h1)

/-- If `g` divides `y * (P / s_i)` for every `i < n + 1`, with `P = s_{n+1} - 1`, then `g ∣ y`. -/
theorem gprime : ∀ n g y, (∀ i, i < n + 1 → g ∣ y * ((s (n + 1) - 1) / s i)) → g ∣ y := by
  intro n
  induction n with
  | zero =>
    intro g y h
    have h0 := h 0 (by omega)
    have e : (s (0 + 1) - 1) / s 0 = 1 := by decide
    rw [e, mul_one] at h0
    exact h0
  | succ n ih =>
    intro g y h
    have e : s (n + 1 + 1) - 1 = s (n + 1) * (s (n + 1) - 1) := pred_succ (n + 1)
    have hpos : 0 < s (n + 1) := by have := s_ge2 (n + 1); omega
    have h1 : g ∣ y * (s (n + 1) - 1) := by
      have := h (n + 1) (by omega)
      rwa [e, Nat.mul_div_cancel_left _ hpos] at this
    have h2 : g ∣ y * s (n + 1) := by
      apply ih g (y * s (n + 1))
      intro i hi
      have := h i (by omega)
      have hd : s i ∣ s (n + 1) - 1 := dvd_pred (n + 1) i hi
      rw [e, Nat.mul_div_assoc _ hd] at this
      rwa [mul_assoc]
    have h3 := Nat.dvd_gcd h2 h1
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one (cop (n + 1)), mul_one] at h3
    exact h3

theorem sum_pred : ∀ n, ∑ i ∈ Finset.range (n + 1), (s (n + 1) - 1) / s i + 1 = s (n + 1) - 1 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have e : s (n + 1 + 1) - 1 = s (n + 1) * (s (n + 1) - 1) := pred_succ (n + 1)
    have hpos : 0 < s (n + 1) := by have := s_ge2 (n + 1); omega
    have hlast : (s (n + 1 + 1) - 1) / s (n + 1) = s (n + 1) - 1 := by
      rw [e, Nat.mul_div_cancel_left _ hpos]
    have hsum : ∑ i ∈ Finset.range (n + 1), (s (n + 1 + 1) - 1) / s i
        = s (n + 1) * ∑ i ∈ Finset.range (n + 1), (s (n + 1) - 1) / s i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [e, Nat.mul_div_assoc _ (dvd_pred (n + 1) i (Finset.mem_range.mp hi))]
    rw [Finset.sum_range_succ, hsum, hlast]
    obtain ⟨z, hz⟩ : ∃ z, ∑ i ∈ Finset.range (n + 1), (s (n + 1) - 1) / s i = z := ⟨_, rfl⟩
    rw [hz] at ih ⊢
    have h2 := s_ge2 (n + 1)
    have h3 : s (n + 1) * (s (n + 1) - 1) = s (n + 1) * z + s (n + 1) := by
      rw [← ih]; ring
    rw [e]
    omega

theorem a_n (n : ℕ) : a n n = an n := by simp [a]

theorem a_top (n : ℕ) : a n (n + 1) = top n := by simp [a]

theorem a_low (n i : ℕ) (hi : i < n) : a n i = x n * ((s n - 1) / s i) := by
  show (if i < n then d n / s i else _) = _
  rw [if_pos hi]
  show (s n - 1) * x n / s i = _
  rw [Nat.mul_comm, Nat.mul_div_assoc _ (dvd_pred n i hi)]

theorem shared (n : ℕ) (hn : 1 ≤ n) (hT : 0 < top n)
    (c1 : Nat.Coprime (s n - 1) (top n)) (c2 : Nat.Coprime (s n) (top n)) :
    (∀ i < n, s i ∣ d n) ∧
    (∀ i ≤ n + 1, 0 < a n i) ∧
    (∀ j ≤ n + 1, ∀ g : ℕ, (∀ i ≤ n + 1, i ≠ j → g ∣ a n i) → g = 1) ∧
    d n = s n * a n n + a n (n + 1) ∧
    d n - ∑ i ∈ Finset.range n, a n i = x n ∧
    2 * ∑ i ∈ Finset.Ico 1 n, a n i + d n = 2 * (x n * (s n - 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, s (m + 1) = q + 2 := ⟨s (m + 1) - 2, by have := s_ge2 (m + 1); omega⟩
  have h2 : s (m + 1) - 2 = q := by omega
  have h1 : s (m + 1) - 1 = q + 1 := by omega
  have hA : an (m + 1) = q * top (m + 1) + (q + 1) := by
    show (s (m + 1) - 2) * top (m + 1) + (s (m + 1) - 1) = _
    rw [h2, h1]
  have hx : x (m + 1) = 1 + an (m + 1) + top (m + 1) := rfl
  have hd : d (m + 1) = (q + 1) * x (m + 1) := by
    show (s (m + 1) - 1) * x (m + 1) = _
    rw [h1]
  have xpos : 0 < x (m + 1) := by rw [hx]; omega
  obtain ⟨z, hz⟩ : ∃ z, ∑ i ∈ Finset.range (m + 1), (s (m + 1) - 1) / s i = z := ⟨_, rfl⟩
  have hS1 : z + 1 = q + 1 := by rw [← hz, ← h1]; exact sum_pred m
  have hsumA : ∑ i ∈ Finset.range (m + 1), a (m + 1) i = x (m + 1) * z := by
    rw [← hz, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => a_low _ i (Finset.mem_range.mp hi))
  have gx : ∀ g : ℕ, (∀ i, i < m + 1 → g ∣ a (m + 1) i) → g ∣ x (m + 1) := by
    intro g hg
    apply gprime m g (x (m + 1))
    intro i hi
    have := hg i hi
    rwa [a_low _ i hi] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    show s i ∣ (s (m + 1) - 1) * x (m + 1)
    exact dvd_mul_of_dvd_left (dvd_pred _ i hi) _
  · intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · rw [a_low _ i h]
      have hdv := dvd_pred _ i h
      have hsi := s_ge2 i
      exact Nat.mul_pos xpos
        (Nat.div_pos (Nat.le_of_dvd (by omega) hdv) (by omega))
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h', a_n, hA]; omega
      · have : i = m + 1 + 1 := by omega
        rw [this, a_top]; exact hT
  · intro j hj g hg
    have gA : j ≠ m + 1 → g ∣ q * top (m + 1) + (q + 1) := by
      intro hne
      have := hg (m + 1) (by omega) (fun h => hne h.symm)
      rwa [a_n, hA] at this
    have gT : j ≠ m + 1 + 1 → g ∣ top (m + 1) := by
      intro hne
      have := hg (m + 1 + 1) (by omega) (fun h => hne h.symm)
      rwa [a_top] at this
    have gX : m + 1 ≤ j → g ∣ x (m + 1) := by
      intro hle
      exact gx g (fun i hi => hg i (by omega) (by omega))
    rcases Nat.lt_or_ge j (m + 1) with h | h
    · have hA' := gA (by omega)
      have hT' := gT (by omega)
      have h3 : g ∣ q + 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hT' q)).1 hA'
      have h4 := Nat.dvd_gcd h3 hT'
      rw [← h1, Nat.Coprime.gcd_eq_one c1] at h4
      exact Nat.dvd_one.mp h4
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · have hT' := gT (by omega)
        have hX := gX h
        have e : x (m + 1) = (q + 1) * top (m + 1) + (q + 2) := by rw [hx, hA]; ring
        rw [e] at hX
        have h3 : g ∣ q + 2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hT' (q + 1))).1 hX
        have h4 := Nat.dvd_gcd h3 hT'
        rw [← hq, Nat.Coprime.gcd_eq_one c2] at h4
        exact Nat.dvd_one.mp h4
      · have hA' := gA (by omega)
        have hX := gX h
        have e : x (m + 1) = (q * top (m + 1) + (q + 1)) + (1 + top (m + 1)) := by
          rw [hx, hA]; ring
        rw [e] at hX
        have h3 : g ∣ 1 + top (m + 1) := (Nat.dvd_add_right hA').1 hX
        have e2 : q * top (m + 1) + (q + 1) = q * (1 + top (m + 1)) + 1 := by ring
        rw [e2] at hA'
        exact Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_of_dvd_right h3 q)).1 hA')
  · rw [a_n, a_top, hd, hx, hA, hq]; ring
  · rw [hsumA, hd]
    have hzq : z = q := by omega
    rw [hzq]
    have : (q + 1) * x (m + 1) = x (m + 1) * q + x (m + 1) := by ring
    rw [this]
    omega
  · have hsplit : ∑ i ∈ Finset.range (m + 1), a (m + 1) i
        = a (m + 1) 0 + ∑ i ∈ Finset.Ico 1 (m + 1), a (m + 1) i := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    obtain ⟨r, hr⟩ : (2 : ℕ) ∣ s (m + 1) - 1 := dvd_pred (m + 1) 0 (by omega)
    have ha0 : a (m + 1) 0 = x (m + 1) * r := by
      rw [a_low _ 0 (by omega)]
      show x (m + 1) * ((s (m + 1) - 1) / 2) = _
      rw [hr, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hsumA, ha0] at hsplit
    have hzq : z = q := by omega
    have hqr : q + 1 = 2 * r := by omega
    rw [hd, h2, hqr]
    rw [hzq] at hsplit
    have e3 : x (m + 1) * (2 * r) = x (m + 1) * q + x (m + 1) := by rw [← hqr]; ring
    nlinarith [hsplit, e3]

theorem sub_add_eq {A B r c v : ℕ} (h1 : A = B + r) (h2 : r + c = v) : A - B + c = v := by
  omega

theorem cop_of (P T m c r : ℕ) (h : m * T = P * c + r) (hr : Nat.Coprime r T) :
    Nat.Coprime P T := by
  have g0 : Nat.gcd P T ∣ m * T := dvd_mul_of_dvd_right (Nat.gcd_dvd_right P T) m
  rw [h] at g0
  have g2 : Nat.gcd P T ∣ r :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left P T) c)).1 g0
  have g3 := Nat.dvd_gcd g2 (Nat.gcd_dvd_right P T)
  rw [Nat.Coprime.gcd_eq_one hr] at g3
  exact Nat.dvd_one.mp g3

theorem cop2 (T : ℕ) (h : T % 2 = 1) : Nat.Coprime 2 T :=
  (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)

theorem cop4 (T : ℕ) (h : T % 2 = 1) : Nat.Coprime 4 T :=
  Nat.Coprime.pow_left 2 (cop2 T h)

theorem step37 (v : ℕ) (h : v % 8 = 3) : (v * (v - 1) + 1) % 8 = 7 := by
  obtain ⟨k, rfl⟩ : ∃ k, v = 8 * k + 3 := ⟨v / 8, by omega⟩
  have e : 8 * k + 3 - 1 = 8 * k + 2 := by omega
  have : (8 * k + 3) * (8 * k + 3 - 1) + 1 = 8 * (8 * (k * k) + 5 * k) + 7 := by
    rw [e]; ring
  omega

theorem step73 (v : ℕ) (h : v % 8 = 7) : (v * (v - 1) + 1) % 8 = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, v = 8 * k + 7 := ⟨v / 8, by omega⟩
  have e : 8 * k + 7 - 1 = 8 * k + 6 := by omega
  have : (8 * k + 7) * (8 * k + 7 - 1) + 1 = 8 * (8 * (k * k) + 13 * k + 5) + 3 := by
    rw [e]; ring
  omega

theorem mod8 : ∀ m, s (2 * m + 1) % 8 = 3 ∧ s (2 * m + 2) % 8 = 7 := by
  intro m
  induction m with
  | zero => decide
  | succ m ih =>
    have h3 : s (2 * m + 2 + 1) % 8 = 3 := step73 _ ih.2
    have h7 : s (2 * m + 2 + 1 + 1) % 8 = 7 := step37 _ h3
    exact ⟨h3, h7⟩

theorem even_case (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    4 ∣ s n ^ 2 - s n + 2 ∧ 0 < top n ∧ Nat.Coprime (s n - 1) (top n) ∧
    Nat.Coprime (s n) (top n) ∧
    ∀ Z : ℕ, 2 * Z + d n = 2 * (x n * (s n - 2)) →
      d n = Z + an n + (s n ^ 2 - 2 * s n + 7) / 2 * top n := by
  obtain ⟨r, hr⟩ := he
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 2 := ⟨r - 1, by omega⟩
  have hmod : s n % 8 = 7 := by rw [hm]; exact (mod8 m).2
  obtain ⟨k, hk⟩ : ∃ k, s n = 8 * k + 7 := ⟨s n / 8, by omega⟩
  have hnum : s n ^ 2 - s n + 2 = 4 * (16 * (k * k) + 26 * k + 11) := by
    rw [hk]
    exact sub_add_eq (r := 64 * (k * k) + 104 * k + 42) (by ring) (by ring)
  have htop : top n = 16 * (k * k) + 26 * k + 11 := by
    unfold top
    rw [if_pos ⟨r, hr⟩, hnum, Nat.mul_div_cancel_left _ (by norm_num)]
  have hb : (s n ^ 2 - 2 * s n + 7) / 2 = 32 * (k * k) + 48 * k + 21 := by
    have : s n ^ 2 - 2 * s n + 7 = 2 * (32 * (k * k) + 48 * k + 21) := by
      rw [hk]
      exact sub_add_eq (r := 64 * (k * k) + 96 * k + 35) (by ring) (by ring)
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  have h1 : s n - 1 = 8 * k + 6 := by omega
  have h2 : s n - 2 = 8 * k + 5 := by omega
  have hodd : (16 * (k * k) + 26 * k + 11) % 2 = 1 := by omega
  refine ⟨⟨_, hnum⟩, by rw [htop]; omega, ?_, ?_, ?_⟩
  · rw [h1, htop]
    exact cop_of _ _ 4 (8 * k + 7) 2 (by ring) (cop2 _ hodd)
  · rw [hk, htop]
    exact cop_of _ _ 4 (8 * k + 6) 2 (by ring) (cop2 _ hodd)
  · intro Z hZ
    have hA : an n = (8 * k + 5) * (16 * (k * k) + 26 * k + 11) + (8 * k + 6) := by
      show (s n - 2) * top n + (s n - 1) = _
      rw [h2, h1, htop]
    have hx : x n = 1 + an n + top n := rfl
    have hd : d n = (8 * k + 6) * x n := by
      show (s n - 1) * x n = _
      rw [h1]
    rw [hd, h2, hx, hA, htop] at hZ
    rw [hd, hb, hx, hA, htop]
    nlinarith [hZ]

theorem odd_case (n : ℕ) (hn : 2 ≤ n) (he : ¬ Even n) :
    4 ∣ s n ^ 2 - 3 * s n + 4 ∧ 0 < top n ∧ Nat.Coprime (s n - 1) (top n) ∧
    Nat.Coprime (s n) (top n) ∧
    ∀ Z : ℕ, 2 * Z + d n = 2 * (x n * (s n - 2)) →
      d n = Z + 2 * an n + (s n ^ 2 - 4 * s n + 11) / 2 * top n := by
  obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
  have hmod : s n % 8 = 3 := by rw [hr]; exact (mod8 r).1
  have h7 : 7 ≤ s n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact s_ge7 m
  obtain ⟨k, hk⟩ : ∃ k, s n = 8 * k + 11 := ⟨(s n - 11) / 8, by omega⟩
  have hnum : s n ^ 2 - 3 * s n + 4 = 4 * (16 * (k * k) + 38 * k + 23) := by
    rw [hk]
    exact sub_add_eq (r := 64 * (k * k) + 152 * k + 88) (by ring) (by ring)
  have htop : top n = 16 * (k * k) + 38 * k + 23 := by
    unfold top
    rw [if_neg he, hnum, Nat.mul_div_cancel_left _ (by norm_num)]
  have hb : (s n ^ 2 - 4 * s n + 11) / 2 = 32 * (k * k) + 72 * k + 44 := by
    have : s n ^ 2 - 4 * s n + 11 = 2 * (32 * (k * k) + 72 * k + 44) := by
      rw [hk]
      exact sub_add_eq (r := 64 * (k * k) + 144 * k + 77) (by ring) (by ring)
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  have h1 : s n - 1 = 8 * k + 10 := by omega
  have h2 : s n - 2 = 8 * k + 9 := by omega
  have hodd : (16 * (k * k) + 38 * k + 23) % 2 = 1 := by omega
  refine ⟨⟨_, hnum⟩, by rw [htop]; omega, ?_, ?_, ?_⟩
  · rw [h1, htop]
    exact cop_of _ _ 4 (8 * k + 9) 2 (by ring) (cop2 _ hodd)
  · rw [hk, htop]
    exact cop_of _ _ 4 (8 * k + 8) 4 (by ring) (cop4 _ hodd)
  · intro Z hZ
    have hA : an n = (8 * k + 9) * (16 * (k * k) + 38 * k + 23) + (8 * k + 10) := by
      show (s n - 2) * top n + (s n - 1) = _
      rw [h2, h1, htop]
    have hx : x n = 1 + an n + top n := rfl
    have hd : d n = (8 * k + 10) * x n := by
      show (s n - 1) * x n = _
      rw [h1]
    rw [hd, h2, hx, hA, htop] at hZ
    rw [hd, hb, hx, hA, htop]
    nlinarith [hZ]

end Totaro

open OMA.S_arxiv_2210_11354 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_11354.main := by
  intro n hn
  by_cases he : Even n
  · obtain ⟨p1, pT, c1, c2, pZ⟩ := Totaro.even_case n hn he
    obtain ⟨q3, q4, q5, q6, q7, q8⟩ := Totaro.shared n (by omega) pT c1 c2
    refine ⟨fun _ => p1, fun h => absurd he h, q3, q4, q5, q6, q7, fun _ => ?_,
      fun h => absurd he h⟩
    rw [Totaro.a_n, Totaro.a_top]
    exact pZ _ q8
  · obtain ⟨p1, pT, c1, c2, pZ⟩ := Totaro.odd_case n hn he
    obtain ⟨q3, q4, q5, q6, q7, q8⟩ := Totaro.shared n (by omega) pT c1 c2
    refine ⟨fun h => absurd h he, fun _ => p1, q3, q4, q5, q6, q7, fun h => absurd h he,
      fun _ => ?_⟩
    rw [Totaro.a_n, Totaro.a_top]
    exact pZ _ q8
