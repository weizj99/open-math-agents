import OMAStatements.S_mo_480800

-- Problem: Echoes of the chord
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_480800.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo480800

open Finset Polynomial OMA.S_mo_480800

/-! ### Unfolding the two recursions -/

theorem echo_eq (m : ℕ) : echoLaw m = ∏ k ∈ range m,
    (C ((k : ℚ) / m) + C (((m : ℚ) - k) / m) * X * echoLaw k) := by
  have h : echoLaw m = ∏ k : Fin m, (C ((k.val : ℚ) / m) +
      C (((m : ℚ) - k.val) / m) * X * echoLaw k.val) := by
    unfold echoLaw
    rw [Nat.strongRecOn_eq]
  rw [h]
  exact Fin.prod_univ_eq_prod_range
    (fun k : ℕ => C ((k : ℚ) / m) + C (((m : ℚ) - k) / m) * X * echoLaw k) m

theorem pos_eq (m : ℕ) : positiveLaw m = ∏ k ∈ range m,
    (C (((k : ℚ) + 1) / (m + 1)) + C (((m : ℚ) - k) / (m + 1)) * X * positiveLaw k) := by
  have h : positiveLaw m = ∏ k : Fin m, (C (((k.val : ℚ) + 1) / (m + 1)) +
      C (((m : ℚ) - k.val) / (m + 1)) * X * positiveLaw k.val) := by
    unfold positiveLaw
    rw [Nat.strongRecOn_eq]
  rw [h]
  exact Fin.prod_univ_eq_prod_range
    (fun k : ℕ => C (((k : ℚ) + 1) / (m + 1)) + C (((m : ℚ) - k) / (m + 1)) * X * positiveLaw k) m

/-! ### The law -/

theorem law_eq : ∀ n : ℕ, echoLaw n = answerLaw n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [echo_eq 0]
      simp [answerLaw]
    | succ m =>
      rw [echo_eq (m + 1), prod_range_succ']
      have h0 : echoLaw 0 = 1 := by rw [echo_eq 0]; simp
      have hm : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hf0 : (C (((0 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) +
          C ((((m + 1 : ℕ) : ℚ) - ((0 : ℕ) : ℚ)) / ((m + 1 : ℕ) : ℚ)) * X * echoLaw 0) = X := by
        rw [h0]
        simp [div_self hm]
      rw [hf0]
      show _ = X * (positiveLaw m).comp (X ^ 2)
      rw [pos_eq m, Polynomial.prod_comp, mul_comm]
      congr 1
      refine prod_congr rfl ?_
      intro k hk
      rw [mem_range] at hk
      rw [ih (k + 1) (by omega)]
      have e1 : (((k + 1 : ℕ) : ℚ)) / ((m + 1 : ℕ) : ℚ) = ((k : ℚ) + 1) / (m + 1) := by
        push_cast; ring
      have e2 : (((m + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ)) / ((m + 1 : ℕ) : ℚ)
          = ((m : ℚ) - k) / (m + 1) := by
        push_cast; ring
      rw [e1, e2]
      show _ + _ * X * (X * (positiveLaw k).comp (X ^ 2)) = _
      simp only [add_comp, mul_comp, C_comp, X_comp]
      ring

/-! ### Total mass one and nonnegative coefficients -/

theorem factor_one {m k : ℕ} (hk : k < m) {q : ℚ[X]} (hq : eval 1 q = 1) :
    eval 1 (C ((k : ℚ) / m) + C (((m : ℚ) - k) / m) * X * q) = 1 := by
  have hm : (m : ℚ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  simp only [eval_add, eval_mul, eval_C, eval_X, hq]
  field_simp
  ring

theorem echo_one : ∀ m : ℕ, eval 1 (echoLaw m) = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [echo_eq m, eval_prod]
    refine prod_eq_one ?_
    intro k hk
    rw [mem_range] at hk
    exact factor_one hk (ih k hk)

def NN (p : ℚ[X]) : Prop := ∀ j, 0 ≤ p.coeff j

theorem nn_add {p q : ℚ[X]} (hp : NN p) (hq : NN q) : NN (p + q) := by
  intro j
  rw [coeff_add]
  exact add_nonneg (hp j) (hq j)

theorem nn_mul {p q : ℚ[X]} (hp : NN p) (hq : NN q) : NN (p * q) := by
  intro j
  rw [coeff_mul]
  exact sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

theorem nn_C {a : ℚ} (ha : 0 ≤ a) : NN (C a) := by
  intro j
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact le_refl _

theorem nn_X : NN (X : ℚ[X]) := by
  intro j
  rw [coeff_X]
  split_ifs <;> norm_num

theorem nn_one : NN (1 : ℚ[X]) := by
  have h := nn_C (a := 1) (by norm_num)
  simpa using h

theorem echo_nn : ∀ m : ℕ, NN (echoLaw m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [echo_eq m]
    refine prod_induction _ NN (fun a b => nn_mul) nn_one ?_
    intro k hk
    rw [mem_range] at hk
    have hkm : (k : ℚ) < m := by exact_mod_cast hk
    have hk0 : (0 : ℚ) ≤ k := by positivity
    refine nn_add (nn_C (by positivity)) (nn_mul (nn_mul (nn_C ?_) nn_X) (ih k hk))
    apply div_nonneg <;> linarith

/-! ### The mean: a binomial identity -/

/-- `S n = ∑_j C(n,j)/(j+1)!`. -/
noncomputable def S (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), (n.choose j : ℚ) / (j + 1).factorial

theorem S_ext (n N : ℕ) (h : n + 1 ≤ N) :
    ∑ j ∈ range N, (n.choose j : ℚ) / (j + 1).factorial = S n := by
  unfold S
  symm
  refine sum_subset (range_subset_range.2 h) ?_
  intro j _ hj
  rw [mem_range] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem choose_q (n k : ℕ) :
    (n.choose (k + 1) : ℚ) * (k + 1) = n.choose k * ((n : ℚ) - k) := by
  by_cases h : k ≤ n
  · have := Nat.choose_succ_right_eq n k
    rw [← Nat.cast_sub h]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem key_step (x y z a n N : ℚ) (ha : a ≠ 0) (hN : 0 ≤ N)
    (hy : y * (N + 1) = x * (n - N)) :
    (N * x / ((N + 2) * a) + x * (1 / ((N + 2) * a) - 1 / a) - y / ((N + 2) * a))
      + ((n + 3) * (x + 2 * y + z) - (2 * n + 5) * (y + z) + (n + 1) * z)
          / ((N + 3) * ((N + 2) * a))
    = (N + 1) * y / ((N + 3) * ((N + 2) * a))
      + y * (1 / ((N + 3) * ((N + 2) * a)) - 1 / ((N + 2) * a))
      - z / ((N + 3) * ((N + 2) * a)) := by
  have h1 : N + 1 ≠ 0 := by positivity
  have h2 : N + 2 ≠ 0 := by positivity
  have h3 : N + 3 ≠ 0 := by positivity
  have hy' : y = x * (n - N) / (N + 1) := by
    field_simp
    linarith
  subst hy'
  field_simp
  ring

theorem G (n N : ℕ) :
    ∑ j ∈ range (N + 2),
      (((n : ℚ) + 3) * (n + 2).choose j - (2 * n + 5) * (n + 1).choose j
        + (n + 1) * n.choose j) / (j + 1).factorial
    = (N : ℚ) * n.choose N / (N + 2).factorial
      + n.choose N * (1 / (N + 2).factorial - 1 / (N + 1).factorial)
      - n.choose (N + 1) / (N + 2).factorial := by
  induction N with
  | zero =>
    simp [sum_range_succ, Nat.factorial]
    ring
  | succ N ih =>
    rw [sum_range_succ, ih]
    have p1 : ((n + 2).choose (N + 2) : ℚ)
        = n.choose N + 2 * n.choose (N + 1) + n.choose (N + 2) := by
      rw [Nat.choose_succ_succ' (n + 1) (N + 1), Nat.choose_succ_succ' n N,
        Nat.choose_succ_succ' n (N + 1)]
      push_cast
      ring
    have p2 : ((n + 1).choose (N + 2) : ℚ) = n.choose (N + 1) + n.choose (N + 2) := by
      rw [Nat.choose_succ_succ' n (N + 1)]
      push_cast
      ring
    have f2 : ((N + 2).factorial : ℚ) = (N + 2) * (N + 1).factorial := by
      rw [Nat.factorial_succ (N + 1)]
      push_cast
      ring
    have f3 : ((N + 3).factorial : ℚ) = (N + 3) * ((N + 2) * (N + 1).factorial) := by
      rw [Nat.factorial_succ (N + 2), Nat.factorial_succ (N + 1)]
      push_cast
      ring
    have ha : ((N + 1).factorial : ℚ) ≠ 0 := by positivity
    have key := key_step (n.choose N) (n.choose (N + 1)) (n.choose (N + 2))
      ((N + 1).factorial) n N ha (by positivity) (choose_q n N)
    show _ + _ / ((N + 2 + 1).factorial : ℚ) = _ * _ / ((N + 1 + 2).factorial : ℚ)
      + _ * (1 / ((N + 1 + 2).factorial : ℚ) - 1 / ((N + 1 + 1).factorial : ℚ))
      - _ / ((N + 1 + 2).factorial : ℚ)
    rw [show N + 2 + 1 = N + 3 from rfl, show N + 1 + 2 = N + 3 from rfl,
      show N + 1 + 1 = N + 2 from rfl, p1, p2, f2, f3]
    push_cast
    linarith [key]

theorem S_rec (n : ℕ) :
    ((n : ℚ) + 3) * S (n + 2) = (2 * n + 5) * S (n + 1) - (n + 1) * S n := by
  have h := G n (n + 1)
  rw [Nat.choose_eq_zero_of_lt (show n < n + 1 by omega),
    Nat.choose_eq_zero_of_lt (show n < n + 1 + 1 by omega)] at h
  simp only [add_div, sub_div, mul_div_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  rw [S_ext (n + 2) (n + 1 + 2) (by omega), S_ext (n + 1) (n + 1 + 2) (by omega),
    S_ext n (n + 1 + 2) (by omega)] at h
  simp at h
  linarith

/-- `c n = meanAnswer n + 1`. -/
noncomputable def c (n : ℕ) : ℚ := meanAnswer n + 1

theorem c_zero : c 0 = 1 := by simp [c, meanAnswer]

theorem c_succ (n : ℕ) : c (n + 1) = 2 * S n := by
  simp [c, meanAnswer, S]

theorem c_rec (m : ℕ) : ((m : ℚ) + 2) * c (m + 2) = (2 * m + 3) * c (m + 1) - m * c m := by
  cases m with
  | zero =>
    rw [c_succ, c_succ, c_zero]
    simp [S, sum_range_succ, Nat.factorial]
    norm_num
  | succ n =>
    rw [c_succ, c_succ, c_succ]
    have := S_rec n
    push_cast
    linarith

theorem c_sum (m : ℕ) :
    ∑ k ∈ range (m + 1), c k = ((m : ℚ) + 1) * c (m + 1) - m * c m - 1 := by
  induction m with
  | zero =>
    simp [c_zero, c_succ, S]
    norm_num
  | succ m ih =>
    rw [sum_range_succ, ih]
    have := c_rec m
    push_cast
    linarith

theorem c_conv (m : ℕ) : ∑ k ∈ range m, ((m : ℚ) - k) * c k = m * (c m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ k ∈ range (m + 1), (((m + 1 : ℕ) : ℚ) - k) * c k
        = ∑ k ∈ range (m + 1), ((m : ℚ) - k) * c k + ∑ k ∈ range (m + 1), c k := by
      rw [← sum_add_distrib]
      refine sum_congr rfl ?_
      intro k _
      push_cast
      ring
    rw [h1, sum_range_succ, ih, c_sum]
    push_cast
    ring

theorem mean_eq : ∀ m : ℕ, eval 1 (derivative (echoLaw m)) = c m - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [echo_eq 0, c_zero]
      simp
    have hm : (m : ℚ) ≠ 0 := by positivity
    rw [echo_eq m, derivative_prod_finset, eval_finsetSum]
    have hterm : ∀ k ∈ range m,
        eval 1 ((∏ b ∈ (range m).erase k,
          (C ((b : ℚ) / m) + C (((m : ℚ) - b) / m) * X * echoLaw b))
          * derivative (C ((k : ℚ) / m) + C (((m : ℚ) - k) / m) * X * echoLaw k))
        = ((m : ℚ) - k) * c k / m := by
      intro k hk
      rw [mem_range] at hk
      rw [eval_mul, eval_prod]
      have hp : ∏ b ∈ (range m).erase k,
          eval 1 (C ((b : ℚ) / m) + C (((m : ℚ) - b) / m) * X * echoLaw b) = 1 := by
        refine prod_eq_one ?_
        intro b hb
        have hb' : b < m := by
          have := (mem_erase.1 hb).2
          rwa [mem_range] at this
        exact factor_one hb' (echo_one b)
      rw [hp, one_mul]
      simp only [derivative_add, derivative_mul, derivative_C, derivative_X, eval_add, eval_mul,
        eval_C, eval_X, eval_zero, eval_one, echo_one k, ih k hk]
      ring
    rw [sum_congr rfl hterm, ← sum_div, c_conv m]
    field_simp

/-! ### Median and modes -/

theorem cum_mono {P : ℚ[X]} (hn : NN P) {i j : ℕ} (h : i ≤ j) :
    cumulative P i ≤ cumulative P j := by
  unfold cumulative
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) (fun x _ _ => hn x)

theorem cum_top {P : ℚ[X]} (h1 : eval 1 P = 1) {m : ℕ} (h : P.natDegree ≤ m) :
    cumulative P m = 1 := by
  unfold cumulative
  rw [← h1, eval_eq_sum_range' (n := m + 1) (by omega)]
  simp

theorem median_lemma {P : ℚ[X]} (hn : NN P) (h1 : eval 1 P = 1) :
    1 / 2 ≤ cumulative P (medianAnswer P) ∧
      ∀ j < medianAnswer P, cumulative P j < 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      T = (range (P.natDegree + 1)).filter fun m => cumulative P m < 1 / 2 := ⟨_, rfl⟩
  have hmem : ∀ i, i ∈ T ↔ i < P.natDegree + 1 ∧ cumulative P i < 1 / 2 := by
    intro i
    rw [hT, mem_filter, mem_range]
  have hm : medianAnswer P = T.card := by
    rw [hT]
    rfl
  have hdown : ∀ i ∈ T, ∀ j, j ≤ i → j ∈ T := by
    intro i hi j hji
    rw [hmem] at hi ⊢
    exact ⟨by omega, lt_of_le_of_lt (cum_mono hn hji) hi.2⟩
  rw [hm]
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    by_cases hd : T.card ≤ P.natDegree
    · have hin : T.card ∈ T := (hmem _).2 ⟨by omega, hlt⟩
      have hsub : range (T.card + 1) ⊆ T := by
        intro j hj
        rw [mem_range] at hj
        exact hdown _ hin j (by omega)
      have := card_le_card hsub
      rw [card_range] at this
      omega
    · have := cum_top h1 (m := T.card) (by omega)
      rw [this] at hlt
      norm_num at hlt
  · intro j hj
    have hjT : j ∈ T := by
      by_contra hjn
      have hsub : T ⊆ range j := by
        intro i hi
        rw [mem_range]
        by_contra hge
        exact hjn (hdown i hi j (by omega))
      have := card_le_card hsub
      rw [card_range] at this
      omega
    exact ((hmem j).1 hjT).2

theorem mode_lemma {P : ℚ[X]} (hn : NN P) (h1 : eval 1 P = 1) (m : ℕ) :
    m ∈ modeAnswers P ↔ ∀ j : ℕ, P.coeff j ≤ P.coeff m := by
  unfold modeAnswers
  rw [mem_filter, mem_support_iff]
  constructor
  · rintro ⟨_, h⟩ j
    by_cases hj : P.coeff j = 0
    · rw [hj]
      exact hn m
    · exact h j (mem_support_iff.2 hj)
  · intro h
    refine ⟨?_, fun j _ => h j⟩
    intro h0
    have hP : P = 0 := by
      ext j
      rw [coeff_zero]
      have := h j
      rw [h0] at this
      exact le_antisymm this (hn j)
    rw [hP] at h1
    simp at h1

end Mo480800

theorem OMA.solution : type_of% @OMA.S_mo_480800.main := by
  intro n
  have hl := Mo480800.law_eq n
  have hn := Mo480800.echo_nn n
  have h1 := Mo480800.echo_one n
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [Mo480800.mean_eq]
    simp [Mo480800.c]
  · rw [← hl]
    exact Mo480800.median_lemma hn h1
  · rw [← hl]
    exact Mo480800.mode_lemma hn h1
