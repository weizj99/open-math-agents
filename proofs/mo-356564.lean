import OMAStatements.S_mo_356564

-- Problem: Minimizing $\int\lambda({\rm d}y)\frac{\left|g(y)-\frac{p(y)}c\lambda g\right|^2}{r((i,x),y)}$ with respect to discrete parameter $i$
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_356564.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory

namespace Mo356564

open OMA.S_mo_356564

lemma centered_sum {E : Type*} [MeasurableSpace E] (μ : Measure E) {d : ℕ}
    (p : E → ℝ) (φ : Fin d → E → ℝ) (θ : Fin d → ℝ)
    (hφ : ∀ j, Integrable (φ j) μ) (x : E) :
    centered μ p (fun z ↦ ∑ j, θ j * φ j z) x = ∑ j, θ j * centered μ p (φ j) x := by
  unfold centered
  rw [integral_finsetSum _ (fun j _ => (hφ j).const_mul (θ j))]
  simp only [integral_const_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma part1 {E : Type*} [MeasurableSpace E] (μ : Measure E) {d : ℕ}
    (p r : E → ℝ) (φ : Fin d → E → ℝ) (θ : Fin d → ℝ)
    (hφ : ∀ j, Integrable (φ j) μ)
    (hQ : ∀ j k, Integrable (fun z ↦ centered μ p (φ j) z * centered μ p (φ k) z / r z) μ) :
    score μ p (fun z ↦ ∑ j, θ j * φ j z) r =
      ∑ j, ∑ k, (θ j * θ k) *
        ∫ z, centered μ p (φ j) z * centered μ p (φ k) z / r z ∂μ := by
  unfold score
  have h : ∀ x, (centered μ p (fun z ↦ ∑ j, θ j * φ j z) x) ^ 2 / r x =
      ∑ j, ∑ k, (θ j * θ k) * (centered μ p (φ j) x * centered μ p (φ k) x / r x) := by
    intro x
    rw [centered_sum μ p φ θ hφ x, sq, Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [h]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _
    (fun k _ => (hQ j k).const_mul (θ j * θ k)))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => (hQ j k).const_mul (θ j * θ k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul]

lemma ind_sum (m : ℕ) (s b : Bool) (j : Fin m) (c : ℝ) :
    ∑ j' : Fin m, (if (s, j) = (b, j') then c else 0) = if s = b then c else 0 := by
  by_cases h : s = b
  · subst h; simp
  · simp [h]

lemma side_sum (m : ℕ) (s b : Bool) (j : Fin m) (a D : ℝ) :
    ∑ j' : Fin m, ((if (s, j) = (b, j') then (1:ℝ) else 0) - a) ^ 2 / D =
      m * a ^ 2 / D + if s = b then (1 - 2 * a) / D else 0 := by
  have h : ∀ j' : Fin m, ((if (s, j) = (b, j') then (1:ℝ) else 0) - a) ^ 2 / D =
      a ^ 2 / D + (if (s, j) = (b, j') then (1 - 2 * a) / D else 0) := by
    intro j'
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j' _ => h j'), Finset.sum_add_distrib, ind_sum]
  simp
  ring

lemma score_eq (m : ℕ) (s i : Bool) (j : Fin m) :
    singletonScore (s, j) i =
      ((m * (1 / (2 * (m:ℝ))) ^ 2 / density i false +
          if s = false then (1 - 2 * (1 / (2 * (m:ℝ)))) / density i false else 0) +
        (m * (1 / (2 * (m:ℝ))) ^ 2 / density i true +
          if s = true then (1 - 2 * (1 / (2 * (m:ℝ)))) / density i true else 0)) / (2 * m) := by
  have ha : OMA.S_mo_356564.average (fun v : Bool × Fin m ↦ if (s, j) = v then (1:ℝ) else 0) =
      1 / (2 * (m:ℝ)) := by
    unfold OMA.S_mo_356564.average
    rw [ind_sum, ind_sum]
    cases s <;> simp
  unfold singletonScore
  simp only [ha]
  unfold OMA.S_mo_356564.average
  simp only [side_sum]

lemma key (X a : ℝ) (M : ℝ) (hM : 0 < M) (ha : a < 1 / 2) :
    ((X / (3/2) + (1 - 2 * a) / (3/2)) + (X / (1/2) + 0)) / M <
      ((X / (1/2) + (1 - 2 * a) / (1/2)) + (X / (3/2) + 0)) / M := by
  apply div_lt_div_of_pos_right _ hM
  ring_nf
  linarith

lemma key' (X a : ℝ) (M : ℝ) (hM : 0 < M) (ha : a < 1 / 2) :
    ((X / (1/2) + 0) + (X / (3/2) + (1 - 2 * a) / (3/2))) / M <
      ((X / (3/2) + 0) + (X / (1/2) + (1 - 2 * a) / (1/2))) / M := by
  apply div_lt_div_of_pos_right _ hM
  ring_nf
  linarith

lemma a_lt (m : ℕ) (hm : 2 ≤ m) : 1 / (2 * (m:ℝ)) < 1 / 2 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma score_false (m : ℕ) (hm : 2 ≤ m) (j : Fin m) :
    singletonScore (false, j) false < singletonScore (false, j) true := by
  have hM : (0:ℝ) < 2 * m := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [score_eq, score_eq]
  simpa [density] using key (m * (1 / (2 * (m:ℝ))) ^ 2) (1 / (2 * (m:ℝ))) (2 * m) hM (a_lt m hm)

lemma score_true (m : ℕ) (hm : 2 ≤ m) (j : Fin m) :
    singletonScore (true, j) true < singletonScore (true, j) false := by
  have hM : (0:ℝ) < 2 * m := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [score_eq, score_eq]
  simpa [density] using key' (m * (1 / (2 * (m:ℝ))) ^ 2) (1 / (2 * (m:ℝ))) (2 * m) hM (a_lt m hm)

lemma exists_fresh (m : ℕ) (b : Bool) (Q : Finset (Bool × Fin m)) (hQ : Q.card < m) :
    ∃ j : Fin m, (b, j) ∉ Q := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin m)).image (fun j => (b, j)) ⊆ Q := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hcon j
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)] at hcard
  simp at hcard
  omega

lemma avg_density (m : ℕ) (hm : 2 ≤ m) (i : Bool) :
    @average m (fun v ↦ density i v.1) = 1 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := by linarith
  unfold OMA.S_mo_356564.average
  cases i <;> simp [density] <;> field_simp <;> ring

end Mo356564

theorem OMA.solution : type_of% @OMA.S_mo_356564.main := by
  refine ⟨?_, ?_⟩
  · intro E _ μ d p r φ θ _ _ _ hφ hQ
    exact Mo356564.part1 μ p r φ θ hφ hQ
  · intro m hm
    refine ⟨fun i => Mo356564.avg_density m hm i, ?_⟩
    intro Q hQ
    obtain ⟨j, hj⟩ := Mo356564.exists_fresh m false Q hQ
    obtain ⟨k, hk⟩ := Mo356564.exists_fresh m true Q hQ
    exact ⟨(false, j), (true, k), hj, hk, Mo356564.score_false m hm j, Mo356564.score_true m hm k⟩
