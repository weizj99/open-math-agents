import OMAStatements.S_mo_317267

-- Problem: Hecke operators that lower level
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_317267.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo317267
open UpperHalfPlane Filter Asymptotics
open scoped MatrixGroups Manifold
open OMA.S_mo_317267

theorem mdiff_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (g i)) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℍ => ∑ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mdifferentiable_const
  | insert j s hj ih =>
    have h1 := h j (Finset.mem_insert_self j s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := h1.add h2
    have e : (fun z : ℍ => ∑ i ∈ insert j s, g i z) = g j + fun z : ℍ => ∑ i ∈ s, g i z := by
      funext z
      simp [Finset.sum_insert hj]
    rw [e]
    exact h3

theorem exp_bigO (b B : ℝ) (h : b ≤ B) :
    (fun z : ℍ => Real.exp (b * z.im)) =O[UpperHalfPlane.atImInfty]
      (fun z : ℍ => Real.exp (B * z.im)) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), one_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h z.im_pos.le)

theorem regular_sum {ι : Type*} [Fintype ι] (f : ℍ → ℂ) (hf : Regular f) (r : ι → G) :
    Regular (fun z => ∑ i, f (r i • z)) := by
  intro a
  have key : ∀ i, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : ℍ => f (r i • a • z)) ∧
      ∃ b : ℝ, (fun z : ℍ => f (r i • a • z)) =O[UpperHalfPlane.atImInfty]
        (fun z => Real.exp (b * z.im)) := by
    intro i
    have h := hf (r i * a)
    simpa only [mul_smul] using h
  constructor
  · exact mdiff_sum Finset.univ (fun i z => f (r i • a • z)) (fun i _ => (key i).1)
  · choose b hb using fun i => (key i).2
    refine ⟨∑ j, |b j|, ?_⟩
    have hi : ∀ i ∈ (Finset.univ : Finset ι), (fun z : ℍ => f (r i • a • z))
        =O[UpperHalfPlane.atImInfty] (fun z : ℍ => Real.exp ((∑ j, |b j|) * z.im)) := by
      intro i _
      refine (hb i).trans (exp_bigO _ _ ?_)
      exact (le_abs_self (b i)).trans
        (Finset.single_le_sum (f := fun j => |b j|) (fun j _ => abs_nonneg (b j))
          (Finset.mem_univ i))
    have e : (fun z : ℍ => (fun z : ℍ => ∑ i, f (r i • z)) (a • z))
        = ∑ i, fun z : ℍ => f (r i • a • z) := by
      funext z
      simp [Finset.sum_apply]
    rw [e]
    exact IsBigO.sum hi

end Mo317267

open UpperHalfPlane Filter Asymptotics in
open scoped MatrixGroups Manifold in
open OMA.S_mo_317267 in
theorem OMA.solution : type_of% @OMA.S_mo_317267.main := by
  intro M N _ _ _
  classical
  have hex : ∀ i : Image M N, ∃ x : G, x ∈ CongruenceSubgroup.Gamma M ∧ red N x = i.val :=
    fun i => Subgroup.mem_map.mp i.2
  choose r hr using hex
  refine ⟨r, hr, ?_⟩
  intro f hf
  refine ⟨Mo317267.regular_sum f hf.1 r, ?_⟩
  intro a ha z
  let abar : Image M N := ⟨red N a, Subgroup.mem_map_of_mem _ ha⟩
  show ∑ i, f (r i • a • z) = ∑ i, f (r i • z)
  rw [← Equiv.sum_comp (Equiv.mulRight abar) (fun i => f (r i • z))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Equiv.coe_mulRight]
  have hg : r i * a * (r (i * abar))⁻¹ ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem']
    have h1 := (hr i).2
    have h2 := (hr (i * abar)).2
    have h3 : red N (r i * a * (r (i * abar))⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, h1, h2, Subgroup.coe_mul]
      exact mul_inv_cancel _
    exact h3
  have h4 := hf.2 _ hg (r (i * abar) • z)
  rw [← mul_smul, inv_mul_cancel_right, mul_smul] at h4
  exact h4
