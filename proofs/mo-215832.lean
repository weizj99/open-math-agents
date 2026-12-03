import OMAStatements.S_mo_215832

-- Problem: Changing the sign in the definition of the cocommutator of a coboundary Lie bialgebra
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_215832.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace CotAux
open OMA.S_mo_215832
open scoped TensorProduct

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

lemma coad_apply (x : L) (f : Dual k L) (y : L) : coad x f y = -f ⁅x, y⁆ := by
  simp [coad]

lemma cot_fst (p q : L × Dual k L) : (cot p q).1 = ⁅p.1, q.1⁆ := rfl

lemma cot_snd (p q : L × Dual k L) : (cot p q).2 = coad p.1 q.2 - coad q.1 p.2 := rfl

lemma c1 (a : L) (f g : Dual k L) (x : L) :
    dualBr a f g x = pairT f g (delta (a ⊗ₜ[k] a) x) := by
  have hf : f ⁅a, x⁆ = -f ⁅x, a⁆ := by rw [← lie_skew x a, map_neg, neg_neg]
  have hg : g ⁅a, x⁆ = -g ⁅x, a⁆ := by rw [← lie_skew x a, map_neg, neg_neg]
  simp [dualBr, pairT, delta, coad_apply, hf, hg, map_sub]
  ring

lemma c2 (p q r : L × Dual k L) : cot p (cot q r) = cot (cot p q) r + cot q (cot p r) := by
  apply Prod.ext
  · simp only [cot_fst, Prod.fst_add]
    exact leibniz_lie p.1 q.1 r.1
  · apply LinearMap.ext
    intro y
    simp [cot_fst, cot_snd, coad_apply, lie_lie, map_sub]
    ring

lemma c3 (p : L × Dual k L) : cot p p = 0 := by
  apply Prod.ext
  · simp [cot_fst]
  · simp [cot_snd]

lemma c4a (p q r : L × Dual k L) : cot (p + q) r = cot p r + cot q r := by
  apply Prod.ext
  · simp [cot_fst]
  · apply LinearMap.ext
    intro y
    simp [cot_snd, coad_apply]
    ring

lemma c4b (p q r : L × Dual k L) : cot p (q + r) = cot p q + cot p r := by
  apply Prod.ext
  · simp [cot_fst]
  · apply LinearMap.ext
    intro y
    simp [cot_snd, coad_apply]
    ring

lemma c5a (c : k) (p q : L × Dual k L) : cot (c • p) q = c • cot p q := by
  apply Prod.ext
  · simp [cot_fst]
  · apply LinearMap.ext
    intro y
    simp [cot_snd, coad_apply]
    ring

lemma c5b (c : k) (p q : L × Dual k L) : cot p (c • q) = c • cot p q := by
  apply Prod.ext
  · simp [cot_fst]
  · apply LinearMap.ext
    intro y
    simp [cot_snd, coad_apply]
    ring

lemma c6 (x y : L) : cot (x, (0 : Dual k L)) (y, 0) = (⁅x, y⁆, 0) := by
  apply Prod.ext
  · simp [cot_fst]
  · apply LinearMap.ext
    intro z
    simp [cot_snd, coad_apply]

lemma c7 (a : L) (f g : Dual k L) :
    cot (graph a f) (graph a g) = graph a (dualBr a f g) := by
  apply Prod.ext
  · simp [cot_fst, graph, dualBr, coad_apply]
  · apply LinearMap.ext
    intro y
    simp [cot_snd, graph, dualBr, coad_apply]
    ring

lemma c8 (a : L) (p : L × Dual k L) :
    ∃! z : L × Dual k L, p = (z.1, 0) + graph a z.2 := by
  refine ⟨(p.1 + p.2 a • a, p.2), ?_, ?_⟩
  · apply Prod.ext
    · simp [graph]
    · simp [graph]
  · rintro ⟨z1, z2⟩ h
    have h2 : p.2 = z2 := by simpa [graph] using congrArg Prod.snd h
    have h1 : p.1 = z1 + -(z2 a • a) := by simpa [graph] using congrArg Prod.fst h
    apply Prod.ext
    · simp [h1, h2]
    · simp [h2]

end CotAux

theorem OMA.solution : type_of% @OMA.S_mo_215832.main := by
  intro k L _ _ _ a _
  exact ⟨CotAux.c1 a, CotAux.c2, CotAux.c3,
    fun p q r => ⟨CotAux.c4a p q r, CotAux.c4b p q r⟩,
    fun c p q => ⟨CotAux.c5a c p q, CotAux.c5b c p q⟩,
    CotAux.c6, CotAux.c7 a, CotAux.c8 a⟩
