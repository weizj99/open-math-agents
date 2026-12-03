import OMAStatements.S_mo_294974

-- Problem: Is there a "big open cell" analogue for parabolic subgroups?
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_294974.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo294974

open OMA.S_mo_294974

/-- If `w = l * k` with `k ∈ P`, `B ≤ P` and the cell `B l B` is open, then `P w P` is open. -/
theorem cell_open {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (B P : Subgroup G) (l w k : G) (hBP : B ≤ P) (hk : k ∈ P) (hw : w = l * k)
    (hopen : IsOpen (cell B l)) : IsOpen (cell P w) := by
  have hEq : cell P w = ⋃ (p : P) (q : P), (fun x : G => (p : G) * x * (q : G)) ⁻¹' cell B l := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨p, q, rfl⟩
      refine ⟨p⁻¹, (⟨k, hk⟩ * q)⁻¹, (1 : B), (1 : B), ?_⟩
      subst hw
      simp only [Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_one]
      group
    · rintro ⟨p, q, b, b', h⟩
      have hb : (b : G) ∈ P := hBP b.2
      have hb' : (b' : G) ∈ P := hBP b'.2
      refine ⟨p⁻¹ * ⟨b, hb⟩, ⟨k, hk⟩⁻¹ * ⟨b', hb'⟩ * q⁻¹, ?_⟩
      have hg : g = (p : G)⁻¹ * ((b : G) * l * (b' : G)) * (q : G)⁻¹ := by
        rw [← h]; group
      subst hw
      rw [hg]
      simp only [Subgroup.coe_inv, Subgroup.coe_mul]
      group
  rw [hEq]
  refine isOpen_iUnion fun p => isOpen_iUnion fun q => ?_
  exact hopen.preimage (by fun_prop)

end Mo294974

theorem OMA.solution : type_of% @OMA.S_mo_294974.main := by
  intro G R _ _ _ B P N act neg Δ θ pos long levi w hBP hθ hker hlevi hopen hlong hpos hlevθ hlevΔ huniq
  have key : act (long * levi) = act w := by
    apply huniq
    · intro a ha
      obtain ⟨b, hb, hab⟩ := hlevθ a ha
      rw [map_mul, Equiv.Perm.mul_apply, hab]
      exact hlong b (hθ hb)
    · intro a ha
      rw [map_mul, Equiv.Perm.mul_apply]
      exact hpos _ (hlevΔ a ha)
  have hm : (long * levi)⁻¹ * w ∈ act.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, key]
    simp
  have hmP : (((long * levi)⁻¹ * w : N) : G) ∈ P := hker _ hm
  refine Mo294974.cell_open B P (long : G) (w : G)
    ((levi : G) * (((long * levi)⁻¹ * w : N) : G)) hBP (P.mul_mem hlevi hmP) ?_ hopen
  simp only [Subgroup.coe_inv, Subgroup.coe_mul]
  group
