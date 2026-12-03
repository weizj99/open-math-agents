import OMAStatements.S_mo_386620

-- Problem: Multiplication law in a central simple algebra of dimension 9 over a global field
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_386620.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS386620

open OMA.S_mo_386620

theorem omega_eq (A B C : Mat) : omega A B C = (A * B * C).trace - (B * A * C).trace := by
  unfold omega
  rw [sub_mul, Matrix.trace_sub]

end LTS386620

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨?_, ?_⟩
  · intro A B C
    refine ⟨?_, ?_, ?_⟩
    · have e1 := Matrix.trace_mul_cycle B C A
      have e2 := Matrix.trace_mul_cycle B A C
      rw [LTS386620.omega_eq, LTS386620.omega_eq, e1, e2]
    · rw [LTS386620.omega_eq, sub_self]
    · rw [LTS386620.omega_eq, Matrix.trace_mul_cycle B A A, sub_self]
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![1/2, 0, 0; 0, -1/2, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]
      norm_num
    · simp [OMA.S_mo_386620.omega, Matrix.trace, Fin.sum_univ_three]
      norm_num
