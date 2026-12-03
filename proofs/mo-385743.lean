import OMAStatements.S_mo_385743

-- Problem: Indices of Coxeter groups in themselves
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_385743.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace LTS385743

def phi (m : ZMod 0) : DihedralGroup 0 → DihedralGroup 0
  | DihedralGroup.r z => DihedralGroup.r (m * z)
  | DihedralGroup.sr z => DihedralGroup.sr (m * z)

theorem phi_mul (m : ZMod 0) (a b : DihedralGroup 0) :
    phi m (a * b) = phi m a * phi m b := by
  rcases a with a | a <;> rcases b with b | b
  · simp only [phi, DihedralGroup.r_mul_r, mul_add]
  · simp only [phi, DihedralGroup.r_mul_sr, mul_sub]
  · simp only [phi, DihedralGroup.sr_mul_r, mul_add]
  · simp only [phi, DihedralGroup.sr_mul_sr, mul_sub]

theorem key (m : ZMod 0) (hm : m ≠ 0) (a b : ZMod 0) (h : m * a = m * b) : a = b := by
  have hm' : (m : ℤ) ≠ 0 := hm
  have h' : (m : ℤ) * (a : ℤ) = m * b := h
  exact Int.eq_of_mul_eq_mul_left hm' h'

theorem phi_inj (m : ZMod 0) (hm : m ≠ 0) : Function.Injective (phi m) := by
  rintro (a | a) (b | b) h
  · change DihedralGroup.r (m * a) = DihedralGroup.r (m * b) at h
    rw [key m hm a b (DihedralGroup.r.inj h)]
  · change DihedralGroup.r (m * a) = DihedralGroup.sr (m * b) at h
    cases h
  · change DihedralGroup.sr (m * a) = DihedralGroup.r (m * b) at h
    cases h
  · change DihedralGroup.sr (m * a) = DihedralGroup.sr (m * b) at h
    rw [key m hm a b (DihedralGroup.sr.inj h)]

end LTS385743

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  exact ⟨MonoidHom.mk' (LTS385743.phi m) (LTS385743.phi_mul m), LTS385743.phi_inj m hm,
    fun _ => rfl, fun _ => rfl⟩
