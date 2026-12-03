import OMAStatements.S_mo_509992

-- Problem: Confusion about the proof of lemma 2.4.3 from Kapranov's "Heisenberg doubles and derived categories"
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_509992.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo509992

/-- multiplication by 2, `Z/2 -> Z/4` -/
def dbl : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun x => if x = 0 then 0 else 2) (by decide)

/-- multiplication by 2, `Z/4 -> Z/4` -/
def two : ZMod 4 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun x => 2 * x) (by decide)

/-- reduction mod 2, `Z/4 -> Z/2` -/
def red : ZMod 4 →+ ZMod 2 :=
  AddMonoidHom.mk' (fun x => if x = 0 ∨ x = 2 then 0 else 1) (by decide)

theorem dbl_inj : Function.Injective dbl := by
  intro a b; revert a b; decide

theorem red_surj : Function.Surjective red := by
  intro b; revert b; decide

theorem ex1 : OMA.S_mo_509992.ExactAt dbl two := by
  intro y; revert y; decide

theorem ex2 : OMA.S_mo_509992.ExactAt two red := by
  intro y; revert y; decide

theorem ex3 : OMA.S_mo_509992.ExactAt dbl red := by
  intro y; revert y; decide

theorem no_section (s : ZMod 2 →+ ZMod 4) (hs : red.comp s = AddMonoidHom.id (ZMod 2)) :
    False := by
  have h1 : red (s 1) = 1 := DFunLike.congr_fun hs 1
  have h2 : s 1 + s 1 = 0 := by
    rw [← map_add]
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h, map_zero]
  generalize s 1 = e at h1 h2
  revert e
  decide

end Mo509992

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509992.main) := by
  intro h
  obtain ⟨s, hs⟩ := h (ZMod 2) (ZMod 4) (ZMod 4) (ZMod 2) (ZMod 4)
    Mo509992.dbl Mo509992.two Mo509992.red Mo509992.dbl Mo509992.red
    Mo509992.dbl_inj Mo509992.ex1 Mo509992.ex2 Mo509992.red_surj
    Mo509992.dbl_inj Mo509992.ex3 Mo509992.red_surj
    ⟨AddMonoidHom.id _, rfl⟩ ⟨AddMonoidHom.id _, rfl⟩
  exact Mo509992.no_section s hs
