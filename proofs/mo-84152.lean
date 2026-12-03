import OMAStatements.S_mo_84152

-- Problem: Elliptic curve with no points in a number field
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_84152.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo84152

/-- Descent: every integer solution of `Y² = q X² + a Z²` has `Z = 0`. -/
theorem key (q : ℕ) (hq : q.Prime) (a : ℤ)
    (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ∀ n : ℕ, ∀ X Y Z : ℤ, Z.natAbs = n → Y ^ 2 = q * X ^ 2 + a * Z ^ 2 → Z = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X Y Z hZ h
    by_contra hZ0
    have := Fact.mk hq
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hq0 : (q : ℤ) ≠ 0 := hqp.ne_zero
    by_cases hd : (q : ℤ) ∣ Z
    · obtain ⟨Z', rfl⟩ := hd
      have hY : (q : ℤ) ∣ Y := by
        have : (q : ℤ) ∣ Y ^ 2 := ⟨X ^ 2 + a * q * Z' ^ 2, by rw [h]; ring⟩
        exact hqp.dvd_of_dvd_pow this
      obtain ⟨Y', rfl⟩ := hY
      have h2 : (q : ℤ) * Y' ^ 2 = X ^ 2 + a * q * Z' ^ 2 := by
        apply mul_left_cancel₀ hq0
        linear_combination h
      have hX : (q : ℤ) ∣ X := by
        have : (q : ℤ) ∣ X ^ 2 := ⟨Y' ^ 2 - a * Z' ^ 2, by linear_combination -h2⟩
        exact hqp.dvd_of_dvd_pow this
      obtain ⟨X', rfl⟩ := hX
      have h3 : Y' ^ 2 = q * X' ^ 2 + a * Z' ^ 2 := by
        apply mul_left_cancel₀ hq0
        linear_combination h2
      have hZ'0 : Z' ≠ 0 := by
        rintro rfl
        exact hZ0 (by simp)
      have hlt : Z'.natAbs < n := by
        rw [← hZ, Int.natAbs_mul, Int.natAbs_natCast]
        have h1 : 0 < Z'.natAbs := Int.natAbs_pos.mpr hZ'0
        have h2 := hq.two_le
        nlinarith
      exact hZ'0 (ih Z'.natAbs hlt X' Y' Z' rfl h3)
    · have hz : (Z : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hd
      have hc := congrArg (Int.cast : ℤ → ZMod q) h
      push_cast at hc
      rw [ZMod.natCast_self, zero_mul, zero_add] at hc
      apply ha
      refine ⟨(Y : ZMod q) / Z, ?_⟩
      rw [div_pow, hc, mul_div_assoc, div_self (pow_ne_zero 2 hz), mul_one]

end Mo84152

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq ha
  have main1 : ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a := by
    rintro ⟨x, y, h⟩
    have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have hk := Mo84152.key q hq a ha _ (x.num * y.den) (y.num * x.den) (x.den * y.den) rfl (by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hx, hy]
      linear_combination ((x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2) * h)
    have hxd := x.den_ne_zero
    have hyd := y.den_ne_zero
    rcases mul_eq_zero.mp hk with h0 | h0
    · exact hxd (by exact_mod_cast h0)
    · exact hyd (by exact_mod_cast h0)
  refine ⟨main1, ?_⟩
  rintro ⟨x, y, h⟩
  exact main1 ⟨x ^ 2, y, by rw [h]; ring⟩
