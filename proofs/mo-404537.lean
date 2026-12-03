import OMAStatements.S_mo_404537

-- Problem: Automorphism groups of simple groups of Lie type
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_404537.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo404537

open Matrix Matrix.ProjGenLinGroup Matrix.SpecialLinearGroup

variable {n : ℕ} {F : Type} [Field F]

/-- The subgroup of `n`-th powers of units. -/
abbrev powSub (n : ℕ) (F : Type) [Field F] : Subgroup Fˣ := (powMonoidHom n : Fˣ →* Fˣ).range

theorem det_scalar (u : Fˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) u) = u ^ n := by
  ext
  simp

/-- The determinant modulo `n`-th powers, as a map on `PGL`. -/
noncomputable def detBar (n : ℕ) (F : Type) [Field F] :
    ProjGenLinGroup (Fin n) F →* Fˣ ⧸ powSub n F :=
  ProjGenLinGroup.lift ((QuotientGroup.mk' (powSub n F)).comp GeneralLinearGroup.det) <| by
    ext u
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, det_scalar]
    exact ⟨u, rfl⟩

theorem detBar_mk (g : GL (Fin n) F) :
    detBar n F (ProjGenLinGroup.mk g) = QuotientGroup.mk' (powSub n F) (GeneralLinearGroup.det g) :=
  rfl

theorem detBar_surjective (hn : 0 < n) : Function.Surjective (detBar n F) := by
  intro y
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (powSub n F) y
  obtain ⟨A, hA⟩ := GeneralLinearGroup.det_surjective (n := Fin n) u
  exact ⟨ProjGenLinGroup.mk A, by rw [detBar_mk, hA]⟩

theorem range_le_ker :
    (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range ≤ (detBar n F).ker := by
  rintro _ ⟨x, rfl⟩
  induction x using QuotientGroup.induction_on with | H X =>
  rw [MonoidHom.mem_ker]
  change detBar n F (ProjGenLinGroup.mk (toGL X)) = 1
  rw [detBar_mk]
  have : GeneralLinearGroup.det (toGL X) = 1 := by
    ext
    simp
  rw [this]
  rfl

theorem ker_le_range :
    (detBar n F).ker ≤ (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range := by
  intro g hg
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [MonoidHom.mem_ker, detBar_mk, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hg
  obtain ⟨u, hu⟩ := hg
  have hu' : u ^ n = g.det := hu
  obtain ⟨r, hr⟩ : ∃ r : Fˣ, r ^ Fintype.card (Fin n) * g.det = 1 :=
    ⟨u⁻¹, by rw [← hu']; simp⟩
  simp only [Units.ext_iff, Units.val_mul, Units.val_pow_eq_pow_val,
    GeneralLinearGroup.val_det_apply, ← Matrix.det_smul g.1 r.1, Units.val_one] at hr
  let X : SpecialLinearGroup (Fin n) F := ⟨r.1 • g.1, hr⟩
  have hX : (X : Matrix (Fin n) (Fin n) F) = r.1 • g.1 := rfl
  refine ⟨QuotientGroup.mk X, ?_⟩
  change ProjGenLinGroup.mk (toGL X) = ProjGenLinGroup.mk g
  rw [mk_eq_mk_iff]
  refine ⟨r⁻¹, Units.ext ?_⟩
  rw [Units.val_mul, coe_GL_coe_matrix, hX]
  simp only [Units.val_mul, coe_GL_coe_matrix, GeneralLinearGroup.coe_scalar]
  simp [← Matrix.mul_smul, ← Matrix.diagonal_smul, Pi.smul_def, smul_eq_mul]

theorem index_eq [Fintype F] (hn : 0 < n) :
    (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range.index =
      n.gcd (Fintype.card F - 1) := by
  classical
  have hker : (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range =
      (detBar n F).ker := le_antisymm range_le_ker ker_le_range
  rw [hker, Subgroup.index_ker, MonoidHom.range_eq_top.mpr (detBar_surjective hn),
    Nat.card_congr (Subgroup.topEquiv (G := Fˣ ⧸ powSub n F)).toEquiv]
  change (powSub n F).index = _
  have h1 : (powSub n F).index * Nat.card (powSub n F) = Nat.card Fˣ :=
    Subgroup.index_mul_card _
  have h2 : Nat.card (powSub n F) = Nat.card Fˣ / (Nat.card Fˣ).gcd n :=
    IsCyclic.card_powMonoidHom_range Fˣ n
  have h3 : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hpos : 0 < Nat.card Fˣ := Nat.card_pos
  rw [← h3, Nat.gcd_comm]
  set c := Nat.card Fˣ with hc
  have hdvd : c.gcd n ∣ c := Nat.gcd_dvd_left c n
  have hgpos : 0 < c.gcd n := Nat.gcd_pos_of_pos_left n hpos
  have hqpos : 0 < c / c.gcd n := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hgpos
  have h4 : c.gcd n * (c / c.gcd n) = c := Nat.mul_div_cancel' hdvd
  rw [h2] at h1
  exact Nat.eq_of_mul_eq_mul_right hqpos (h1.trans h4.symm)

end Mo404537

theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  exact Mo404537.index_eq hn
