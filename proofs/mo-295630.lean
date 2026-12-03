import OMAStatements.S_mo_295630

-- Problem: epimorphism of fppf sheaves is an fppf morphism
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_295630.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_295630.main := by
  refine ⟨fun z => rfl, ?_, ?_⟩
  · intro hflat
    have h2 : (2 : ℤ) ∈ ℤ⁰ := mem_nonZeroDivisors_of_ne_zero (by norm_num)
    have hinj : IsSMulRegular (ℤ × ZMod 2) (2 : ℤ) :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors h2
    have e : (2 : ℤ) • (((0 : ℤ), (1 : ZMod 2)) : ℤ × ZMod 2)
        = (2 : ℤ) • (0 : ℤ × ZMod 2) := by
      refine Prod.ext ?_ ?_
      · simp
      · decide
    have h := hinj e
    exact absurd (congrArg Prod.snd h) (by decide)
  · intro R _ x y hx hx2 hy hy2
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination hx + hy
    · linear_combination hx2 + hy2 + y * hx
    · linear_combination -hx
    · linear_combination hx2 + hx
