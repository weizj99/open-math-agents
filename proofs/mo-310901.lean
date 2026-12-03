import OMAStatements.S_mo_310901

-- Problem: Lattice points in a rotated product-of-balls
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_310901.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_310901.main := by
  intro k
  constructor
  · have hinj : Function.Injective (fun z : ℤ => 2 * z) := by
      intro a b h
      dsimp only at h
      omega
    rw [Finset.card_image_of_injective _ hinj, Int.card_Icc]
    omega
  · intro z
    rw [abs_le, Finset.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
