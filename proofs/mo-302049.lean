import OMAStatements.S_mo_302049

-- Problem: Refined f- and h-partition polynomials of the associahedra
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_302049.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo302049
open OMA.S_mo_302049

mutual
def e : FTree → Blocks
  | .leaf => .tip
  | .fork l r t => .push (e l) (eL t) (e r)
def eL : FList → Kids
  | .nil => .nil
  | .cons h t => .cons (e h) (eL t)
end

mutual
def g : Blocks → FTree
  | .tip => .leaf
  | .push h t s => .fork (g h) (g s) (gL t)
def gL : Kids → FList
  | .nil => .nil
  | .cons h t => .cons (g h) (gL t)
end

mutual
theorem ge : ∀ t : FTree, g (e t) = t
  | .leaf => by simp [e, g]
  | .fork l r t => by simp [e, g, ge l, ge r, geL t]
theorem geL : ∀ t : FList, gL (eL t) = t
  | .nil => by simp [eL, gL]
  | .cons h t => by simp [eL, gL, ge h, geL t]
end

mutual
theorem eg : ∀ t : Blocks, e (g t) = t
  | .tip => by simp [e, g]
  | .push h t s => by simp [e, g, eg h, eg s, egL t]
theorem egL : ∀ t : Kids, eL (gL t) = t
  | .nil => by simp [eL, gL]
  | .cons h t => by simp [eL, gL, eg h, egL t]
end

theorem len_eL : ∀ t : FList, (eL t).len = t.len
  | .nil => by simp [eL, Kids.len, FList.len]
  | .cons h t => by simp [eL, Kids.len, FList.len, len_eL t]

mutual
theorem vert : ∀ t : FTree, (e t).vertices = t.leaves
  | .leaf => by simp [e, Blocks.vertices, FTree.leaves]
  | .fork l r t => by
      simp only [e, Blocks.vertices, FTree.leaves, vert l, vert r, vertL t]
      omega
theorem vertL : ∀ t : FList, (eL t).vertices = t.leaves
  | .nil => by simp [eL, Kids.vertices, FList.leaves]
  | .cons h t => by
      simp only [eL, Kids.vertices, FList.leaves, vert h, vertL t]
end

mutual
theorem siz : ∀ t : FTree, (e t).sizes.map Nat.succ = t.arities
  | .leaf => by simp [e, Blocks.sizes, FTree.arities]
  | .fork l r t => by
      simp only [e, Blocks.sizes, FTree.arities, Multiset.map_cons, Multiset.map_add,
        siz l, siz r, sizL t, len_eL]
      rw [add_comm r.arities l.arities]
theorem sizL : ∀ t : FList, (eL t).sizes.map Nat.succ = t.arities
  | .nil => by simp [eL, Kids.sizes, FList.arities]
  | .cons h t => by
      simp only [eL, Kids.sizes, FList.arities, Multiset.map_add, siz h, sizL t]
end

end Mo302049

theorem OMA.solution : type_of% @OMA.S_mo_302049.main :=
  ⟨⟨Mo302049.e, Mo302049.g, Mo302049.ge, Mo302049.eg⟩,
    fun t => ⟨Mo302049.vert t, Mo302049.siz t⟩⟩
