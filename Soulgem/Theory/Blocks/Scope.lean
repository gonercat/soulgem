module

public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Blocks.Skeleton

/-! Worlds over the opened binders of a block: which variables there are, and what a fact about raw terms says there. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {pl : Place}

inductive RRole where
  | param
  | type (k : Nat × Nat)
  | plain
  | recursive

namespace RRole

def Fixed : RRole → Prop
  | .type _ => False
  | _ => True

def Plain : RRole → Prop
  | .param | .plain => True
  | _ => False

end RRole

abbrev Locals := List ((Nat × Tree) × RRole)

namespace Locals

def Has (L : Locals) (t : Tree) : Prop := ∀ x ∈ t.atoms, ∃ r, (x, r) ∈ L ∧ True

theorem Has.cons {L : Locals} {t : Tree} (h : L.Has t) (y) : Has (y :: L) t :=
  fun x hx => (h x hx).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

end Locals

end Soulgem
