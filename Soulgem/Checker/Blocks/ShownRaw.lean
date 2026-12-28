module

public import Soulgem.Checker.Blocks.Flat

@[expose] public section

namespace Soulgem

variable {Φ : Table} {pl : Place}

inductive Tree.HeadStep (Φ : Table) : Tree → Tree → Prop
  | app {f g a : Tree} : HeadStep Φ f g → HeadStep Φ (.app f a) (.app g a)
  | beta {D b a : Tree} : HeadStep Φ (.app (.lam D b) a) (b.put (argsAt [a]) 0)
  | zeta {A v b : Tree} : HeadStep Φ (.letE A v b) (b.put (argsAt [v]) 0)
  | delta {c : Name} {us : List RawLevel} {ps T v u} : Φ.decl c = some (.def ps T v) → (us.length = ps.length → Spelt (v.instL ps us) u) →
    HeadStep Φ (.const c us) u

def upVars (N : Nat → Prop) : Nat → Prop
  | 0 => False
  | i + 1 => N i

def Tree.Free (N : Nat → Prop) (t : Tree) : Prop := ∀ i, t.reads i → ¬ N i

inductive Tree.Shown (Φ : Table) : (Nat → Prop) → Tree → Prop
  | free {N t} : t.Free N → Shown Φ N t
  | pi {N A b} : A.Free N → Shown Φ (upVars N) b → Shown Φ N (.pi A b)
  | type {N i as} : N i → (∀ a ∈ as, a.Free N) → Shown Φ N ((Tree.bvar i).apps as)
  | step {N t u} : t.HeadStep Φ u → Shown Φ N u → Shown Φ N t

inductive Tree.ShownCtor (Φ : Table) : (Nat → Prop) → Tree → Prop
  | field {N A b} : A.Shown Φ N → ShownCtor Φ (upVars N) b → ShownCtor Φ N (.pi A b)
  | result {N i as} : N i → (∀ a ∈ as, a.Free N) → ShownCtor Φ N ((Tree.bvar i).apps as)

end Soulgem
