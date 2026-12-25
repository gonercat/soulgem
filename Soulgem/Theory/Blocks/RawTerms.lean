module

public import Soulgem.Theory.Blocks.Closed
public import Soulgem.Theory.Truth.StdBlocks

@[expose] public section

namespace Soulgem

namespace Tree

def lift (s : Nat) : Nat → Tree → Tree
  | _, atom k A => atom k A
  | c, bvar i => bvar (if i < c then i else i + s)
  | _, sort l => sort l
  | _, const a us => const a us
  | c, app f a => app (f.lift s c) (a.lift s c)
  | c, lam A b => lam (A.lift s c) (b.lift s (c + 1))
  | c, pi A b => pi (A.lift s c) (b.lift s (c + 1))
  | c, letE A v b => letE (A.lift s c) (v.lift s c) (b.lift s (c + 1))
  | c, proj S i e => proj S i (e.lift s c)
  | _, lit l => lit l

def put (W : Nat → Tree) : Nat → Tree → Tree
  | _, atom k A => atom k A
  | d, bvar i => if i < d then bvar i else (W (i - d)).lift d 0
  | _, sort l => sort l
  | _, const a us => const a us
  | d, app f a => app (f.put W d) (a.put W d)
  | d, lam A b => lam (A.put W d) (b.put W (d + 1))
  | d, pi A b => pi (A.put W d) (b.put W (d + 1))
  | d, letE A v b => letE (A.put W d) (v.put W d) (b.put W (d + 1))
  | d, proj S i e => proj S i (e.put W d)
  | _, lit l => lit l

def spine : Tree → List Tree → Tree × List Tree
  | .app f a, as => f.spine (a :: as)
  | t, as => (t, as)

end Tree

def Tree.cut : Nat → Tree → Option (Tree × Tree)
  | 0, t => some (.sort .zero, t)
  | k + 1, .pi A b => (b.cut k).map fun x => (.pi A x.1, x.2)
  | _ + 1, _ => none

instance Tree.decNames (n : Name) : ∀ t : Tree, Decidable (n ∈ t.names)
  | .atom _ A => decNames n A
  | .bvar _ | .sort _ | .lit _ => .isFalse id
  | .const c _ => inferInstanceAs (Decidable (n = c))
  | .app f a => @instDecidableOr _ _ (decNames n f) (decNames n a)
  | .lam A b | .pi A b => @instDecidableOr _ _ (decNames n A) (decNames n b)
  | .letE A v b => @instDecidableOr _ _ (@instDecidableOr _ _ (decNames n A) (decNames n v)) (decNames n b)
  | .proj S _ e => @instDecidableOr _ _ (inferInstanceAs (Decidable (n = S))) (decNames n e)

def Tree.ownApp (S : Name) (ps : List Name) (np d : Nat) : Tree :=
  Tree.apps (.const S (ps.map .param)) ((List.range np).map fun i => .bvar (d - 1 - i))

inductive Spelt : Tree → Tree → Prop
  | refl (t : Tree) : Spelt t t
  | app {f g a b : Tree} : Spelt f g → Spelt a b → Spelt (.app f a) (.app g b)
  | lam {a b a' b' : Tree} : Spelt a a' → Spelt b b' → Spelt (.lam a b) (.lam a' b')
  | pi {a b a' b' : Tree} : Spelt a a' → Spelt b b' → Spelt (.pi a b) (.pi a' b')
  | sort {l l' : RawLevel} : (∀ {ℓ : Nat} (lv : Name → Metalean.Level ℓ), l.eval lv = l'.eval lv) → Spelt (.sort l) (.sort l')
  | const {c : Name} {ls ls' : List RawLevel} :
    (∀ {ℓ : Nat} (lv : Name → Metalean.Level ℓ), ls.map (·.eval lv) = ls'.map (·.eval lv)) → Spelt (.const c ls) (.const c ls')
  | proj {S : Name} {i : Nat} {a b : Tree} : Spelt a b → Spelt (.proj S i a) (.proj S i b)
  | letE {a a' v v' b b' : Tree} : Spelt a a' → Spelt v v' → Spelt b b' → Spelt (.letE a v b) (.letE a' v' b')

def RawBlock.rest (b : RawBlock) (t : Tree) : Tree := ((t.cut b.nparams).map Prod.snd).getD (.sort .zero)

end Soulgem
