module

public import Soulgem.Theory.Blocks.RawTerms

/-! A nested block as a mutual one: every container at parameters that name the block becomes a type of its own. -/

@[expose] public section

namespace Soulgem

open Metalean

namespace RawLevel

def base : RawLevel → RawLevel × Nat
  | succ a => (a.base.1, a.base.2 + 1)
  | a => (a, 0)

def positive : RawLevel → Bool
  | succ _ => true
  | max a b => a.positive || b.positive
  | imax _ b => b.positive
  | _ => false

def hasParam : RawLevel → Bool
  | param _ => true
  | succ a => a.hasParam
  | max a b | imax a b => a.hasParam || b.hasParam
  | zero => false

def hasPart (a b : RawLevel) : Bool := match a with
  | max l r => l = b ∨ r = b
  | _ => false

def mkMax (a b : RawLevel) : RawLevel :=
  if b = zero then a else if a = zero ∨ b.hasPart a then b else if a.hasPart b then a
  else if a.base.1 = b.base.1 then (if a.base.2 > b.base.2 then a else b) else max a b

def mkIMax (a b : RawLevel) : RawLevel :=
  if b.positive then a.mkMax b else if b = zero ∨ a = zero ∨ a = succ zero ∨ a = b then b else imax a b

def put (ps : List Name) (ls : List RawLevel) (l : RawLevel) : RawLevel :=
  if l.hasParam ∧ ls ≠ [] then match l with
    | succ a => succ (a.put ps ls)
    | max a b => (a.put ps ls).mkMax (b.put ps ls)
    | imax a b => (a.put ps ls).mkIMax (b.put ps ls)
    | l => l.subst ps ls
  else l

end RawLevel

def Tree.putL (ps : List Name) (ls : List RawLevel) : Tree → Tree
  | .sort l => .sort (l.put ps ls)
  | .const c us => .const c (us.map (·.put ps ls))
  | .app f a => .app (f.putL ps ls) (a.putL ps ls)
  | .lam A b => .lam (A.putL ps ls) (b.putL ps ls)
  | .pi A b => .pi (A.putL ps ls) (b.putL ps ls)
  | .letE A v b => .letE (A.putL ps ls) (v.putL ps ls) (b.putL ps ls)
  | .proj S i e => .proj S i (e.putL ps ls)
  | t => t

def Tree.isMark (r : Name) : Tree → Bool
  | .proj S _ _ => S = r
  | _ => false

def Tree.unmark (r : Name) : Tree → Tree
  | .proj S i t => if S = r then t.unmark r else .proj S i (t.unmark r)
  | .app f a => .app (f.unmark r) (a.unmark r)
  | .lam A b => .lam (A.unmark r) (b.unmark r)
  | .pi A b => .pi (A.unmark r) (b.unmark r)
  | .letE A v b => .letE (A.unmark r) (v.unmark r) (b.unmark r)
  | t => t

def Tree.unmarkRest (r : Name) : Nat → Tree → Tree
  | 0, t => t.unmark r
  | n + 1, .pi A b => .pi A (b.unmarkRest r n)
  | _ + 1, t => t

def RawBlock.unmark (r : Name) (b : RawBlock) : RawBlock := { b with ctors := b.ctors.map fun k => { k with type := k.type.unmarkRest r b.nparams } }

def RawBlock.typeNames (b : RawBlock) : List Name := b.types.map fun t => t.name

structure Nest where
  block : RawBlock
  levels : List RawLevel
  args : List Tree

namespace Nest

def unmark (r : Name) (K : Nest) : Nest := ⟨K.block.unmark r, K.levels, K.args.map (·.unmark r)⟩

def type (K : Nest) (s : Nat) : Tree :=
  Tree.apps (.const (K.block.typeNames.getD s .anonymous) K.levels) K.args

def rest (K : Nest) (ps : List Name) (t : Tree) : Tree :=
  ((K.block.rest t).putL ps K.levels).put (fun i => K.args.reverse.getD i (.sort .zero)) 0

end Nest

namespace RawBlock

variable (find : Name → Option RawBlock) (b : RawBlock)

def auxName (p : Nat) : Name := (b.typeNames.headD .anonymous).str s!"rec_{p + 1}"

/-- The name of the first recursor. Neither the constructors nor earlier declarations have it, so its projections can serve as marks: `.proj b.mark k t` stands
for `t` with something that Lean compares and the records leave out, the name or kind of a binder, at its type, or an annotation. -/
def mark : Name := (b.typeNames.headD .anonymous).str "rec"

def nestAt (d : Nat) (t : Tree) : Option (Nest × Nat × List Tree) :=
  match t.spine [] with
  | (.const c us, as) => (find c).bind fun k =>
      if k.nparams ≤ as.length ∧ ∃ a ∈ as.take k.nparams, ∃ n ∈ b.typeNames, n ∈ a.names then
        some (⟨k, us, (as.take k.nparams).map (·.put (fun i => .bvar (i - d)) 0)⟩, k.typeNames.idxOf c, as.drop k.nparams)
      else none
  | _ => none

/-- `t` with its containers replaced; new ones join the list. There is no result if the parameters of a container read one of the `d` binders. -/
def unnest (d : Nat) (t : Tree) (L : List Nest) : Option (Tree × List Nest) :=
  match b.nestAt find d t with
  | some (K, s, is) =>
    if ((K.type s).lift d 0).apps is = t then
      let i := L.findIdx fun K' => K'.type 0 = K.type 0
      let L := if i = L.length then L ++ [K] else L
      some ((Tree.ownApp (b.auxName (((L.take i).map (·.block.types.length)).sum + s)) b.params b.nparams (b.nparams + d)).apps is, L)
    else none
  | none => match t with
    | .app f a => if f.isMark b.mark then none else (unnest d f L).bind fun x => (unnest d a x.2).map fun y => (.app x.1 y.1, y.2)
    | .lam A t => (unnest d A L).bind fun x => (unnest (d + 1) t x.2).map fun y => (.lam x.1 y.1, y.2)
    | .pi A t => (unnest d A L).bind fun x => (unnest (d + 1) t x.2).map fun y => (.pi x.1 y.1, y.2)
    | .letE A v t => (unnest d A L).bind fun x => (unnest d v x.2).bind fun y => (unnest (d + 1) t y.2).map fun z =>
        (.letE x.1 y.1 z.1, z.2)
    | .proj S i e => (unnest d e L).map fun x => (.proj S i x.1, x.2)
    | t => some (t, L)

def thread {α β σ : Type} (f : α → σ → Option (β × σ)) : List α → σ → Option (List β × σ)
  | [], L => some ([], L)
  | a :: as, L => (f a L).bind fun x => (thread f as x.2).map fun y => (x.1 :: y.1, y.2)

def self : Nest := ⟨b, [], (List.range b.nparams).map fun i => .bvar (b.nparams - 1 - i)⟩

def unnestFrom : (n i : Nat) → List Nest → Option (List (List Tree) × List Nest)
  | 0, _, _ => none
  | n + 1, i, L => match (b.self :: L)[i]? with
    | none => some ([], L)
    | some K => (thread (thread (unnest find b 0)) (K.block.types.map fun t => (K.block.ctorsOf t.name).map fun k =>
        K.rest k.params k.type) L).bind fun x => (unnestFrom n (i + 1) x.2).map fun y => (x.1 ++ y.1, y.2)

/-- `L`: the containers of the block, nested ones included, in the order in which they are met. `cs`: the constructors of its types and of theirs. -/
def Unnests (L : List Nest) (cs : List (List Tree)) : Prop := ∃ n, b.unnestFrom find n 0 ([]) = some (cs, L)

def unnestedTypes (L : List Nest) : List (Name × Tree) :=
  (b.self :: L).flatMap (fun K => K.block.types.map fun t => K.rest t.params t.type) |>.mapIdx fun j t =>
    ((b.typeNames ++ (List.range j).map b.auxName).getD j .anonymous, t)

theorem unnestFrom_mono {n i : Nat} {L : List Nest} {x} (h : b.unnestFrom find n i L = some x) : b.unnestFrom find (n + 1) i L = some x := by
  induction n generalizing i L x with
  | zero => cases h
  | succ n ih =>
    rw [unnestFrom] at h ⊢
    split at h
    · exact h
    · next K e =>
      obtain ⟨y, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, h3, h4⟩ := Option.map_eq_some_iff.mp h2
      exact Option.bind_eq_some_iff.mpr ⟨y, h1, Option.map_eq_some_iff.mpr ⟨z, ih h3, h4⟩⟩

theorem Unnests.unique {L L' : List Nest} {cs cs'} (h : b.Unnests find L cs) (h' : b.Unnests find L' cs') : L = L' ∧ cs = cs' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  have up : ∀ {n x} (k : Nat), b.unnestFrom find n 0 ([]) = some x → b.unnestFrom find (n + k) 0 ([]) = some x := fun k h => by
    induction k with
    | zero => exact h
    | succ k ih => exact unnestFrom_mono find b ih
  have e := (up m h).symm.trans (Nat.add_comm n m ▸ up n h')
  cases e
  exact ⟨rfl, rfl⟩

end RawBlock

end Soulgem
