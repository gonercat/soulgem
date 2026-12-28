module

public import Soulgem.Checker.Blocks.Delivered
public import Soulgem.Rules.Connect.Walk
public import Soulgem.Rules.Connect.Respell
public import Soulgem.Rules.Connect.Recs
public import Soulgem.Rules.Connect.Names

/-! The block of the rules that a delivered block stands for. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term
open Port (tm lv)

/-- `t` without `m` variables that it does not read, above the `k` innermost ones. -/
def lower (m k : Nat) (t : Term) : Term := t.subst fun i => .var (if i < k then i else i - m)

section
variable (Φ : Table) (r : RawBlock) (S F : DSkel)

/-- The form of a field of the second block, `k` binders below the `m` variables for types. -/
def formOf (ps : List Name) (m : Nat) : Nat → DForm → Option (Tele × Nat × List Term)
  | _, .const => none
  | k, .pi A φ => (formOf ps m (k + 1) φ).map fun (γ, x) => (lower m k (tm ps A) :: γ, x)
  | k, .recur j is => some ([], j.2, is.map fun t => lower m k (tm ps t))

def ctorOf (p c : Nat) (q : Soulgem.Ctor) (C : DCtor) : LeanRules.Ctor where
  name := q.name
  fields := C.fields.mapIdx fun f t =>
    ⟨tm r.params t, lv r.params ((((F.levels[p]?).bind (·[c]?)).bind (·[f]?)).getD .zero),
      (((formsAt F.forms p c).getD ([]))[f]?).bind (formOf r.params F.own.length f)⟩
  indices := C.targets.map fun t => lower F.own.length C.fields.length (tm r.params t)

def famOf (outer : Option (List Level × List Term)) (proj eta : Bool) (p : Nat) (k : Nat × Nat) : Family where
  name := (S.typeAt Φ r k).name
  indices := (F.indices.getD p ([])).map fun x => tm r.params x.1
  ctors := (S.ctorsAt Φ r k).mapIdx fun c q => ctorOf r F p c q ((DGroup.ctor ⟨F.own, F.ctors⟩ p c).getD ⟨[], []⟩)
  outer := outer
  hasProj := proj
  hasEta := eta

/-- The declared types at the block's levels and parameters. -/
def selves : List Term :=
  r.types.map fun t => apps (.const t.name (Level.params r.params.length)) (vars S.params.length 0)

def nestedFams : List Family := ((S.classes Φ r).zipIdx.drop r.types.length).map fun (k, p) =>
  famOf Φ r S F ((S.insts[k.1 - 1]?).map fun J => (J.levels.map (lv r.params), J.params.map fun t => (tm r.params t).instMany (selves r S))) false false p k

/-- The block without the flags that a file of format 3.1.0 does not state. -/
def plain : Block where
  univs := r.params.length
  params := S.params.map fun x => tm r.params x.1
  level := lv r.params S.level
  own := r.types.mapIdx fun s _ => famOf Φ r S F none false false s (0, s)
  nested := nestedFams Φ r S F
  largeElim := false

open Classical in
/-- Whether the `s`-th type has projections. Format 3.1.0 does not state it: then it has those that the rules allow. -/
noncomputable def projOf (s : Nat) (t : IndType) : Bool := match t.flags with
  | .v320 _ _ p _ _ => p
  | .v310 _ => decide ((plain Φ r S F).CanProj (famOf Φ r S F none false false s (0, s)))

noncomputable def etaOf (s : Nat) (t : IndType) : Bool := match t.flags with
  | .v320 _ _ _ e _ => e
  | .v310 _ => projOf Φ r S F s t && !t.isRec

/-- Whether the recursors go into every sort: they have one more level parameter. -/
def largeOf : Bool := r.recs.any fun R => R.params.length == r.params.length + 1

noncomputable def ownFams : List Family := r.types.mapIdx fun s t => famOf Φ r S F none (projOf Φ r S F s t) (etaOf Φ r S F s t) s (0, s)

/-- **The block that the second block of the program spells.** Its containers' names, levels and arguments come from the first. -/
noncomputable def blockOf : Block where
  univs := r.params.length
  params := S.params.map fun x => tm r.params x.1
  level := lv r.params S.level
  own := ownFams Φ r S F
  nested := nestedFams Φ r S F
  largeElim := largeOf r

end

/-- The judgements of the rules in `E`. -/
def rules (Φ : Table) (E : LeanRules.Env) : Judgements Φ where
  sort ps _ Γ t l := HasType E ps.length (Γ.map (tm ps)).reverse (tm ps t) (.sort (lv ps l))
  eq ps _ Γ t u := DefEq E ps.length (Γ.map (tm ps)).reverse (tm ps t) (tm ps u)
  typed ps _ Γ t := ∃ T, HasType E ps.length (Γ.map (tm ps)).reverse (tm ps t) T

end Soulgem.Conn
