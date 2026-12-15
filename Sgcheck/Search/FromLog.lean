import Sgcheck.Search.Base
import Soulgem.SpecK.Defs
/-!
# The search's environment from the decoded log

`KEnv` entries and recursor shapes from `KDecl`s, the reads an earlier `Gen/Eqns.lean` made of a Lean
`Environment`. Untrusted, like the search: a wrong count here costs a certificate, which the checker refuses.
The fields the search reads are the ones built with care (`hints`, `induct`, `numParams`, `numIndices`, the types);
the rest are filled from the record or left empty.
-/

namespace Sgcheck.Search
open Lean Soulgem.SpecK

/-- The number of leading `∀` binders. -/
def arity : Expr → Nat
  | .forallE _ _ b _ => arity b + 1
  | _ => 0

/-- The kernel's K-like flag: a `Prop` type with one constructor and no fields. -/
def kLike (nps : Nat) (t : InductiveType) : Bool :=
  t.type.getForallBody.isProp && match t.ctors with
    | [c] => arity c.type == nps
    | _ => false

/-- Add one log entry's constants. -/
def KEnv.addDecl (env : KEnv) (e : KDecl) : KEnv :=
  match e.decl with
  | .defnDecl v => ⟨env.m.insert v.name (.defnInfo v)⟩
  | .thmDecl v => ⟨env.m.insert v.name (.thmInfo v)⟩
  | .opaqueDecl v => ⟨env.m.insert v.name (.opaqueInfo v)⟩
  | .axiomDecl v => ⟨env.m.insert v.name (.axiomInfo v)⟩
  | .inductDecl lps nps tys uns =>
    let all := tys.map (·.name)
    let m := tys.foldl (init := env.m) fun m t =>
      let iv : InductiveVal := {
        name := t.name, levelParams := lps, type := t.type
        numParams := nps, numIndices := arity t.type - nps, all := all
        ctors := t.ctors.map (·.name), numNested := 0, isRec := false, isUnsafe := uns, isReflexive := false }
      let m := m.insert t.name (.inductInfo iv)
      (t.ctors.zipIdx).foldl (init := m) fun m (c, i) =>
        let cv : ConstructorVal := {
          name := c.name, levelParams := lps, type := c.type, induct := t.name, cidx := i
          numParams := nps, numFields := arity c.type - nps, isUnsafe := uns }
        m.insert c.name (.ctorInfo cv)
    ⟨e.recs.foldl (init := m) fun m r =>
      let rv : RecursorVal := {
        name := r.name, levelParams := r.lps, type := r.type, all := all, numParams := nps
        numIndices := 0, numMotives := 0, numMinors := 0, rules := [], k := false, isUnsafe := uns }
      m.insert r.name (.recInfo rv)⟩
  | _ => env

/-- The recursors' shapes of an inductive entry: motives one per recursor of the record, minors one per rule of any
of them, indices what the recursor's type has after those and before the major. -/
def recShapes (e : KDecl) : List (Name × RecShape) :=
  match e.decl with
  | .inductDecl _ nps tys _ =>
    let nPre := nps + e.recs.length + (e.recs.map (·.rules.length)).sum
    let k := match tys with | [t] => kLike nps t | _ => false
    e.recs.map fun r => (r.name,
      { nPre, ni := arity r.type - nPre - 1, rules := r.rules.map fun (c, nf, _) => (c, nps, nf), k })
  | _ => []

end Sgcheck.Search
