module

public import Sgcheck.Search.Base
public import Soulgem.SpecK.Defs
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude
import all Lean.Expr
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index

@[expose] public section

/-! # The search's environment from the decoded log -/

namespace Sgcheck.Search
open Lean Soulgem.SpecK

def arity : Expr → Nat
  | .forallE _ _ b _ => arity b + 1
  | _ => 0

def kLike (nps : Nat) (t : InductiveType) : Bool :=
  t.type.getForallBody.isProp && match t.ctors with
    | [c] => arity c.type == nps
    | _ => false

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
        ctors := t.ctors.map (·.name), numNested := 0, isRec := false, isUnsafe := uns,
        isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := false }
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

def recShapes (e : KDecl) : List (Name × RecShape) :=
  match e.decl with
  | .inductDecl _ nps tys _ =>
    let nPre := nps + e.recs.length + (e.recs.map (·.rules.length)).sum
    let k := match tys with | [t] => kLike nps t | _ => false
    e.recs.map fun r => (r.name,
      { nPre, ni := arity r.type - nPre - 1, rules := r.rules.map fun (c, nf, _) => (c, nps, nf), k })
  | _ => []

end Sgcheck.Search
