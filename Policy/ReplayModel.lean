module

public import Lean.Util.FoldConsts
public import Policy.Lean436
public import Policy.Struct
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Lean.Data.NameMap.Basic
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # A model kernel for R's replay -/

namespace Soulgem.Policy

open Lean

/-- An inductive declaration as Replay sends it (Replay.lean:117-121), compared by `Expr`'s `==` (`eqv`). -/
structure DeclKey where
  lps : List Name
  nps : Nat
  types : List (Name × Expr × List (Name × Expr))
  deriving BEq

/-- v4.36.0's derived `Hashable` body. -/
def instHashableDeclKey.hash : DeclKey → UInt64
  | { lps := a, nps := a_1, types := a_2 } => mixHash (mixHash (mixHash 0 (Hashable.hash a)) (Hashable.hash a_1)) (Hashable.hash a_2)

instance instHashableDeclKey : Hashable DeclKey := ⟨instHashableDeclKey.hash⟩

def DeclKey.ofTypes (lps : List Name) (nps : Nat) (types : List InductiveType) : DeclKey :=
  { lps, nps, types := types.map fun t => (t.name, t.type, t.ctors.map fun c => (c.name, c.type)) }

structure ModelEnv where
  map : Std.HashMap Name ConstantInfo := {}
  eMap : Std.HashMap Name ConstantInfo := {}
  hMap : Std.HashMap Name ConstantInfo := {}
  table : Std.HashMap DeclKey (Array ConstantInfo) := {}
  taint : Std.HashSet Name := {}
  unknown : Std.HashSet Name := {}
  sent : Array (DeclKey × Array Name) := #[]
  used : Std.HashMap Name NameSet := {}
  dirty : Std.HashSet Name := {}
  given : Std.HashSet Name := {}
  built : Std.HashSet Name := {}
  comparedCtors : NameSet := {}
  comparedRecs : NameSet := {}
  deriving Inhabited

def ModelEnv.find? (e : ModelEnv) (n : Name) : Option ConstantInfo := e.map[n]?

def ModelEnv.usedOf (e : ModelEnv) (ci : ConstantInfo) : NameSet :=
  if e.dirty.contains ci.name then usedConsts ci
  else match e.used[ci.name]? with
    | some s => s
    | none => usedConsts ci

/-- The kernel's `check_name`: a name is declared once. -/
def ModelEnv.fresh (e : ModelEnv) (ns : List Name) : Except String Unit :=
  match ns.find? e.map.contains with
  | some n => .error s!"model: already declared '{n}'"
  | none => .ok ()

def ModelEnv.tainted (e : ModelEnv) (own : List Name) (src : List ConstantInfo) : Bool :=
  src.any fun ci => (e.usedOf ci).toList.any fun c => !own.contains c && (e.taint.contains c || !e.map.contains c)

def ModelEnv.addAsGiven (e : ModelEnv) (c : ConstantInfo) : Except String ModelEnv := do
  e.fresh [c.name]
  let same := !e.dirty.contains c.name && e.hMap.contains c.name
  let e := { e with map := e.map.insert c.name c, given := e.given.insert c.name }
  pure (if same && !e.tainted [] [c] then e else { e with taint := e.taint.insert c.name })

def quotNamesAll : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

def addedNames (eMap : Std.HashMap Name ConstantInfo) (types : List InductiveType) : List Name :=
  let base := types.flatMap fun t => t.name :: Name.str t.name "rec" :: t.ctors.map (·.name)
  match types.head? with
  | none => base
  | some m =>
    let rec aux (i fuel : Nat) : List Name :=
      match fuel with
      | 0 => []
      | fuel + 1 =>
        let n := Name.str m.name s!"rec_{i}"
        if eMap.contains n then n :: aux (i + 1) fuel else []
    base ++ aux 1 eMap.size

def modelAddDecl (e : ModelEnv) (d : Declaration) : Except String ModelEnv := do
  match d with
  | .defnDecl v => e.addAsGiven (.defnInfo v)
  | .thmDecl v => e.addAsGiven (.thmInfo v)
  | .opaqueDecl v => e.addAsGiven (.opaqueInfo v)
  | .axiomDecl v => e.addAsGiven (.axiomInfo v)
  | .quotDecl =>
    e.fresh quotNamesAll
    let mut e := e
    for n in quotNamesAll do
      let some c := e.hMap[n]? | throw s!"model: the honest run holds no '{n}'"
      e := { e with map := e.map.insert n c }
    pure e
  | .inductDecl lps nps types isUnsafe =>
    let key := DeclKey.ofTypes lps nps types
    let names := addedNames e.eMap types
    e.fresh names
    let src := (types.flatMap fun t => t.name :: t.ctors.map (·.name)).filterMap (e.eMap[·]?)
    let e := { e with sent := e.sent.push (key, names.toArray),
                      built := types.foldl (fun (s : Std.HashSet Name) (t : InductiveType) => s.insert t.name) e.built }
    match e.table[key]?, e.tainted names src with
    | some recs, false =>
      pure { e with map := recs.foldl (fun m c => m.insert c.name c) e.map }
    | _, _ =>
      let all := types.map (·.name)
      let mut e := e
      for t in types do
        let built : InductiveVal :=
          { name := t.name, levelParams := lps, type := t.type, numParams := nps, numIndices := 0, all,
            ctors := t.ctors.map (·.name), numNested := 0, isRec := false, isUnsafe, isReflexive := false }
        let v := match e.eMap[t.name]? with
          | some (.inductInfo J) =>
            { built with numIndices := J.numIndices, numNested := J.numNested, isRec := J.isRec,
                         isReflexive := J.isReflexive }
          | _ => built
        e := { e with map := e.map.insert t.name (.inductInfo v), unknown := e.unknown.insert t.name,
                      taint := e.taint.insert t.name }
      for n in names do
        if !e.map.contains n then
          let c := match e.eMap[n]? with
            | some c@(.ctorInfo _) | some c@(.recInfo _) => c
            | _ => .axiomInfo { name := n, levelParams := lps, type := .sort .zero, isUnsafe }
          e := { e with map := e.map.insert n c, unknown := e.unknown.insert n, taint := e.taint.insert n }
      pure e
  | _ => throw "model: Replay sends no other declaration kind"

end Soulgem.Policy
