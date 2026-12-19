module

public import LeanExport.Parse
public import Policy.ReplayVendored
public import Policy.Pin436
public import Std.Data.HashSet.Lemmas
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Modify
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.System.IOError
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
import all Std.Data.DHashMap.RawDef

@[expose] public section

/-! # The input policy P at v4.36.0 (C6) -/

namespace Soulgem.Policy

open Lean

/-! ## The keyed names and the roots of `B_K` -/

def keyedNames : List Name :=
  [`Bool.true, `Bool.false, `eagerReduce,
   `Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd, `Nat.mod, `Nat.div, `Nat.beq,
   `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight,
   `String.ofList, `Char, `Char.ofNat, `List.cons, `List.nil,
   `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Eq, `Nat, `String]

def coreNames : List Name :=
  [`Eq, `Eq.refl, `Eq.rec, `Iff, `Iff.intro, `Iff.rec, `Nonempty, `Nonempty.intro, `Nonempty.rec, `propext,
   `Classical.choice, `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Quot.sound]

def roots : List Name := keyedNames ++ coreNames ++ [`Nat, `Decidable, `False]

/-! ## `B_K`: the dependency closure in `B` -/

def exprConsts : Expr → Array Name → Array Name
  | .const n _, acc => acc.push n
  | .app f a, acc => exprConsts a (exprConsts f acc)
  | .lam _ t b _, acc => exprConsts b (exprConsts t acc)
  | .forallE _ t b _, acc => exprConsts b (exprConsts t acc)
  | .letE _ t v b _, acc => exprConsts b (exprConsts v (exprConsts t acc))
  | .mdata _ e, acc => exprConsts e acc
  | .proj s _ e, acc => exprConsts e (acc.push s)
  | _, acc => acc

def refs : ConstantInfo → Array Name
  | .axiomInfo a => exprConsts a.type #[]
  | .defnInfo a => exprConsts a.value (exprConsts a.type a.all.toArray)
  | .thmInfo a => exprConsts a.value (exprConsts a.type a.all.toArray)
  | .opaqueInfo a => exprConsts a.value (exprConsts a.type a.all.toArray)
  | .quotInfo a => exprConsts a.type #[]
  | .inductInfo a => exprConsts a.type (a.all.toArray ++ a.ctors.toArray)
  | .ctorInfo a => exprConsts a.type #[a.induct]
  | .recInfo a =>
      a.rules.foldl (fun acc r => exprConsts r.rhs (acc.push r.ctor)) (exprConsts a.type a.all.toArray)

abbrev Env := Std.HashMap Name ConstantInfo

def closeStep (B : Env) (seen : Std.HashSet Name) (frontier : Array Name) : Std.HashSet Name × Array Name :=
  frontier.foldl (init := (seen, #[])) fun (seen, next) n =>
    match B[n]? with
    | none => (seen, next)
    | some c => (refs c).foldl (init := (seen, next)) fun (seen, next) m =>
        if seen.contains m then (seen, next) else (seen.insert m, next.push m)

def closureFuel (B : Env) : Nat → Std.HashSet Name → Array Name → Option (Std.HashSet Name)
  | 0, _, _ => none
  | fuel + 1, seen, frontier =>
      if frontier.isEmpty then some seen
      else
        let (seen', next) := closeStep B seen frontier
        closureFuel B fuel seen' next

def bk (B : Env) : Option (Std.HashSet Name) :=
  let seen := roots.foldl (fun s n => s.insert n) ({} : Std.HashSet Name)
  closureFuel B (B.size + roots.length + 1) seen roots.toArray

def missingInB (B : Env) (k : Std.HashSet Name) : Array Name :=
  k.fold (init := #[]) fun acc n => if B.contains n then acc else acc.push n

/-! ## The clauses (each returns its violations; P holds when all are empty) -/

def clause1 (B E : Env) (k : Std.HashSet Name) : Array Name :=
  k.fold (init := #[]) fun acc n =>
    match B[n]?, E[n]? with
    | some b, some e => if ciEq b e then acc else acc.push n
    | _, _ => acc.push n

def clause2 (k : Std.HashSet Name) : Array Name :=
  keyedNames.foldl (init := #[]) fun acc n => if k.contains n then acc else acc.push n

/-! ### The replay trace -/

def quotTargets : List Name := [`Quot.mk, `Quot.lift, `Quot.ind]

def quotPostChecked : List Name := `Quot :: quotTargets

def replayTraceCached (E : Env) (used : Std.HashMap Name NameSet) (dirty : Std.HashSet Name) :
    Except String ModelEnv :=
  match Vendored.replay (quotTargets.foldl (init := E) (·.erase ·)) { eMap := E, hMap := E, used, dirty } with
  | .ok T => .ok T
  | .error e => .error (toString e)

def replayTrace (E : Env) : Except String ModelEnv := replayTraceCached E {} {}

def comparedRec? (E : Env) (T : ModelEnv) (x : Name) : Option RecursorVal :=
  if T.comparedRecs.contains x then
    match E[x]? with
    | some (.recInfo R) => some R
    | _ => none
  else none

def sentBlocks (T : ModelEnv) : Std.HashMap Name DeclKey :=
  T.sent.foldl (init := {}) fun m (key, _) => key.types.foldl (init := m) fun m (t, _, _) => m.insert t key

/-! ### The computed-field bullet -/

def namesMember (all : List Name) : Expr → Bool
  | .const c _ => all.contains c
  | .app f a => namesMember all f || namesMember all a
  | .lam _ t b _ | .forallE _ t b _ => namesMember all t || namesMember all b
  | .letE _ t v b _ => namesMember all t || namesMember all v || namesMember all b
  | .mdata _ e | .proj _ _ e => namesMember all e
  | _ => false

def domains : Expr → Option Nat → List Expr
  | .forallE _ d b _, none => d :: domains b none
  | .forallE _ d b _, some (k + 1) => d :: domains b (some k)
  | _, _ => []

def minors (R : RecursorVal) : List Expr :=
  ((domains R.type none).drop (R.numParams + R.numMotives)).take R.numMinors

def blockDomains (E : Env) (T : ModelEnv) (key : DeclKey) (numNested : Nat) (R : RecursorVal) :
    Option (List Expr) := do
  let (main, _, _) ← key.types.head?
  let orig := key.types.map fun (_, _, cs) => cs.map fun (_, ty) => domains ty none
  let origCount := orig.foldl (fun s cs => s + cs.length) 0
  let auxNf ← (List.range numNested).mapM fun i => do
    let A ← comparedRec? E T (Name.str main s!"rec_{i + 1}")
    pure (A.rules.map (·.nfields))
  let auxNf := auxNf.flatten
  let ms := minors R
  if ms.length != R.numMinors || ms.length != origCount + auxNf.length then none
  let aux := (ms.drop origCount).zip auxNf |>.map fun (m, k) => domains m (some k)
  pure ((orig.flatten ++ aux).flatten)

def computedOk (E : Env) (T : ModelEnv) (sent : Std.HashMap Name DeclKey) (n : Name) (I : InductiveVal) : Bool :=
  match sent[n]?, comparedRec? E T (Name.str n "rec") with
  | some key, some R =>
    let names := key.types.map (·.1)
    R.numIndices == I.numIndices && R.numMotives == names.length + I.numNested &&
      match blockDomains E T key I.numNested R with
      | some ds =>
        I.isRec == ds.any (namesMember names) &&
          I.isReflexive == ds.any (fun d => d.isForall && namesMember names d)
      | none => false
  | _, _ => false

def clause3 (E : Env) (T : ModelEnv) : Array Name :=
  let sent := sentBlocks T
  E.fold (init := #[]) fun acc n c =>
    match c with
    | .inductInfo I => if c.isUnsafe || c.isPartial || computedOk E T sent n I then acc else acc.push n
    | _ => acc

def clause4 (_E : Env) : Array Name := #[]

def quotNames : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

def clause5 (E : Env) : Array Name :=
  E.fold (init := #[]) fun acc n c =>
    match c with
    | .quotInfo _ => if quotNames.contains n then acc else acc.push n
    | _ => acc

def accounted (T : ModelEnv) (n : Name) (c : ConstantInfo) : Bool :=
  quotPostChecked.contains n ||
    (match T.find? n with | some c' => ciEq c' c | none => false) &&
      match c with
      | .ctorInfo _ => T.comparedCtors.contains n
      | .recInfo _ => T.comparedRecs.contains n
      | .inductInfo _ => T.built.contains n
      | .quotInfo _ => false
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ => T.given.contains n

def clause6 (E : Env) (T : ModelEnv) : Array Name :=
  E.fold (init := #[]) fun acc n c => if c.isUnsafe || c.isPartial || accounted T n c then acc else acc.push n

/-! ### Clause 0: the pinned baseline -/

def pinOf (n : Name) : Option ConstantInfo := Pin.pinned.find? (·.name == n)

def pinNames : Std.HashSet Name := Pin.pinned.foldl (fun s c => s.insert c.name) {}

theorem foldl_insert_name_contains (l : List ConstantInfo) (s : Std.HashSet Name) (m : Name) :
    (l.foldl (fun s c => s.insert c.name) s).contains m = (s.contains m || l.any (·.name == m)) := by
  induction l generalizing s with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, List.any_cons]
    cases c.name == m <;> cases s.contains m <;> simp

theorem pinNames_contains (m : Name) : pinNames.contains m = (pinOf m).isSome := by
  rw [pinNames, foldl_insert_name_contains, Std.HashSet.contains_empty, Bool.false_or, pinOf]
  apply Bool.eq_iff_iff.2
  rw [List.any_eq_true, List.find?_isSome]

theorem refsPinned_eq (c : ConstantInfo) :
    (refs c).all (fun m => pinNames.contains m) = (refs c).all (fun m => (pinOf m).isSome) := by
  rw [show (fun m => pinNames.contains m) = (fun m => (pinOf m).isSome) from funext pinNames_contains]

def pinOk (B : Env) (k : Std.HashSet Name) (c : ConstantInfo) : Bool :=
  k.contains c.name && (refs c).all (fun m => pinNames.contains m) && match B[c.name]? with
    | some b => ciEq c b
    | none => false

def clause0 (B : Env) (k : Std.HashSet Name) : Array Name :=
  Pin.pinned.foldl (init := #[]) fun acc c => if pinOk B k c then acc else acc.push c.name

def policyOnTrace (B E : Env) (k : Std.HashSet Name) (T : ModelEnv) : Bool :=
  (clause0 B k).isEmpty && (missingInB B k).isEmpty && (clause1 B E k).isEmpty && (clause2 k).isEmpty &&
    (clause3 E T).isEmpty && (clause4 E).isEmpty && (clause5 E).isEmpty && (clause6 E T).isEmpty

def policyWith (B E : Env) (k : Std.HashSet Name) : Bool :=
  match replayTrace E with
  | .ok T => policyOnTrace B E k T
  | .error _ => false

def policyB (B E : LeanExport.ExportedEnv) : Bool :=
  match bk B.constMap with
  | some k => policyWith B.constMap E.constMap k
  | none => false

def InPolicyB (B E : LeanExport.ExportedEnv) : Prop := policyB B E = true

/-! ### The claim's P over the pinned literal -/

def litClosed : Bool := Pin.pinned.all fun c => (refs c).all fun m => pinNames.contains m

def clauseLit (E : Env) : Array Name :=
  Pin.pinned.foldl (init := #[]) fun acc c => match E[c.name]? with
    | some e => if ciEq c e then acc else acc.push c.name
    | none => acc.push c.name

def policyLOnTrace (E : Env) (T : ModelEnv) : Bool :=
  litClosed && (clauseLit E).isEmpty && (clause3 E T).isEmpty && (clause4 E).isEmpty && (clause5 E).isEmpty &&
    (clause6 E T).isEmpty

def policyL (E : Env) : Bool :=
  match replayTrace E with
  | .ok T => policyLOnTrace E T
  | .error _ => false

def InPolicy (E : LeanExport.ExportedEnv) : Prop := policyL E.constMap = true

instance (E : LeanExport.ExportedEnv) : Decidable (InPolicy E) :=
  inferInstanceAs (Decidable (policyL E.constMap = true))

end Soulgem.Policy
