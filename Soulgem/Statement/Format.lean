module

public import Soulgem.Statement.Term
public import Soulgem.Statement.Json
public import Std.Data.HashMap

/-! The Lean export format, versions 3.1.0 and 3.2.0: format_ndjson.md of github.com/leanprover/lean4export.
Binder names, `binderInfo`, `nondep` and `mdata` are read and dropped. -/

@[expose] public section

namespace Soulgem

structure Const where
  name : Name
  params : List Name
  type : Tree

inductive Hints
  | opaque
  | abbrev
  | regular (height : Nat)

inductive Safety
  | «unsafe»
  | safe
  | «partial»

inductive QuotKind
  | type
  | ctor
  | lift
  | ind

inductive Flags
  | v310 (isReflexive : Bool)
  | v320 (isImpredicative isK hasProjections hasEta hasLargeElim : Bool)

structure IndType extends Const where
  nparams : Nat
  nindices : Nat
  all : List Name
  ctors : List Name
  nnested : Nat
  isRec : Bool
  isUnsafe : Bool
  flags : Flags

structure Ctor extends Const where
  induct : Name
  cidx : Nat
  nparams : Nat
  nfields : Nat
  isUnsafe : Bool

structure Rule where
  ctor : Name
  nfields : Nat
  rhs : Tree

structure Recursor extends Const where
  all : List Name
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  rules : List Rule
  k : Bool
  isUnsafe : Bool

inductive Decl
  | axiom (c : Const) (isUnsafe : Bool)
  | def (c : Const) (value : Tree) (hints : Hints) (safety : Safety) (all : List Name)
  | opaque (c : Const) (value : Tree) (isUnsafe : Bool) (all : List Name)
  | thm (c : Const) (value : Tree) (all : List Name)
  | quot (c : Const) (kind : QuotKind)
  | inductive (types : List IndType) (ctors : List Ctor) (recs : List Recursor)

structure File where
  header : List (String × Json)
  decls : List Decl

structure State where
  names : Std.HashMap Nat Name := {(0, .anonymous)}
  levels : Std.HashMap Nat RawLevel := {(0, .zero)}
  terms : Std.HashMap Nat Tree := {}
  decls : Array Decl := #[]

namespace State

variable (σ : State)

def name (j : Json) : Option Name := j.nat?.bind (σ.names[·]?)

def level (j : Json) : Option RawLevel := j.nat?.bind (σ.levels[·]?)

def term (j : Json) : Option Tree := j.nat?.bind (σ.terms[·]?)

def readLevel : String → Json → Option RawLevel
  | "succ", a => return .succ (← σ.level a)
  | "max", .arr [a, b] => return .max (← σ.level a) (← σ.level b)
  | "imax", .arr [a, b] => return .imax (← σ.level a) (← σ.level b)
  | "param", n => return .param (← σ.name n)
  | _, _ => none

def readHex : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: s => return .ofNat (16 * (← Json.hexDigit a) + (← Json.hexDigit b)) :: (← readHex s)
  | _ => none

def readHints : Json → Option Hints
  | .str "opaque" => some .opaque
  | .str "abbrev" => some .abbrev
  | .obj [("regular", n)] => return .regular (← n.nat?)
  | _ => none

def readSafety : Json → Option Safety
  | .str "unsafe" => some .unsafe
  | .str "safe" => some .safe
  | .str "partial" => some .partial
  | _ => none

def readKind : Json → Option QuotKind
  | .str "type" => some .type
  | .str "ctor" => some .ctor
  | .str "lift" => some .lift
  | .str "ind" => some .ind
  | _ => none

end State

def lines : List Char → List (List Char)
  | [] => []
  | c :: s => if c = '\n' then [] :: lines s else
    match lines s with
    | [] => [[c]]
    | l :: ls => (c :: l) :: ls

end Soulgem
