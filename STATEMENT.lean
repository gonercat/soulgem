/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* batteries, Batteries/Data/List/Basic.lean
  Copyright (c) 2016 Microsoft Corporation. Authors: Leonardo de Moura. Apache 2.0.
* mathlib, Mathlib/Data/Fin/Tuple/Basic.lean
  Copyright (c) 2019 Floris van Doorn. Authors: Floris van Doorn, Yury Kudryashov, Sébastien Gouëzel, Chris Hughes, Antoine Chambert-Loir. Apache 2.0.
* mathlib, Mathlib/Order/Hom/Basic.lean
  Copyright (c) 2020 Johan Commelin. Authors: Johan Commelin. Apache 2.0.
* mathlib, Mathlib/SetTheory/ZFC/PSet.lean
  Copyright (c) 2018 Mario Carneiro. Authors: Mario Carneiro. Apache 2.0.
* metalean, Metalean/Builtin/Env.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Checker/Frontend/Intrinsic/Translate.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Data/Tele.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Injectivity/Erased.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Injectivity/Structure.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Level/Inst.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Level/Quot/Basic.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Level/Quot/Nat.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Level/Quot/Order.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Level/Raw/Basic.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Level/Raw/Equiv.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Level/Raw/Order.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Meta/Judgement.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/NormalForm/Evaluation.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/NormalForm/Normal.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/NormalForm/Syntax.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/SetSemantics/Denotation.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/SetTheory/ZFC/Coding.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Ctx.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Env.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Eq.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Expr.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Expr/Application.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Inductive/Basic.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Inductive/Iota.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Inductive/RecField.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Inductive/Recursor.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Lookup.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Quot.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Reduction.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Ren.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Sig.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Structure.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Typing/Defs.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Typing/Env/Defs.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Typing/Inversion.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
The theorems about the program `bin/soulgem`, without proofs, and every definition that their meaning depends on.

The names in a theorem of a file mean what the file declares. Of a run that does not end with 0, only the complete lines `TRUE` and
`ACCEPT` are known to hold. It is not stated that a run ends or that a correct file is accepted. `Performs` describes the processor
and Linux, and no theorem compares it with a machine.

`Upto n` is assumed for every `n`. It says that a sentence is true if its proof needs at most `n` universes of sets; `n` also bounds how
deep definitions use each other. Lean proves it for each `n` from a chain of `n + 1` universes (`Upto.of_chain`).

The type theory is a little wider than Lean 4.38. For example, it has `D : Prop | mk : True ∧ D → Nat → D`, and it reads format 3.1.0 by
the rules of the versions that write it, up to 4.37.

theorem image_sound (universes : ∀ n, Upto n) : Claim (Cpu.Performs image) fun _ => True := proof_omitted
theorem image_claim (universes : ∀ n, Upto n) : Claim (Cpu.Performs image) Short.Typed := proof_omitted
theorem Upto.of_chain {n : Nat} (h : UniverseChain.{u} n) : Upto n := proof_omitted
theorem File.Sound.no_false (h : f.Sound) {d : Decl} (hd : d ∈ f.decls) {t : Name}
    (hp : d.Proves t absurdTree) : f.Unproved t := proof_omitted

notations that the text defines: [Metalean.InstLevel.«term__{_}», Metalean.Meta.boundedCopy, Metalean.Meta.copyPremises, Metalean.Meta.judgement, Metalean.Meta.judgementBar, Metalean.Meta.judgementRule, Metalean.ZFSet.«term⋃₀_», Metalean.vecNotation, Metalean.«term_[_]⊢_:_», Metalean.«term_[_]⊢_Typ», Metalean.«term_[_]⊢_≡_:_», Metalean.«term_→o_», Metalean.«term_⊢_⤳_», «term#t[_]»]
notations of Lean itself to which the text gives another meaning: []
characters beyond ASCII: « (ab) » (bb) × (d7) · (b7) → (2192) α (3b1) σ (3c3) ← (2190) ∀ (2200) ∈ (2208) ≤ (2264) ∉ (2209) ≠ (2260) ∧ (2227) ⟨ (27e8) ⟩ (27e9) ∃ (2203) ∨ (2228) Γ (393) ρ (3c1) ¬ (ac) ∣ (2223) φ (3c6) ↔ (2194) ⊕ (2295) ⊆ (2286) ─ (2500) ₁ (2081) ℓ (2113) β (3b2) ₂ (2082) ν (3bd) ₃ (2083) ₄ (2084) ≈ (2248) ⦃ (2983) ⦄ (2984) ι (3b9) ζ (3b6) η (3b7) Δ (394) ▸ (25b8) … (2026) Σ (3a3) ₀ (2080) ⊢ (22a2) ≡ (2261) Φ (3a6) ∅ (2205) ∪ (222a) ⤳ (2933) κ (3ba) Θ (398) ⋃ (22c3)

This file compiles with nothing but Lean's own library: `lean STATEMENT.lean`. `show.py` compares it with the proof, definition by
definition. `proof_omitted` stands for a proof; no meaning depends on one.
-/
module

public import Lean
public meta import Lean
public import Std
public meta import Std

@[expose] public section

macro "proof_omitted" : term => `(sorry)

/-! Namespaces that are opened below before their first definition -/

namespace Lean.Elab.Tactic.Typing.Parser end Lean.Elab.Tactic.Typing.Parser
namespace Parser end Parser
namespace Metalean.Meta end Metalean.Meta
namespace Metalean.Fin end Metalean.Fin
namespace Soulgem.C.Fin end Soulgem.C.Fin
namespace Metalean.Relation end Metalean.Relation
namespace Metalean end Metalean
namespace Metalean.ZFSet end Metalean.ZFSet
namespace Metalean.Filter end Metalean.Filter
namespace Soulgem.File end Soulgem.File

/-! ## Soulgem.C.Fin.image_sound: the conclusion, 1326 lines -/

namespace Soulgem

abbrev Bytes := List UInt8

/-- A name is a list of components: `«a.b»` and `a.b` differ. -/
abbrev Name := Lean.Name

inductive Literal
  | nat (n : Nat)
  | str (s : String)
  | bytes (b : List UInt8)

inductive RawLevel
  | zero
  | succ (a : RawLevel)
  | max (a b : RawLevel)
  | imax (a b : RawLevel)
  | param (u : Name)

/-- `atom k A`: the free variable `k` of type `A`. -/
inductive Tree
  | atom (k : Nat) (type : Tree)
  | bvar (i : Nat)
  | sort (l : RawLevel)
  | const (c : Name) (ls : List RawLevel)
  | app (f a : Tree)
  | lam (type body : Tree)
  | pi (type body : Tree)
  | letE (type value body : Tree)
  | proj (S : Name) (i : Nat) (e : Tree)
  | lit (l : Literal)

end Soulgem

/-! JSON (RFC 8259) without fractions and exponents, which the export format does not use. -/

namespace Soulgem

inductive Json
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))

namespace Json

def hexDigit (c : Char) : Option Nat := "0123456789abcdef".toList.idxOf? c

def hex4 (a b c d : Char) : Option Nat :=
  [a, b, c, d].foldlM (fun n x => (hexDigit x.toLower).map (16 * n + ·)) 0

def escape : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some '\x08'
  | 'f' => some '\x0c'
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

def nat? : Json → Option Nat
  | .num (.ofNat n) => some n
  | _ => none

def bool? : Json → Option Bool
  | .bool b => some b
  | _ => none

def str? : Json → Option String
  | .str s => some s
  | _ => none

def list? {α : Type} (item : Json → Option α) : Json → Option (List α)
  | .arr xs => xs.mapM item
  | _ => none

end Soulgem.Json

/-! The Lean export format, versions 3.1.0 and 3.2.0: format_ndjson.md of github.com/leanprover/lean4export.
Binder names, `binderInfo`, `nondep` and `mdata` are read and dropped. -/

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

namespace Soulgem.Short

def Blank (w : List Char) : Prop := ∀ c ∈ w, c ∈ [' ', '\t', '\n', '\r']

/-- The text between the quotes, and its characters. One above U+FFFF may be escaped as a surrogate pair. -/
inductive Chars : List Char → List Char → Prop
  | nil : Chars [] []
  | plain {c s cs} : 0x20 ≤ c.toNat → c ∉ ['"', '\\'] → Chars s cs → Chars (c :: s) (c :: cs)
  | short {e c s cs} : Json.escape e = some c → Chars s cs → Chars ('\\' :: e :: s) (c :: cs)
  | hex {a b c d n s cs} : Json.hex4 a b c d = some n → n.IsValidChar → Chars s cs →
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: s) (Char.ofNat n :: cs)
  | pair {a b c d a' b' c' d' h l s cs} : Json.hex4 a b c d = some (0xD800 + h) → h < 0x400 →
      Json.hex4 a' b' c' d' = some (0xDC00 + l) → l < 0x400 → Chars s cs →
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: a' :: b' :: c' :: d' :: s)
        (Char.ofNat (0x10000 + h * 0x400 + l) :: cs)

/-- `s` is a text of `j`: RFC 8259, integers only, with white space around any value or key. -/
inductive Spells : Json → List Char → Prop
  | null : Spells .null "null".toList
  | true : Spells (.bool true) "true".toList
  | false : Spells (.bool false) "false".toList
  | num (n : Int) : Spells (.num n) n.repr.toList
  | negZero : Spells (.num 0) "-0".toList
  | str {cs s} : Chars s cs → Spells (.str (.ofList cs)) ('"' :: s ++ ['"'])
  | arr {xs : List (Json × List Char)} {w} : (∀ x ∈ xs, Spells x.1 x.2) → Blank w →
      Spells (.arr (xs.map (·.1))) ('[' :: w ++ [','].intercalate (xs.map (·.2)) ++ [']'])
  | obj {xs : List ((String × List Char) × (Json × List Char))} {w} :
      (∀ x ∈ xs, Spells (.str x.1.1) x.1.2) → (∀ x ∈ xs, Spells x.2.1 x.2.2) → Blank w →
      Spells (.obj (xs.map fun x => (x.1.1, x.2.1)))
        ('{' :: w ++ [','].intercalate (xs.map fun x => x.1.2 ++ ':' :: x.2.2) ++ ['}'])
  | pad {j s w w'} : Blank w → Spells j s → Blank w' → Spells j (w ++ s ++ w')

/-- `read`, if the object has `n` members. A reader that finds `n` different keys has read them all. -/
def record {α : Type} (n : Nat) (read : Option α) : Json → Option α
  | .obj kvs => if kvs.length = n then read else none
  | _ => none

def get {α : Type} (v : Json) (key : String) (item : Json → Option α) : Option α :=
  match v with
  | .obj kvs => (kvs.lookup key).bind item
  | _ => none

variable (σ : State)

def names (j : Json) : Option (List Name) := j.list? σ.name

def readName (kind : String) (v : Json) : Option Name :=
  match kind with
  | "str" => record 2 (do return .str (← get v "pre" σ.name) (← get v "str" Json.str?)) v
  | "num" => record 2 (do return .num (← get v "pre" σ.name) (← get v "i" Json.nat?)) v
  | _ => none

def readBinder (v : Json) : Option (Tree × Tree) := record 4 (do
    let _ ← get v "name" σ.name
    let info ← get v "binderInfo" Json.str?
    guard (info ∈ ["default", "implicit", "strictImplicit", "instImplicit"])
    return (← get v "type" σ.term, ← get v "body" σ.term)) v

def readTerm (kind : String) (v : Json) : Option Tree :=
  match kind with
  | "bvar" => return .bvar (← v.nat?)
  | "sort" => return .sort (← σ.level v)
  | "const" => record 2 (do
      return .const (← get v "name" σ.name) (← get v "us" (·.list? σ.level))) v
  | "app" => record 2 (do return .app (← get v "fn" σ.term) (← get v "arg" σ.term)) v
  | "lam" => (readBinder σ v).map fun (type, body) => .lam type body
  | "forallE" => (readBinder σ v).map fun (type, body) => .pi type body
  | "letE" => record 5 (do
      let _ ← get v "name" σ.name
      let _ ← get v "nondep" Json.bool?
      return .letE (← get v "type" σ.term) (← get v "value" σ.term) (← get v "body" σ.term)) v
  | "proj" => record 3 (do
      return .proj (← get v "typeName" σ.name) (← get v "idx" Json.nat?) (← get v "struct" σ.term)) v
  | "natVal" => do
      let s := (← v.str?).toList
      guard (s ≠ [] ∧ s.all Char.isDigit)
      return .lit (.nat (Nat.ofDigitChars 10 s 0))
  | "strVal" => return .lit (.str (← v.str?))
  | "byteArrayVal" => return .lit (.bytes (← State.readHex (← v.str?).toList))
  | "mdata" => record 2 (do
      let .obj _ ← get v "data" some | none
      get v "expr" σ.term) v
  | _ => none

def readConst (v : Json) : Option Const :=
  return ⟨← get v "name" σ.name, ← get v "levelParams" (names σ), ← get v "type" σ.term⟩

def readFlags (v : Json) : Option Flags :=
  let flag key := get v key Json.bool?
  record 11 (do return .v310 (← flag "isReflexive")) v <|>
  record 15 (do
    return .v320 (← flag "isImpredicative") (← flag "isK") (← flag "hasProjections")
      (← flag "hasEta") (← flag "hasLargeElim")) v

def readIndType (v : Json) : Option IndType :=
  return { toConst := ← readConst σ v, nparams := ← get v "numParams" Json.nat?,
           nindices := ← get v "numIndices" Json.nat?, all := ← get v "all" (names σ),
           ctors := ← get v "ctors" (names σ), nnested := ← get v "numNested" Json.nat?,
           isRec := ← get v "isRec" Json.bool?, isUnsafe := ← get v "isUnsafe" Json.bool?,
           flags := ← readFlags v }

def readCtor (v : Json) : Option Ctor := record 8 (do
  return { toConst := ← readConst σ v, induct := ← get v "induct" σ.name, cidx := ← get v "cidx" Json.nat?,
           nparams := ← get v "numParams" Json.nat?, nfields := ← get v "numFields" Json.nat?,
           isUnsafe := ← get v "isUnsafe" Json.bool? }) v

def readRule (v : Json) : Option Rule := record 3 (do
  return ⟨← get v "ctor" σ.name, ← get v "nfields" Json.nat?, ← get v "rhs" σ.term⟩) v

def readRecursor (v : Json) : Option Recursor := record 11 (do
  return { toConst := ← readConst σ v, all := ← get v "all" (names σ),
           nparams := ← get v "numParams" Json.nat?, nindices := ← get v "numIndices" Json.nat?,
           nmotives := ← get v "numMotives" Json.nat?, nminors := ← get v "numMinors" Json.nat?,
           rules := ← get v "rules" (·.list? (readRule σ)), k := ← get v "k" Json.bool?,
           isUnsafe := ← get v "isUnsafe" Json.bool? }) v

def readDecl (kind : String) (v : Json) : Option Decl :=
  let const := readConst σ v
  let value := get v "value" σ.term
  let isUnsafe := get v "isUnsafe" Json.bool?
  let all := get v "all" (names σ)
  match kind with
  | "axiom" => record 4 (do return .axiom (← const) (← isUnsafe)) v
  | "def" => record 7 (do
      return .def (← const) (← value) (← get v "hints" State.readHints)
        (← get v "safety" State.readSafety) (← all)) v
  | "opaque" => record 6 (do return .opaque (← const) (← value) (← isUnsafe) (← all)) v
  | "thm" => record 5 (do return .thm (← const) (← value) (← all)) v
  | "quot" => record 4 (do return .quot (← const) (← get v "kind" State.readKind)) v
  | "inductive" => record 3 (do
      return .inductive (← get v "types" (·.list? (readIndType σ)))
        (← get v "ctors" (·.list? (readCtor σ))) (← get v "recs" (·.list? (readRecursor σ)))) v
  | _ => none

def define {α : Type} (table : Std.HashMap Nat α) (i : Nat) (v : Option α) : Option (Std.HashMap Nat α) :=
  if i ∈ table then none else v.map (table.insert i)

def readLine : Json → Option State
  | .obj [(kind, v)] => return { σ with decls := σ.decls.push (← readDecl σ kind v) }
  | .obj [a, b] => do
    let ((table, i), (kind, v)) := if a.1 ∈ ["in", "il", "ie"] then (a, b) else (b, a)
    match table with
    | "in" => return { σ with names := ← define σ.names (← i.nat?) (readName σ kind v) }
    | "il" => return { σ with levels := ← define σ.levels (← i.nat?) (σ.readLevel kind v) }
    | "ie" => return { σ with terms := ← define σ.terms (← i.nat?) (readTerm σ kind v) }
    | _ => none
  | _ => none

def readFile : List Json → Option File
  | .obj [("meta", .obj header)] :: ls => return ⟨header, (← ls.foldlM readLine {}).decls.toList⟩
  | _ => none

/-- The bytes are UTF-8, and each line of them is a text of the JSON value from which `f` is read. -/
def Denotes (b : Bytes) (f : File) : Prop :=
  ∃ (s : String) (ls : List (Json × List Char)), s.toByteArray.data.toList = b ∧
    lines s.toList = ls.map (·.2) ∧ (∀ l ∈ ls, Spells l.1 l.2) ∧ readFile (ls.map (·.1)) = some f

end Soulgem.Short

namespace Soulgem

def Literal.names : Literal → List Name
  | .nat k => number (k ≠ 0)
  | .bytes b => array ++ if b = [] then [] else item (b.any (· ≠ 0))
  | .str s => [`String.ofByteArray, `ByteArray.IsValidUTF8.intro, `Eq.refl, `ByteArray, `Char] ++ array ++
      if s = "" then [] else `Char.ofNat :: item (s.toList.any (·.toNat ≠ 0))
where
  number (positive : Bool) := if positive then [`Nat.zero, `Nat.succ] else [`Nat.zero]
  array := [`ByteArray.mk, `Array.mk, `UInt8, `List.nil]
  item (positive : Bool) := [`List.cons, `UInt8.ofNat] ++ number positive

def Tree.uses : Tree → List Name
  | .atom _ A => A.uses
  | .bvar _ | .sort _ => []
  | .const c _ => [c]
  | .app a b | .lam a b | .pi a b => a.uses ++ b.uses
  | .letE A v b => A.uses ++ v.uses ++ b.uses
  | .proj S _ e => S :: e.uses
  | .lit l => l.names

namespace Decl

def consts : Decl → List Const
  | .axiom c _ | .def c .. | .opaque c .. | .thm c .. | .quot c _ => [c]
  | .inductive ts cs rs => ts.map (·.toConst) ++ cs.map (·.toConst) ++ rs.map (·.toConst)

def names (d : Decl) : List Name := d.consts.map (·.name)

def uses (d : Decl) : List Name :=
  d.consts.flatMap (·.type.uses) ++ match d with
    | .def _ v .. | .opaque _ v .. | .thm _ v _ => v.uses
    | .inductive _ _ rs => rs.flatMap fun r => r.rules.flatMap (·.rhs.uses)
    | _ => []

/-- `d` is a safe theorem, definition or opaque constant `t` of type `A`. -/
def Proves (d : Decl) (t : Name) (A : Tree) : Prop :=
  match d with
  | .thm c .. | .def c _ _ .safe _ | .opaque c _ false _ => c.name = t ∧ c.type = A
  | _ => False

end Decl

namespace File

variable (f : File)

/-- `b` is `a`, or occurs in the declaration of `a`, or in the declaration of such a name, and so on. -/
inductive Needs (a : Name) : Name → Prop
  | self : Needs a a
  | step {b c : Name} {d : Decl} : Needs a b → d ∈ f.decls → b ∈ d.names → c ∈ d.uses → Needs a c

def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

def IsAxiom (a : Name) : Prop := ∃ c u, .axiom c u ∈ f.decls ∧ c.name = a

inductive Stated
  | type (cs : List Const)
  | axiom (c : Const)
  | quot (c : Const)

def stated : Decl → Option Stated
  | .inductive ts cs _ => some (.type (ts.map (·.toConst) ++ cs.map (·.toConst)))
  | .axiom c _ => some (.axiom c)
  | .quot c _ => some (.quot c)
  | _ => none

/-- Declarations of Lean. `v`: the level parameter. `q`: the sort of a quotient, `Sort u` before Lean 4.38. -/
def usual (v : Name) (q : RawLevel) : List Stated :=
  let u : RawLevel := .param v
  let b := Tree.bvar
  let eq (l : RawLevel) (A x y : Tree) : Tree := .app (.app (.app (.const `Eq [l]) A) x) y
  let iff (p r : Tree) : Tree := .app (.app (.const `Iff []) p) r
  let nonempty (A : Tree) : Tree := .app (.const `Nonempty [u]) A
  let quot (A r : Tree) : Tree := .app (.app (.const `Quot [u]) A) r
  let mk (A r x : Tree) : Tree := .app (.app (.app (.const `Quot.mk [u]) A) r) x
  let rel : Tree := .pi (b 0) (.pi (b 1) (.sort .zero))
  [.type [⟨`False, [], .sort .zero⟩],
   .type [⟨`Nat, [], .sort (.succ .zero)⟩, ⟨`Nat.zero, [], .const `Nat []⟩,
    ⟨`Nat.succ, [], .pi (.const `Nat []) (.const `Nat [])⟩],
   .type [⟨`Eq, [v], .pi (.sort u) (.pi (b 0) (.pi (b 1) (.sort .zero)))⟩,
    ⟨`Eq.refl, [v], .pi (.sort u) (.pi (b 0) (eq u (b 1) (b 0) (b 0)))⟩],
   .type [⟨`Iff, [], .pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))⟩,
    ⟨`Iff.intro, [], .pi (.sort .zero) (.pi (.sort .zero)
      (.pi (.pi (b 1) (b 1)) (.pi (.pi (b 1) (b 3)) (iff (b 3) (b 2)))))⟩],
   .type [⟨`Nonempty, [v], .pi (.sort u) (.sort .zero)⟩,
    ⟨`Nonempty.intro, [v], .pi (.sort u) (.pi (b 0) (nonempty (b 1)))⟩],
   .quot ⟨`Quot, [v], .pi (.sort u) (.pi rel (.sort q))⟩,
   .quot ⟨`Quot.mk, [v], .pi (.sort u) (.pi rel (.pi (b 1) (quot (b 2) (b 1))))⟩,
   .axiom ⟨`propext, [], .pi (.sort .zero) (.pi (.sort .zero)
      (.pi (iff (b 1) (b 0)) (eq (.succ .zero) (.sort .zero) (b 2) (b 1))))⟩,
   .axiom ⟨`Classical.choice, [v], .pi (.sort u) (.pi (nonempty (b 0)) (b 1))⟩,
   .axiom ⟨`Quot.sound, [v], .pi (.sort u) (.pi rel (.pi (b 1) (.pi (b 2)
      (.pi (.app (.app (b 2) (b 1)) (b 0))
        (eq q (quot (b 4) (b 3)) (mk (b 4) (b 3) (b 2)) (mk (b 4) (b 3) (b 1)))))))⟩]

/-- The file declares `c` as Lean does. -/
def Usual (c : Name) : Prop :=
  ∀ d ∈ f.decls, c ∈ d.names → ∃ s v q, (q = .param v ∨ q = .max (.succ .zero) (.param v)) ∧
    stated d = some s ∧ s ∈ usual v q

/-- `a` is one of the three axioms; it and what its type names are declared as Lean does. -/
def Standard (a : Name) : Prop :=
  a ∈ standardAxioms ∧ f.Usual a ∧
    ∀ c u, .axiom c u ∈ f.decls → c.name = a → ∀ n ∈ c.type.uses, f.Usual n

end Soulgem.File

namespace Soulgem

inductive Ty
  | prop
  | nat
  | fn (a b : Ty)

@[reducible] def Ty.El : Ty → Type
  | prop => Prop
  | nat => Nat
  | fn a b => a.El → b.El

inductive Var : List Ty → Ty → Type
  | here {Γ : List Ty} {a : Ty} : Var (a :: Γ) a
  | there {Γ : List Ty} {a b : Ty} : Var Γ a → Var (b :: Γ) a

inductive Tm (W : Ty → Type) : List Ty → Ty → Type
  | var {Γ a} : Var Γ a → Tm W Γ a
  | app {Γ a b} : Tm W Γ (.fn a b) → Tm W Γ a → Tm W Γ b
  | lam {Γ a b} : Tm W (a :: Γ) b → Tm W Γ (.fn a b)
  | zero {Γ} : Tm W Γ .nat
  | succ {Γ} : Tm W Γ .nat → Tm W Γ .nat
  | natRec {Γ a} : Tm W Γ a → Tm W Γ (.fn .nat (.fn a a)) → Tm W Γ .nat → Tm W Γ a
  | false {Γ} : Tm W Γ .prop
  | eq {Γ a} : Tm W Γ a → Tm W Γ a → Tm W Γ .prop
  | not {Γ} : Tm W Γ .prop → Tm W Γ .prop
  | imp {Γ} : Tm W Γ .prop → Tm W Γ .prop → Tm W Γ .prop
  | all {Γ} (a : Ty) : Tm W (a :: Γ) .prop → Tm W Γ .prop
  | ex {Γ} (a : Ty) : Tm W (a :: Γ) .prop → Tm W Γ .prop
  | un {Γ a b} : W (.fn a b) → Tm W Γ a → Tm W Γ b
  | bin {Γ a b c} : W (.fn a (.fn b c)) → Tm W Γ a → Tm W Γ b → Tm W Γ c

def Vals (Γ : List Ty) : Type := ∀ a, Var Γ a → a.El

def Vals.nil : Vals [] := nofun

def Vals.cons {Γ : List Ty} {a : Ty} (x : a.El) (ρ : Vals Γ) : Vals (a :: Γ)
  | _, .here => x
  | _, .there v => ρ _ v

def Tm.eval {W : Ty → Type} (V : ∀ a, W a → a.El) {Γ : List Ty} {a : Ty} : Tm W Γ a → Vals Γ → a.El
  | .var v, ρ => ρ _ v
  | .app f x, ρ => f.eval V ρ (x.eval V ρ)
  | .lam t, ρ => fun x => t.eval V (ρ.cons x)
  | .zero, _ => (0 : Nat)
  | .succ n, ρ => Nat.succ (n.eval V ρ)
  | .natRec z s n, ρ => Nat.rec (z.eval V ρ) (fun k x => s.eval V ρ k x) (n.eval V ρ)
  | .false, _ => False
  | .eq x y, ρ => x.eval V ρ = y.eval V ρ
  | .not p, ρ => ¬ p.eval V ρ
  | .imp p q, ρ => p.eval V ρ → q.eval V ρ
  | .all a p, ρ => ∀ x : a.El, p.eval V (ρ.cons x)
  | .ex a p, ρ => ∃ x : a.El, p.eval V (ρ.cons x)
  | .un o x, ρ => V _ o (x.eval V ρ)
  | .bin o x y, ρ => V _ o (x.eval V ρ) (y.eval V ρ)

inductive Op : Ty → Type
  | add : Op (.fn .nat (.fn .nat .nat))
  | sub : Op (.fn .nat (.fn .nat .nat))
  | mul : Op (.fn .nat (.fn .nat .nat))
  | div : Op (.fn .nat (.fn .nat .nat))
  | mod : Op (.fn .nat (.fn .nat .nat))
  | pow : Op (.fn .nat (.fn .nat .nat))
  | gcd : Op (.fn .nat (.fn .nat .nat))
  | le : Op (.fn .nat (.fn .nat .prop))
  | lt : Op (.fn .nat (.fn .nat .prop))
  | dvd : Op (.fn .nat (.fn .nat .prop))
  | prime : Op (.fn .nat .prop)
  | and : Op (.fn .prop (.fn .prop .prop))
  | or : Op (.fn .prop (.fn .prop .prop))

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

def Op.eval : (a : Ty) → Op a → a.El
  | _, add => fun (m n : Nat) => m + n
  | _, sub => fun (m n : Nat) => m - n
  | _, mul => fun (m n : Nat) => m * n
  | _, div => fun (m n : Nat) => m / n
  | _, mod => fun (m n : Nat) => m % n
  | _, pow => fun (m n : Nat) => m ^ n
  | _, gcd => fun (m n : Nat) => Nat.gcd m n
  | _, le => fun (m n : Nat) => m ≤ n
  | _, lt => fun (m n : Nat) => m < n
  | _, dvd => fun (m n : Nat) => m ∣ n
  | _, prime => IsPrime
  | _, and => And
  | _, or => Or

abbrev Sentence := Tm Op [] .prop

def Sentence.Holds (φ : Sentence) : Prop := φ.eval Op.eval .nil

inductive NoWord : Ty → Type

def NoWord.eval (a : Ty) (w : NoWord a) : a.El := nomatch w

abbrev Plain := Tm NoWord [] .prop

def Plain.Holds (φ : Plain) : Prop := φ.eval NoWord.eval .nil

def Ty.enc : Ty → Tree
  | prop => .sort .zero
  | nat => .const `Nat []
  | fn a b => .pi a.enc b.enc

def Var.index {Γ : List Ty} {a : Ty} : Var Γ a → Nat
  | here => 0
  | there v => v.index + 1

def underBinder (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => σ i + 1

/-- The raw term. `σ` sends the index of a variable to its index at this place. -/
def Tm.enc {Γ : List Ty} {a : Ty} (σ : Nat → Nat) : Tm NoWord Γ a → Tree
  | .var v => .bvar (σ v.index)
  | .app f x => .app (f.enc σ) (x.enc σ)
  | .lam (a := a) t => .lam a.enc (t.enc (underBinder σ))
  | .zero => .const `Nat.zero []
  | .succ n => .app (.const `Nat.succ []) (n.enc σ)
  | .natRec (a := a) z s n =>
    .app (.app (.app (.app (.const `Nat.rec [.succ .zero])
      (.lam (.const `Nat []) a.enc)) (z.enc σ)) (s.enc σ)) (n.enc σ)
  | .false => .const `False []
  | .eq (a := a) x y => .app (.app (.app (.const `Eq [.succ .zero]) a.enc) (x.enc σ)) (y.enc σ)
  | .not p => .pi (p.enc σ) (.const `False [])
  | .imp p q => .pi (p.enc σ) (q.enc fun i => σ i + 1)
  | .all a p => .pi a.enc (p.enc (underBinder σ))
  | .ex a p => .pi (.pi a.enc (.pi (p.enc (underBinder σ)) (.const `False []))) (.const `False [])

def Plain.tree (φ : Plain) : Tree := φ.enc id

end Soulgem

namespace Soulgem

abbrev Word := List Char

def word (s : String) : Word := s.toList

def varWord (level : Nat) : Word := 'x' :: level.repr.toList

def Ty.words : Ty → List Word
  | prop => [word "Prop"]
  | nat => [word "Nat"]
  | fn a b => word "(" :: (a.words ++ word "->" :: (b.words ++ [word ")"]))

def Op.word : {a : Ty} → Op a → Word
  | _, add => Soulgem.word "+"
  | _, sub => Soulgem.word "monus"
  | _, mul => Soulgem.word "*"
  | _, div => Soulgem.word "div"
  | _, mod => Soulgem.word "mod"
  | _, pow => Soulgem.word "^"
  | _, gcd => Soulgem.word "gcd"
  | _, le => Soulgem.word "<="
  | _, lt => Soulgem.word "<"
  | _, dvd => Soulgem.word "divides"
  | _, prime => Soulgem.word "prime"
  | _, and => Soulgem.word "and"
  | _, or => Soulgem.word "or"

def Tm.numeral {W : Ty → Type} {Γ : List Ty} {a : Ty} : Tm W Γ a → Option Nat
  | .zero => some 0
  | .succ n => n.numeral.map (· + 1)
  | _ => none

def Ty.equals : Ty → Word
  | prop => word "<->"
  | _ => word "="

def bracket (operand : Bool) (ws : List Word) : List Word :=
  if operand then word "(" :: (ws ++ [word ")"]) else ws

def Tm.words : {Γ : List Ty} → {a : Ty} → (operand : Bool) → Tm Op Γ a → List Word
  | Γ, _, _, .var v => [varWord (Γ.length - 1 - v.index)]
  | _, _, _, .app f x => word "(" :: (f.words true ++ word "$" :: (x.words true ++ [word ")"]))
  | Γ, _, i, .lam (a := a) t =>
    bracket i (word "fun" :: varWord Γ.length :: word ":" :: (a.words ++ word "=>" :: t.words Bool.false))
  | _, _, _, .zero => [word "0"]
  | _, _, _, .succ n => match n.numeral with
    | some k => [(k + 1).repr.toList]
    | none => word "(" :: word "succ" :: (n.words true ++ [word ")"])
  | _, _, _, .natRec z s n =>
    word "(" :: word "rec" :: (z.words true ++ (s.words true ++ (n.words true ++ [word ")"])))
  | _, _, _, .false => [word "False"]
  | _, _, _, .eq (a := a) x y => word "(" :: (x.words true ++ a.equals :: (y.words true ++ [word ")"]))
  | _, _, _, .not p => word "not" :: p.words true
  | _, _, _, .imp p q => word "(" :: (p.words true ++ word "->" :: (q.words true ++ [word ")"]))
  | Γ, _, i, .all a p =>
    bracket i (word "forall" :: varWord Γ.length :: word ":" :: (a.words ++ word "," :: p.words Bool.false))
  | Γ, _, i, .ex a p =>
    bracket i (word "exists" :: varWord Γ.length :: word ":" :: (a.words ++ word "," :: p.words Bool.false))
  | _, _, _, .un o x => o.word :: x.words true
  | _, _, _, .bin o x y => word "(" :: (x.words true ++ o.word :: (y.words true ++ [word ")"]))

def spaced (ws : List Word) : Word := ws.flatMap fun w => w ++ [' ']

/-- The `;` at the end stands nowhere else in the line, so a line that was cut does not have it. -/
def trueText (φ : Sentence) : Word := spaced (word "TRUE" :: φ.words false) ++ [';']

def byte (c : Char) : UInt8 := UInt8.ofNat c.toNat

def trueLine (φ : Sentence) : List UInt8 := (trueText φ).map byte

end Soulgem

namespace Soulgem

structure ReadEv where
  off : Nat
  want : Nat
  got : Bytes
deriving DecidableEq

def ReadEv.isEnd (r : ReadEv) : Bool := decide (0 < r.want) && r.got.isEmpty

def ReadEv.at (r : ReadEv) (i : Nat) : Option UInt8 :=
  if r.off ≤ i then r.got[i - r.off]? else none

def lastAt (rs : List ReadEv) (i : Nat) : Option UInt8 := rs.reverse.findSome? (·.at i)

def inputEnd (rs : List ReadEv) : Option Nat := (rs.reverse.find? ReadEv.isEnd).map (·.off)

/-- The byte string the run read: the last answer at every offset, up to the last end of file. -/
def inputOf (rs : List ReadEv) : Option Bytes :=
  (inputEnd rs).bind fun e => (List.range e).mapM (lastAt rs)

inductive Exit
  | code (n : Nat)
  | killed
deriving DecidableEq

structure Run where
  reads : List ReadEv
  reported : Bytes
  exit : Exit

def Run.input (x : Run) : Option Bytes := inputOf x.reads

end Soulgem

namespace Soulgem

/-- No constant of `d` is unsafe or partial. soulgem does not check the others. -/
def Decl.isSafe : Decl → Bool
  | .axiom _ u | .opaque _ _ u _ => !u
  | .def _ _ _ s _ => (s matches .safe)
  | .inductive ts cs rs => !(ts.any (·.isUnsafe) || cs.any (·.isUnsafe) || rs.any (·.isUnsafe))
  | .thm .. | .quot .. => true

namespace File

variable (f : File)

/-- `a` is declared in a declaration that is not checked, or it needs an axiom that is not one of Lean's three as Lean declares it. -/
def Unproved (a : Name) : Prop :=
  (∃ d ∈ f.decls, a ∈ d.names ∧ d.isSafe = false) ∨ ∃ x, f.Needs a x ∧ f.IsAxiom x ∧ ¬ f.Standard x

/-- What the file proves is true, unless it is `Unproved`, if its type is literally the raw term of a `Plain` sentence and the constants
in it are declared as in Lean. Such a term has no constant but `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`, `Eq` and `False`. -/
def Sound : Prop :=
  ∀ d ∈ f.decls, ∀ t φ, d.Proves t (Plain.tree φ) → (∀ c ∈ φ.tree.uses, f.Usual c) →
    ¬ f.Unproved t → φ.Holds

end File

def digits (n : Nat) : Bytes := n.repr.toList.map byte

def hex (d : Nat) : UInt8 := .ofNat (if d < 10 then 48 + d else 55 + d)

def shownByte (b : UInt8) : Bytes :=
  if 33 ≤ b.toNat ∧ b.toNat < 127 ∧ b.toNat ∉ [35, 37, 46] then [b]
  else [37, hex (b.toNat / 16), hex (b.toNat % 16)]

/-- Each part of a name follows a `.`, or a `#` if it is a number. -/
def shownName : Name → Bytes
  | .anonymous => []
  | .str p s => shownName p ++ 46 :: s.toByteArray.data.toList.flatMap shownByte
  | .num p n => shownName p ++ 35 :: digits n

inductive Line
  | unproved (a : Name)
  | true (φ : Sentence)
  | accept (bytes lines : Nat)
  | note (text : Bytes)

def Line.text : Line → Bytes
  | .unproved a => (word "UNPROVED ").map byte ++ shownName a ++ (word " ;").map byte
  | .true φ => trueLine φ
  | .accept n k =>
    (word "ACCEPT ").map byte ++ digits n ++ (word " BYTES ").map byte ++ digits k ++ (word " LINES").map byte
  | .note t => byte '#' :: t

def printed (ls : List Line) : Bytes := ls.flatMap fun l => l.text ++ [10]

/-- The run read `b`, which is the file `f`, and the lines `before` name exactly the constants that are `Unproved`. -/
structure Accepted (Typed : File → Prop) (input : Option Bytes) (before : List Line) (b : Bytes) (f : File) : Prop where
  input : input = some b
  denotes : Short.Denotes b f
  typed : Typed f
  sound : f.Sound
  unproved : ∀ a, f.Unproved a ↔ .unproved a ∈ before

def printable (t : Bytes) : Prop := ∀ b ∈ t, 32 ≤ b.toNat ∧ b.toNat < 127

/-- `TRUE φ`: `φ` holds, but not that the file proves it. `ACCEPT n BYTES k LINES`: the `n` bytes that the run read are accepted, and
`k` lines stand before this one, the last. An `UNPROVED` line counts only with an `ACCEPT` line below it. -/
def Line.Says (Typed : File → Prop) (input : Option Bytes) (before after : List Line) : Line → Prop
  | .true φ => φ.Holds
  | .accept n k => after = [] ∧ before.length = k ∧ ∃ b f, b.length = n ∧ Accepted Typed input before b f
  | .unproved _ => True
  | .note t => printable t

/-- `Runs`: the runs of the executable, killed ones included. The output is the beginning of a text of lines that all hold; at exit 0 it
is all of that text, with an `ACCEPT` line. It is what `write` has reported as written: after a failed or interrupted `write`, a file can
hold other bytes. -/
def Claim (Runs : Run → Prop) (Typed : File → Prop) : Prop :=
  ∀ x, Runs x → ∃ ls : List Line, x.reported <+: printed ls ∧
    (∀ before l after, ls = before ++ l :: after → l.Says Typed x.input before after) ∧
    (x.exit = .code 0 → x.reported = printed ls ∧ ∃ n k, .accept n k ∈ ls)

end Soulgem

/-! What x86-64 instructions do to registers, flags and memory. Sizes `w` are in bits. Registers are numbered 0 rax, 1 rcx, 2 rdx, 3 rbx, 4 rsp.
Sources: Intel SDM (volume 2, 325383-093; volume 1, 3.4 and appendix B) and AMD APM volume 3 (24594, 3.36).
The processor is taken to do what both manuals promise, without errata, and to report POPCNT, BMI1 and BMI2. -/

section

set_option autoImplicit false

namespace Soulgem.Cpu

abbrev Word := BitVec 64

abbrev Reg := Fin 16

/-- The parity and the adjust flag are left out: `CpuDecode.lean` refuses what reads them. -/
structure Flags where
  (cf zf sf of : Bool)
deriving DecidableEq

/-- `mem`: the bytes that are known. `pc`: the address behind the instruction, until a jump changes it. -/
structure State where
  reg : Reg → Word
  flags : Flags
  mem : Word → Option UInt8
  pc : Word

/-- `deny`: where no read (`false`) or no write (`true`) succeeds. The others are results that a manual leaves undefined (`flags`, `word`)
and the effect of an access to unknown memory (`fault`, `byte`). A program has to be right for all their values. -/
structure World where
  deny : Bool → Word → Bool
  flags : Flags
  word : Word
  fault : Bool
  byte : Word → UInt8

/-- `failure` is a fault: the instruction changes nothing and the process dies. -/
abbrev M := ReaderT World (StateT State Option)

inductive Base | none | reg (r : Reg) | next
deriving DecidableEq

structure Addr where
  base : Base
  index : Option (Reg × Nat)
  disp : Word
  short : Bool
deriving DecidableEq

/-- `high r`: bits 8 to 15 of `r`. -/
inductive Loc | reg (r : Reg) | high (r : Reg) | mem (a : Addr)
deriving DecidableEq

inductive Src | loc (l : Loc) | imm (v : Word)
deriving DecidableEq

def Addr.at (a : Addr) (s : State) : Word :=
  let base := match a.base with | .none => 0 | .reg r => s.reg r | .next => s.pc
  let index := match a.index with | none => 0 | some (r, scale) => s.reg r * .ofNat 64 scale
  let sum := base + index + a.disp
  if a.short then (sum.setWidth 32).setWidth 64 else sum

def access (write : Bool) (a : Word) (bytes : Nat) : M Unit := do
  let W ← read
  let s ← get
  if (List.range bytes).any fun i =>
    let b := a + .ofNat 64 i
    W.deny write b || (s.mem b).isNone && W.fault
  then failure

def le : List UInt8 → Nat
  | [] => 0
  | b :: c => b.toNat + 256 * le c

def load (w : Nat) (a : Word) : M (BitVec w) := do
  access false a (w / 8)
  let W ← read
  let s ← get
  return .ofNat w (le ((List.range (w / 8)).map fun i =>
    let b := a + .ofNat 64 i
    (s.mem b).getD (W.byte b)))

def store {w : Nat} (a : Word) (v : BitVec w) : M Unit := do
  access true a (w / 8)
  modify fun s => { s with mem := fun b =>
    let i := (b - a).toNat
    if i < w / 8 then (s.mem b).map fun _ => ⟨(v >>> (8 * i)).setWidth 8⟩ else s.mem b }

def putReg (r : Reg) (v : Word) : M Unit :=
  modify fun s => { s with reg := fun q => if q = r then v else s.reg q }

def setReg {w : Nat} (r : Reg) (v : BitVec w) : M Unit := do
  let old := (← get).reg r
  putReg r (if 32 ≤ w then v.setWidth 64 else old >>> w <<< w ||| v.setWidth 64)

def setFlags (f : Flags) : M Unit := modify fun s => { s with flags := f }

def jumpTo (a : Word) : M Unit := modify fun s => { s with pc := a }

def getReg (w : Nat) (r : Reg) : M (BitVec w) := return ((← get).reg r).setWidth w

def Loc.read (w : Nat) : Loc → M (BitVec w)
  | .reg r => getReg w r
  | .high r => return ((← get).reg r >>> 8).setWidth w
  | .mem a => do load w (a.at (← get))

def Loc.write {w : Nat} (v : BitVec w) : Loc → M Unit
  | .reg r => setReg r v
  | .high r => do putReg r ((← get).reg r &&& ~~~(0xff00 : Word) ||| v.setWidth 64 <<< 8)
  | .mem a => do store (a.at (← get)) v

def Src.read (w : Nat) : Src → M (BitVec w)
  | .loc l => l.read w
  | .imm v => return v.setWidth w

variable {w : Nat}

def flagsOf (v : BitVec w) (cf of : Bool) : Flags := { cf, zf := v == 0, sf := v.msb, of }

def add (a b : BitVec w) (c : Nat) : BitVec w × Flags :=
  let v := a + b + .ofNat w c
  (v, flagsOf v (2 ^ w ≤ a.toNat + b.toNat + c) (v.toInt != a.toInt + b.toInt + c))

def sub (a b : BitVec w) (c : Nat) : BitVec w × Flags :=
  let v := a - b - .ofNat w c
  (v, flagsOf v (a.toNat < b.toNat + c) (v.toInt != a.toInt - b.toInt - c))

def holds (code : Nat) (f : Flags) : Bool :=
  let yes := match code / 2 with
    | 0 => f.of | 1 => f.cf | 2 => f.zf | 3 => f.cf || f.zf
    | 4 => f.sf | 6 => f.sf != f.of | _ => f.zf || f.sf != f.of
  if code % 2 = 0 then yes else !yes

inductive Alu | add | or | adc | sbb | and | sub | xor | cmp | test
deriving DecidableEq

def Alu.run (op : Alu) (a b : BitVec w) (old : Flags) : BitVec w × Flags :=
  let logic (v : BitVec w) := (v, flagsOf v false false)
  match op with
  | .add => Cpu.add a b 0 | .adc => Cpu.add a b old.cf.toNat
  | .sub | .cmp => Cpu.sub a b 0 | .sbb => Cpu.sub a b old.cf.toNat
  | .and | .test => logic (a &&& b) | .or => logic (a ||| b) | .xor => logic (a ^^^ b)

inductive Unary | not | neg | inc | dec
deriving DecidableEq

def Unary.run (op : Unary) (a : BitVec w) (old : Flags) : BitVec w × Flags :=
  match op with
  | .not => (~~~a, old)
  | .neg => Cpu.sub 0 a 0
  | .inc => let (v, f) := Cpu.add a 1 0; (v, { f with cf := old.cf })
  | .dec => let (v, f) := Cpu.sub a 1 0; (v, { f with cf := old.cf })

inductive Shift | rol | shl | shr | sar
deriving DecidableEq

def Shift.once (op : Shift) : BitVec w × Bool → BitVec w × Bool := fun (a, _) =>
  let bit (b : Bool) := BitVec.ofNat w b.toNat
  match op with
  | .shl => (a <<< 1, a.msb)
  | .rol => (a <<< 1 ||| bit a.msb, a.msb)
  | .shr => (a >>> 1, a.getLsbD 0)
  | .sar => (a.sshiftRight 1, a.getLsbD 0)

def Shift.many (op : Shift) (n : Nat) (a : BitVec w × Bool) : BitVec w × Bool := n.iterate op.once a

def maskCount (w n : Nat) : Nat := n % if w = 64 then 64 else 32

/-- Beyond a count of 1 the overflow flag is undefined, as is the carry of `shl` and `shr` once all bits have left. -/
def Shift.run (op : Shift) (a : BitVec w) (n : Nat) (old undef : Flags) : BitVec w × Flags :=
  if n = 0 then (a, old) else
  let (v, c) := op.many n (a, old.cf)
  let of := if n = 1 then v.msb != a.msb else undef.of
  match op with
  | .rol => (v, { old with cf := c, of })
  | .sar => (v, flagsOf v c of)
  | .shl | .shr => (v, flagsOf v (if n < w then c else undef.cf) of)

def multiply (signed : Bool) (a b : BitVec w) : BitVec (2 * w) × Bool :=
  let wide (x : BitVec w) := if signed then x.signExtend (2 * w) else x.setWidth (2 * w)
  let p := wide a * wide b
  (p, p != wide (p.setWidth w))

def count (p : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter p).length

/-- `w`: operand size. The first operand is the destination. In `jmp` and `call` an immediate is a distance. -/
inductive Instr
  | mov (w : Nat) (d : Loc) (s : Src)
  | extend (signed : Bool) (w «from» : Nat) (d : Reg) (s : Loc)
  | alu (op : Alu) (w : Nat) (d : Loc) (s : Src)
  | unary (op : Unary) (w : Nat) (d : Loc)
  | shift (op : Shift) (w : Nat) (d : Loc) (n : Src)
  | shiftx (op : Shift) (w : Nat) (d : Reg) (s : Loc) (n : Reg)
  | mul (signed : Bool) (w : Nat) (s : Loc)
  | imul (w : Nat) (d : Reg) (a : Loc) (b : Src)
  | lea (w : Nat) (d : Reg) (a : Addr)
  | cmov (code w : Nat) (d s : Reg)
  | set (code : Nat) (d : Loc)
  | bt (w : Nat) (a : Reg) (n : Src)
  | tzcnt (w : Nat) (d : Reg) (s : Loc)
  | popcnt (w : Nat) (d : Reg) (s : Loc)
  | push (s : Src)
  | pop (d : Reg)
  | jcc (code : Nat) (distance : Word)
  | jmp (target : Src)
  | call (target : Src)
  | ret
  | nop
  | ud2
deriving DecidableEq

def pushWord (v : Word) : M Unit := do
  let top := (← get).reg 4 - 8
  store top v
  setReg 4 top

def popWord : M Word := do
  let top := (← get).reg 4
  let v ← load 64 top
  setReg 4 (top + 8)
  return v

def target : Src → M Word
  | .imm distance => return (← get).pc + distance
  | .loc l => l.read 64

def Instr.run (i : Instr) : M Unit := do
  let old := (← get).flags
  let undef := (← read).flags
  match i with
  | .mov w d s => d.write (← s.read w)
  | .extend signed w «from» d s =>
    let v ← s.read «from»
    setReg d (if signed then v.signExtend w else v.setWidth w)
  | .alu op w d s =>
    let b ← s.read w
    let a ← d.read w
    let (v, f) := op.run a b old
    setFlags f
    unless op = .cmp || op = .test do d.write v
  | .unary op w d =>
    let (v, f) := op.run (← d.read w) old
    setFlags f
    d.write v
  | .shift op w d n =>
    let (v, f) := op.run (← d.read w) (maskCount w (← n.read 8).toNat) old undef
    setFlags f
    d.write v
  | .shiftx op w d s n => setReg d (op.many (maskCount w (← getReg w n).toNat) (← s.read w, false)).1
  | .mul signed w s =>
    let (p, big) := multiply signed (← getReg w 0) (← s.read w)
    if w = 8 then setReg 0 (p.setWidth 16) else do
      setReg 0 (p.setWidth w)
      setReg 2 ((p >>> w).setWidth w)
    setFlags { undef with cf := big, of := big }
  | .imul w d a b =>
    let (p, big) := multiply true (← a.read w) (← b.read w)
    setReg d (p.setWidth w)
    setFlags { undef with cf := big, of := big }
  | .lea w d a => setReg d ((a.at (← get)).setWidth w)
  | .cmov code w d s => setReg d (← getReg w (if holds code old then s else d))
  | .set code d => d.write (BitVec.ofNat 8 (holds code old).toNat)
  | .bt w a n => setFlags { undef with cf := (← getReg w a).getLsbD ((← n.read w).toNat % w) }
  | .tzcnt w d s => -- processors without BMI1 run `bsf`, which sets other flags and for 0 leaves `d` undefined
    let v ← s.read w
    if v = 0 then setReg d (← read).word else setReg d (BitVec.ofNat w (count (fun i => v &&& .ofNat w (2 ^ (i + 1) - 1) == 0) w))
    setFlags undef
  | .popcnt w d s =>
    let v ← s.read w
    setReg d (BitVec.ofNat w (count v.getLsbD w))
    setFlags { cf := false, zf := v == 0, sf := false, of := false }
  | .push s => pushWord (← s.read 64)
  | .pop d => setReg d (← popWord)
  | .jcc code distance => if holds code old then jumpTo ((← get).pc + distance)
  | .jmp t => jumpTo (← target t)
  | .call t =>
    let a ← target t
    pushWord (← get).pc
    jumpTo a
  | .ret => jumpTo (← popWord)
  | .nop => return
  | .ud2 => failure

end Soulgem.Cpu

end

/-! x86-64 machine code to instructions. What is not listed here is refused.
References are to the Intel SDM, volume 2; opcode maps in appendix A. -/

section

set_option autoImplicit false

namespace Soulgem.Cpu

abbrev Code := List UInt8

abbrev Read := StateT Code Option

def byte : Read UInt8 := fun c => match c with | [] => none | b :: c => some (b, c)

def imm (n : Nat) : Read Word := fun c =>
  if n ≤ c.length then some ((BitVec.ofNat (8 * n) (le (c.take n))).signExtend 64, c.drop n) else none

inductive Kind | none | p66 | f3
deriving DecidableEq

/-- `short`: prefix 67. `w r x b`: the bits of REX or VEX (2.2.1.2, 2.3.5). -/
structure Prefix where
  short : Bool
  kind : Kind
  rex : Bool
  (w r x b : Bool)

def reg (high : Bool) (low : Nat) : Reg := .ofNat 16 (low % 8 + 8 * high.toNat)

/-- Without REX, byte registers 4 to 7 are bits 8 to 15 of the first four (table 3-1). -/
def Prefix.loc (p : Prefix) (w : Nat) (r : Reg) : Loc :=
  if w = 8 ∧ ¬ p.rex ∧ 4 ≤ r.val ∧ r.val < 8 then .high (r - 4) else .reg r

structure ModRM where
  field : Reg
  rm : Reg ⊕ Addr

def ModRM.digit (m : ModRM) : Nat := m.field.val % 8

def Prefix.modrm (p : Prefix) : Read ModRM := do
  let m := (← byte).toNat
  let (mod, field, rm) := (m / 64, reg p.r (m / 8), m % 8)
  let distance : Read Word := if mod = 0 then pure 0 else imm (if mod = 1 then 1 else 4)
  if mod = 3 then if p.short then failure else return ⟨field, .inl (reg p.b rm)⟩
  else if rm = 4 then
    let s := (← byte).toNat
    let i := reg p.x (s / 8)
    let index := if i = 4 then none else some (i, 2 ^ (s / 64))
    if mod = 0 ∧ s % 8 = 5 then return ⟨field, .inr ⟨.none, index, ← imm 4, p.short⟩⟩
    else return ⟨field, .inr ⟨.reg (reg p.b s), index, ← distance, p.short⟩⟩
  else if mod = 0 ∧ rm = 5 then return ⟨field, .inr ⟨.next, none, ← imm 4, p.short⟩⟩
  else return ⟨field, .inr ⟨.reg (reg p.b rm), none, ← distance, p.short⟩⟩

def Prefix.operand (p : Prefix) (w : Nat) (m : ModRM) : Loc :=
  match m.rm with
  | .inl r => p.loc w r
  | .inr a => .mem a

def Prefix.size (p : Prefix) : Nat := if p.w then 64 else if p.kind = .p66 then 16 else 32

/-- The stack and branch instructions are read without prefixes 66 and 67: Intel and AMD differ on 66 there. -/
def Prefix.bare (p : Prefix) : Bool := p.kind = .none && !p.short

def aluOf (n : Nat) : Alu :=
  match n % 8 with
  | 0 => .add | 1 => .or | 2 => .adc | 3 => .sbb | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

def shiftOf (n : Nat) : Read Shift :=
  match n with
  | 0 => pure .rol | 4 => pure .shl | 5 => pure .shr | 7 => pure .sar | _ => failure

def condition (o : Nat) : Read Nat := if o % 16 / 2 = 5 then failure else pure (o % 16)

def plain (b : Bool) (o : Nat) : Read Instr := do
  if 0x50 ≤ o ∧ o < 0x58 then return .push (.loc (.reg (reg b o)))
  else if 0x58 ≤ o ∧ o < 0x60 then return .pop (reg b o)
  else if 0x70 ≤ o ∧ o < 0x80 then return .jcc (← condition o) (← imm 1)
  else match o with
  | 0x68 => return .push (.imm (← imm 4))
  | 0x6A => return .push (.imm (← imm 1))
  | 0xC3 => return .ret
  | 0xE8 => return .call (.imm (← imm 4))
  | 0xE9 => return .jmp (.imm (← imm 4))
  | 0xEB => return .jmp (.imm (← imm 1))
  | _ => failure

/-- One-byte opcodes for which a prefix 66 or 67 would have no meaning. Such use is reserved (2.1.1). -/
def Prefix.reserved (p : Prefix) (o : Nat) : Bool :=
  let byte := if 0xB0 ≤ o ∧ o < 0xC0 then o < 0xB8 else o % 2 = 0 ∧ o ≠ 0x90
  let alone := o < 0x40 ∧ 4 ≤ o % 8 ∨ o = 0x90 ∨ 0xA8 ≤ o ∧ o < 0xC0
  p.kind = .p66 && byte || p.short && alone

def Prefix.oneByte (p : Prefix) (o : Nat) : Read Instr := do
  let w := if o % 2 = 0 then 8 else p.size
  let short := min (w / 8) 4
  if p.reserved o then failure
  else if o < 0x40 then
    if o % 8 < 4 then
      let m ← p.modrm
      let (a, b) := (p.operand w m, p.loc w m.field)
      return if o % 8 < 2 then .alu (aluOf (o / 8)) w a (.loc b) else .alu (aluOf (o / 8)) w b (.loc a)
    else if o % 8 < 6 then return .alu (aluOf (o / 8)) w (.reg 0) (.imm (← imm short))
    else failure
  else if o = 0x63 ∧ p.w then
    let m ← p.modrm
    return .extend true 64 32 m.field (p.operand 32 m)
  else if o = 0x69 ∨ o = 0x6B then
    let m ← p.modrm
    return .imul w m.field (p.operand w m) (.imm (← imm (if o = 0x6B then 1 else short)))
  else if o = 0x80 ∨ o = 0x81 ∨ o = 0x83 then
    let m ← p.modrm
    return .alu (aluOf m.digit) w (p.operand w m) (.imm (← imm (if o = 0x83 then 1 else short)))
  else if o = 0x84 ∨ o = 0x85 then
    let m ← p.modrm
    return .alu .test w (p.operand w m) (.loc (p.loc w m.field))
  else if 0x88 ≤ o ∧ o < 0x8C then
    let m ← p.modrm
    let (a, b) := (p.operand w m, p.loc w m.field)
    return if o < 0x8A then .mov w a (.loc b) else .mov w b (.loc a)
  else if o = 0x8D then
    let m ← p.modrm
    match m.rm with
    | .inl _ => failure
    | .inr a => return .lea w m.field a
  else if o = 0x90 ∧ ¬ p.b then return .nop
  else if o = 0xA8 ∨ o = 0xA9 then return .alu .test w (.reg 0) (.imm (← imm short))
  else if 0xB0 ≤ o ∧ o < 0xC0 then
    let w := if o < 0xB8 then 8 else p.size
    return .mov w (p.loc w (reg p.b o)) (.imm (← imm (w / 8)))
  else if o = 0xC0 ∨ o = 0xC1 ∨ 0xD0 ≤ o ∧ o < 0xD4 then
    let m ← p.modrm
    let op ← shiftOf m.digit
    if w = 8 ∧ p.w then failure -- 5 or 6 bits of the count
    else if 0xD2 ≤ o then
      match m.rm with
      | .inl r => if op = .rol then failure else return .shift op w (p.loc w r) (.loc (.reg 1)) -- overflow for a count of 0
      | .inr _ => failure -- whether a count of 0 writes
    else
      let n ← if o < 0xD0 then imm 1 else pure 1
      if 0 < n.toNat ∧ n.toNat < w then return .shift op w (p.operand w m) (.imm n) else failure
  else if o = 0xC6 ∨ o = 0xC7 then
    let m ← p.modrm
    if m.digit = 0 then return .mov w (p.operand w m) (.imm (← imm short)) else failure
  else if o = 0xF6 ∨ o = 0xF7 then
    let m ← p.modrm
    let a := p.operand w m
    match m.digit with
    | 0 => return .alu .test w a (.imm (← imm short))
    | 2 => return .unary .not w a
    | 3 => return .unary .neg w a
    | 4 => return .mul false w a
    | 5 => return .mul true w a
    | _ => failure
  else if o = 0xFE ∨ o = 0xFF then
    let m ← p.modrm
    match m.digit with
    | 0 => return .unary .inc w (p.operand w m)
    | 1 => return .unary .dec w (p.operand w m)
    | n =>
      if o = 0xFF ∧ p.bare then
        let t := .loc (p.operand 64 m)
        match n with
        | 2 => return .call t
        | 4 => return .jmp t
        | 6 => return .push t
        | _ => failure
      else failure
  else if p.bare then plain p.b o
  else failure

def Prefix.twoByte (p : Prefix) (o : Nat) : Read Instr := do
  let w := p.size
  if p.kind = .f3 then
    if o = 0xB8 ∨ o = 0xBC then
      let m ← p.modrm
      return if o = 0xB8 then .popcnt w m.field (p.operand w m) else .tzcnt w m.field (p.operand w m)
    else failure
  else if 0x40 ≤ o ∧ o < 0x50 then
    let m ← p.modrm
    match m.rm with
    | .inl r => return .cmov (← condition o) w m.field r
    | .inr _ => failure -- whether a false condition reads
  else if 0x80 ≤ o ∧ o < 0x90 then
    if p.bare then return .jcc (← condition o) (← imm 4) else failure
  else if 0x90 ≤ o ∧ o < 0xA0 then
    let m ← p.modrm
    if p.kind = .p66 ∨ m.digit ≠ 0 then failure else return .set (← condition o) (p.operand 8 m)
  else match o with
  | 0x0B => if p.bare then return .ud2 else failure
  | 0x1F =>
    let m ← p.modrm
    if m.digit = 0 ∧ ¬ p.rex ∧ ¬ p.short then return .nop else failure
  | 0xA3 =>
    let m ← p.modrm
    match m.rm with
    | .inl a => return .bt w a (.loc (.reg m.field))
    | .inr _ => failure
  | 0xBA =>
    let m ← p.modrm
    match m.digit, m.rm with
    | 4, .inl r => return .bt w r (.imm (← imm 1))
    | _, _ => failure -- how many bytes it reads
  | 0xAF =>
    let m ← p.modrm
    return .imul w m.field (.reg m.field) (.loc (p.operand w m))
  | 0xB6 | 0xB7 | 0xBE | 0xBF =>
    let m ← p.modrm
    let n := if o % 2 = 0 then 8 else 16
    if n < w then return .extend (0xB8 < o) w n m.field (p.operand n m) else failure
  | _ => failure

/-- The three-byte VEX form of BMI2 with vector length 0 (2.3.5). -/
def vex (short : Bool) : Read Instr := do
  let (b1, b2, o) := ((← byte).toNat, (← byte).toNat, (← byte).toNat)
  let zero (n : Nat) : Bool := n % 2 = 0
  let p : Prefix := ⟨short, .none, true, !zero (b2 / 128), zero (b1 / 128), zero (b1 / 64), zero (b1 / 32)⟩
  let w := p.size
  let v : Reg := .ofNat 16 (15 - b2 / 8 % 16)
  let m ← p.modrm
  let (d, s) := (m.field, p.operand w m)
  if b1 % 32 = 2 ∧ b2 / 4 % 2 = 0 then
    match b2 % 4, o with
    | 1, 0xF7 => return .shiftx .shl w d s v
    | 3, 0xF7 => return .shiftx .shr w d s v
    | _, _ => failure
  else failure

def opcode (p : Prefix) (b : UInt8) : Read Instr := do
  if b = 0x0F then p.twoByte (← byte).toNat else if p.kind = .f3 then failure else p.oneByte b.toNat

def rex (short : Bool) (kind : Kind) (b : UInt8) : Read Instr := do
  let bit (n : Nat) : Bool := b.toNat / n % 2 = 1
  if b.toNat / 16 = 4 then opcode ⟨short, kind, true, bit 8, bit 4, bit 2, bit 1⟩ (← byte)
  else opcode ⟨short, kind, false, false, false, false, false⟩ b

def instr (short : Bool) (b : UInt8) : Read Instr := do
  if b = 0x66 then
    let b ← byte
    if b = 0x2E then -- only `nop`
      if (← byte) = 0x0F ∧ (← byte) = 0x1F then Prefix.twoByte ⟨short, .p66, false, false, false, false, false⟩ 0x1F else failure
    else rex short .p66 b
  else if b = 0xF3 then rex short .f3 (← byte)
  else if b = 0xC4 then vex short
  else rex short .none b

inductive Fetched | syscall | op (i : Instr) (len : Nat)
deriving DecidableEq

def decode (c : Code) : Option Fetched :=
  let start : Read Instr := do
    let b ← byte
    if b = 0x67 then instr true (← byte) else instr false b
  match c with
  | 0x0F :: 0x05 :: _ => some .syscall
  | _ => (start (c.take 15)).map fun (i, rest) => .op i ((c.take 15).length - rest.length)

end Soulgem.Cpu

end

section

set_option autoImplicit false

namespace Soulgem.X86

abbrev Addr := BitVec 64

def _root_.BitVec.plus (a : BitVec 64) (i : Nat) : Addr := a + BitVec.ofNat 64 i

structure Range where
  start : Addr
  len : Nat

def Range.Has (r : Range) (a : Addr) : Prop := ∃ i < r.len, a = r.start.plus i

structure Elf where
  entry : Addr
  base : Addr
  size : Nat
deriving DecidableEq

def Elf.text (e : Elf) : Range := ⟨e.base, e.size⟩

def elf? (img : Bytes) : Option Elf :=
  let u (off n : Nat) := Cpu.le ((img.drop off).take n)
  let entry := u 24 8
  let base := u 80 8
  if img.take 9 = [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0]
    ∧ u 16 2 = 2 ∧ u 18 2 = 62 ∧ u 20 4 = 1
    ∧ u 32 8 = 64 ∧ u 52 2 = 64 ∧ u 54 2 = 56 ∧ u 56 2 = 1
    ∧ u 64 4 = 1 ∧ u 68 4 = 5 ∧ u 72 8 = 0 ∧ u 96 8 = img.length ∧ u 104 8 = img.length ∧ u 112 8 = 4096
    ∧ base % 4096 = 0 ∧ 65536 ≤ base ∧ base + img.length ≤ 2 ^ 46
  then some ⟨.ofNat 64 entry, .ofNat 64 base, img.length⟩ else none

def isError (a : BitVec 64) : Prop := 2 ^ 64 - 4095 ≤ a.toNat

end Soulgem.X86

namespace Soulgem.Cpu

open X86 (Range Elf elf?)

abbrev Mem := Word → Option UInt8

namespace State

def rax (s : State) : Word := s.reg 0

def rdx (s : State) : Word := s.reg 2

def rsi (s : State) : Word := s.reg 6

def rdi (s : State) : Word := s.reg 7

def r8 (s : State) : Word := s.reg 8

def r9 (s : State) : Word := s.reg 9

def r10 (s : State) : Word := s.reg 10

end State

def Known (m : Mem) (a : Word) (n : Nat) : Prop := ∀ i < n, (m (a.plus i)).isSome

def Writable (e : Elf) (m : Mem) (a : Word) (n : Nat) : Prop := Known m a n ∧ ∀ i < n, ¬ e.text.Has (a.plus i)

def Has (m : Mem) (a : Word) (bs : Bytes) : Prop := ∀ i < bs.length, m (a.plus i) = bs[i]?

def fill (m : Mem) (a : Word) (bs : Bytes) : Mem := fun b => if (b - a).toNat < bs.length then bs[(b - a).toNat]? else m b

def Returns (s s' : State) (a : Word) (m : Mem) : Prop :=
  ∃ rcx r11 flags, s' =
    { reg := fun r => if r = 0 then a else if r = 1 then rcx else if r = 11 then r11 else s.reg r, flags, mem := m, pc := s.pc + 2 }

def fetch (img : Bytes) (e : Elf) (pc : Word) : Option Fetched :=
  if (pc - e.base).toNat < img.length then decode (img.drop (pc - e.base).toNat) else none

structure Loads (img : Bytes) (e : Elf) (s : State) : Prop where
  mem : s.mem = fill (fun _ => none) e.base img
  pc : s.pc = e.entry

end Soulgem.Cpu

end

/-! What a program does under Linux on this processor, for programs with one pipe.
Processes are told apart by their place in a list, not by their numbers. The pipe is a bag: the order of its bytes is open. -/

section

set_option autoImplicit false

namespace Soulgem.Cpu

open X86 (Range Elf elf? isError)

structure Proc where
  cpu : State
  guards : List Range := []
  ended : Option Exit := none

/-- `given`: every byte that a `write` may have put in. `left`: how many bytes a `write` has reported and no `read` has taken, at least. -/
structure Pipe where
  one : Nat
  other : Nat
  given : Bytes := []
  left : Nat := 0

/-- The first process is at place 0. `reported`: the bytes that `write` has reported as written. `failed`: one such `write` has answered an error. -/
structure Kernel where
  procs : List Proc
  pipe : Option Pipe := none
  reads : List ReadEv := []
  reported : Bytes := []
  failed : Bool := false

namespace Kernel

def Runs (k : Kernel) (i : Nat) (p : Proc) : Prop := k.procs[i]? = some p ∧ p.ended = none

def ends (k : Kernel) (fd : Nat) : Option Pipe := k.pipe.filter fun q => fd = q.one ∨ fd = q.other

/-- The run up to this moment. A first process that still runs counts as killed. -/
def run (k : Kernel) : Run := ⟨k.reads, k.reported, ((k.procs[0]?).bind Proc.ended).getD .killed⟩

end Kernel

/-- What the kernel does to a process: `on` lets it go on, `wild` is not described here. -/
inductive After
  | on (p : Proc) (k : Kernel)
  | fork (p child : Proc) (k : Kernel)
  | stop (x : Exit) (k : Kernel)
  | wild

section

open scoped Classical

variable (e : Elf) (k : Kernel) (i : Nat) (p : Proc) (c : After)

/-- `read` on the pipe. Only the bytes that the answer counts come from it. After an error, how many it has taken is open. -/
def ReadPipe (q : Pipe) : Prop :=
  let s := p.cpu
  if Writable e s.mem s.rsi s.rdx.toNat then
    ∃ got rest a s', got.length + rest.length ≤ s.rdx.toNat ∧ Returns s s' a (fill s.mem s.rsi (got ++ rest)) ∧
      ((a = .ofNat 64 got.length ∧ got ⊆ q.given ∧ c = .on { p with cpu := s' } { k with pipe := some { q with left := q.left - got.length } })
        ∨ (isError a ∧ c = .on { p with cpu := s' } { k with pipe := some { q with left := 0 } }))
  else c = .wild

def WritePipe (q : Pipe) : Prop :=
  let s := p.cpu
  if 0 < s.rdx.toNat ∧ s.rdx.toNat ≤ 4096 ∧ Known s.mem s.rsi s.rdx.toNat then
    ∃ bs a s', Has s.mem s.rsi bs ∧ bs.length ≤ s.rdx.toNat ∧ Returns s s' a s.mem ∧
      ((a = .ofNat 64 bs.length ∧ c = .on { p with cpu := s' } { k with pipe := some { q with given := q.given ++ bs, left := q.left + bs.length } })
        ∨ (isError a ∧ c = .on { p with cpu := s' } { k with pipe := some { q with given := q.given ++ bs } }))
  else c = .wild

/-- Standard output, by the first process. What stands there after an error is open. -/
def Write : Prop :=
  let s := p.cpu
  if i = 0 ∧ 0 < s.rdx.toNat ∧ Known s.mem s.rsi s.rdx.toNat then
    ∃ bs a s', Has s.mem s.rsi bs ∧ bs.length ≤ s.rdx.toNat ∧ Returns s s' a s.mem ∧
      ((a = .ofNat 64 bs.length ∧ c = .on { p with cpu := s' } { k with reported := k.reported ++ bs })
        ∨ (isError a ∧ c = .on { p with cpu := s' } { k with failed := true }))
  else c = .wild

def ReadInput : Prop :=
  let s := p.cpu
  if s.rdi = 0 ∧ Writable e s.mem s.rsi s.rdx.toNat then
    ∃ got rest a s', got.length + rest.length ≤ s.rdx.toNat ∧ Returns s s' a (fill s.mem s.rsi (got ++ rest)) ∧
      ((a = .ofNat 64 got.length ∧ c = .on { p with cpu := s' } { k with reads := k.reads ++ [⟨s.r10.toNat, s.rdx.toNat, got⟩] })
        ∨ (isError a ∧ c = .on { p with cpu := s' } k))
  else c = .wild

/-- Fresh memory, or with no access rights a guard; the flags are PRIVATE, ANONYMOUS, NORESERVE and FIXED_NOREPLACE. -/
def Mmap : Prop :=
  let s := p.cpu
  let n := s.rsi.toNat
  if s.r10 = 0x124022 ∧ s.r8 = 0xffffffffffffffff ∧ s.r9 = 0 ∧ 0 < n ∧ n % 4096 = 0 ∧ s.rdi.toNat + n ≤ 2 ^ 47 ∧ (s.rdx = 0 ∨ s.rdx = 3) then
    ∃ a s', (isError a ∧ Returns s s' a s.mem ∧ c = .on { p with cpu := s' } k) ∨
      ((∀ i < n, s.mem (a.plus i) = none) ∧
        if s.rdx = 0 then Returns s s' a s.mem ∧ c = .on { p with cpu := s', guards := ⟨a, n⟩ :: p.guards } k
        else Returns s s' a (fill s.mem a (List.replicate n 0)) ∧ c = .on { p with cpu := s' } k)
  else c = .wild

/-- `pipe`, by the first process and answered with 0 at most once. Which of the two numbers is the reading end is open. -/
def MakePipe : Prop :=
  let s := p.cpu
  if i = 0 ∧ k.pipe.isNone ∧ Writable e s.mem s.rdi 8 then
    ∃ a s' bs, bs.length = 8 ∧ Returns s s' a (fill s.mem s.rdi bs) ∧
      ((a = 0 ∧ c = .on { p with cpu := s' } { k with pipe := some { one := le (bs.take 4), other := le (bs.drop 4) } })
        ∨ (isError a ∧ c = .on { p with cpu := s' } k))
  else c = .wild

/-- Only the first process forks. The child gets 0; the first process gets an error exactly if there is no child. -/
def Fork : Prop :=
  let s := p.cpu
  if i = 0 then
    ∃ a s', Returns s s' a s.mem ∧ ((isError a ∧ c = .on { p with cpu := s' } k) ∨
      ∃ s'', a ≠ 0 ∧ ¬ isError a ∧ Returns s s'' 0 s.mem ∧ c = .fork { p with cpu := s' } { p with cpu := s'' } k)
  else c = .wild

def Wait : Prop :=
  let s := p.cpu
  if i = 0 ∧ s.rdi = 0xffffffffffffffff ∧ s.rsi = 0 ∧ s.rdx = 0 ∧ s.r10 = 0 then ∃ a s', Returns s s' a s.mem ∧ c = .on { p with cpu := s' } k
  else c = .wild

/-- `exit_group`. After a failed `write`, a first process that ends with 0 may leave any output. An error may be the answer of a filter. -/
def Leave : Prop :=
  let s := p.cpu
  let x := Exit.code (s.rdi.toNat % 256)
  c = .stop x k ∨ (i = 0 ∧ k.failed ∧ x = .code 0 ∧ ∃ out, c = .stop x { k with reported := out }) ∨
    ∃ a s', isError a ∧ Returns s s' a s.mem ∧ c = .on { p with cpu := s' } k

def Calls : Prop :=
  let s := p.cpu
  match s.rax.toNat with
  | 0 => match k.ends s.rdi.toNat with | some q => ReadPipe e k p c q | none => c = .wild -- read
  | 1 => -- write
    if s.rdi = 1 then if (k.ends 1).isNone then Write k i p c else c = .wild
    else match k.ends s.rdi.toNat with | some q => WritePipe k p c q | none => c = .wild
  | 9 => Mmap k p c -- mmap
  | 17 => if (k.ends 0).isNone then ReadInput e k p c else c = .wild -- pread64
  | 22 => MakePipe e k i p c -- pipe
  | 57 => Fork k i p c -- fork
  | 61 => Wait k i p c -- wait4
  | 231 => Leave k i p c -- exit_group
  | _ => c = .wild

end

/-- Guards cannot be accessed and the program cannot be written. All else in `W` is open. -/
def Allows (e : Elf) (p : Proc) (W : World) : Prop :=
  ∀ write a, W.deny write a = true ↔ (∃ g ∈ p.guards, g.Has a) ∨ write = true ∧ e.text.Has a

inductive Acts (img : Bytes) (e : Elf) (k : Kernel) (i : Nat) (p : Proc) : After → Prop
  | lost : fetch img e p.cpu.pc = none → Acts img e k i p .wild
  | call {c : After} : fetch img e p.cpu.pc = some .syscall → Calls e k i p c → Acts img e k i p c
  | next {x : Instr} {n : Nat} {W : World} {s : State} : fetch img e p.cpu.pc = some (.op x n) → Allows e p W →
      x.run W { p.cpu with pc := p.cpu.pc + .ofNat 64 n } = some ((), s) → Acts img e k i p (.on { p with cpu := s } k)
  | fault {x : Instr} {n : Nat} {W : World} : fetch img e p.cpu.pc = some (.op x n) → Allows e p W →
      x.run W { p.cpu with pc := p.cpu.pc + .ofNat 64 n } = none → Acts img e k i p (.stop .killed k)

inductive Moment
  | live (k : Kernel)
  | wild

def Kernel.stop (k : Kernel) (i : Nat) (p : Proc) (x : Exit) : Kernel := { k with procs := k.procs.set i { p with ended := some x } }

def After.moment (k : Kernel) (i : Nat) (p : Proc) : After → Moment
  | .on p k' => .live { k' with procs := k.procs.set i p }
  | .fork p c k' => .live { k' with procs := k.procs.set i p ++ [c] }
  | .stop x k' => .live (k'.stop i p x)
  | .wild => .wild

inductive Moves (img : Bytes) (e : Elf) (k : Kernel) : Moment → Prop
  | act {i : Nat} {p : Proc} {a : After} : k.Runs i p → Acts img e k i p a → Moves img e k (a.moment k i p)
  | kill {i : Nat} {p : Proc} : k.Runs i p → Moves img e k (.live (k.stop i p .killed))

inductive Leads (img : Bytes) : Moment → Prop
  | unknown : elf? img = none → Leads img .wild
  | start {e : Elf} {s : State} : elf? img = some e → Loads img e s → Leads img (.live { procs := [{ cpu := s }] })
  | step {e : Elf} {k : Kernel} {w : Moment} : elf? img = some e → Leads img (.live k) → Moves img e k w → Leads img w

/-- `x` is the run of the program up to some moment; its output is what `write` has reported as written, and
open if it ends with 0 after a failed `write`. If `wild` can be reached, every `x` is. -/
def Performs (img : Bytes) (x : Run) : Prop :=
  (∃ k, Leads img (.live k) ∧ x = k.run) ∨ Leads img .wild

end Soulgem.Cpu

end

section

set_option autoImplicit false

namespace Soulgem.X86

def bytesOf : Nat → Nat → List UInt8
  | _, 0 => []
  | N, n + 1 => UInt8.ofNat N :: bytesOf (N >>> 8) n

end Soulgem.X86

end

namespace Soulgem.C.Fin

/-- The program, without its bytes; `show.py` prints the length and the hash of those in the proof. -/
def image : Bytes := List.append (X86.bytesOf (nat_lit 0) (nat_lit 0)) (X86.bytesOf (nat_lit 0) (nat_lit 0))

end Soulgem.C.Fin

/-! ## Soulgem.C.Fin.image_sound: the assumptions and the statement, 1887 lines more -/

section

universe u v w

theorem Nat.le.le {a b : Nat} (h : Nat.le (a + 1) b) : a ≤ b := proof_omitted

end

namespace Metalean.Meta

open Lean Parser Elab Command

syntax judgementBar := "─" (noWs "─")*

syntax judgementRule :=
  ppLine ppLine (docComment)?
  withPosition(manyIndent(withPosition(term))
    judgementBar ppSpace ident (ppSpace colGt bracketedBinder)*
    ppLine withPosition(term))

syntax (name := judgement)
  declModifiers "judgement " declId (ppSpace bracketedBinder)*
  (" : " term)? (" where")?
  manyIndent(judgementRule) : command

@[macro «judgement»]
meta def expandJudgement : Macro
  | .node _ _ #[mods, _, id, binders, sig, _, rules] => do
    let ctors ← rules.getArgs.mapM fun rule => do
      let premises : Array Term := rule[1].getArgs.map (⟨·⟩)
      let name : Ident := ⟨rule[3]⟩
      let bs : Array (TSyntax ``Term.bracketedBinder) := rule[4].getArgs.map (⟨·⟩)
      let ctorType ← premises.foldrM (fun p acc => `($p → $acc)) (⟨rule[5]⟩ : Term)
      match rule[0].getOptional? with
      | some d =>
        let doc : TSyntax ``docComment := ⟨d⟩
        `(Command.ctor| $doc:docComment | $name:ident $bs* : $ctorType)
      | none => `(Command.ctor| | $name:ident $bs* : $ctorType)
    let mods : TSyntax ``declModifiers := ⟨mods⟩
    let id : TSyntax ``declId := ⟨id⟩
    let bs : Array (TSyntax ``Term.bracketedBinder) := binders.getArgs.map (⟨·⟩)
    if sig.getNumArgs == 0 then
      `(command| $mods:declModifiers inductive $id:declId $bs* where $ctors*)
    else
      let ty : Term := ⟨sig[1]⟩
      `(command| $mods:declModifiers inductive $id:declId $bs* : $ty where $ctors*)
  | _ => Macro.throwUnsupported

end Metalean.Meta

namespace Metalean.Meta

open Lean Meta Elab Command Term

syntax copyPremises := "| " ident,+ " => " term

/-- `bounded_copy N₁, ... of J₁, ... (p : P)* where | rule => premise ...` copies the mutual inductive propositions `J₁`, ... at `ℓ = 0`, with
the further parameters `(p : P)*` and one more last premise for each rule that is listed. -/
syntax (name := boundedCopy)
  "bounded_copy " ident,+ " of " ident,+ (ppSpace bracketedBinder)* " where"
  (ppLine copyPremises)* : command

private meta partial def rename (map : NameMap Name) (params : Array Expr) (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    let .const n us := e.getAppFn | return .continue
    let some n' := map.find? n | return .continue
    return .visit (mkAppN (.const n' us) (params ++ e.getAppArgs.extract 3)))

@[command_elab boundedCopy]
meta def elabBoundedCopy : CommandElab
  | `(command| bounded_copy $new,* of $old,* $bs* where $[$rules]*) => liftTermElabM do
    let olds ← old.getElems.mapM fun i => realizeGlobalConstNoOverload i
    let ns ← getCurrNamespace
    let news := new.getElems.map (ns ++ ·.getId)
    unless olds.size = news.size do throwError "{olds.size} judgements, {news.size} names"
    let map := (olds.zip news).foldl (fun m (o, n) => m.insert o n) ({} : NameMap Name)
    let mut extra : NameMap (Syntax × Term) := {}
    for r in rules do
      let `(copyPremises| | $names,* => $t) := r | throwUnsupportedSyntax
      for n in names.getElems do
        extra := extra.insert n.getId (n, t)
    let build (type : Expr) (k : Expr → TermElabM Expr) : TermElabM (Expr × Nat) :=
      forallBoundedTelescope type (some 3) fun ps body => do
        let body := body.replaceFVar ps[2]! (mkNatLit 0)
        Term.elabBinders bs fun qs => do
          let params := #[ps[0]!, ps[1]!] ++ qs
          return (← mkForallFVars params (← rename map params (← k body)), params.size)
    let mut used : NameSet := {}
    let mut types : List InductiveType := []
    let mut nparams := 0
    for (o, n) in olds.zip news do
      let info ← getConstInfoInduct o
      let (type, np) ← build info.type pure
      nparams := np
      let mut ctors : List Constructor := []
      for c in info.ctors do
        let short := c.replacePrefix o .anonymous
        if extra.contains short then used := used.insert short
        let (ctype, _) ← build (← getConstInfoCtor c).type fun body =>
          forallTelescope body fun xs concl => do
            let some (_, t) := extra.find? short | mkForallFVars xs concl
            let p ← elabTermEnsuringType t (mkSort .zero)
            synthesizeSyntheticMVarsNoPostponing
            mkForallFVars xs (← mkArrow (← instantiateMVars p) concl)
        ctors := ctors ++ [⟨n ++ short, ctype.inferImplicit nparams true⟩]
      types := types ++ [{ info with name := n, type, ctors }]
    for (n, stx, _) in extra do
      unless used.contains n do throwErrorAt stx "no rule {n}"
    addDecl (.inductDecl [] nparams types false)
    for n in news do mkCasesOn n
  | _ => throwUnsupportedSyntax

end Metalean.Meta

section

universe u v

namespace Metalean.Fin

open _root_.Fin

section

variable {α : Sort u} {n m : Nat}

def snoc (p : Fin n → α) (x : α) (i : Fin (n + 1)) : α := if h : i.val < n then p ⟨i.val, h⟩ else x

def append (a : Fin m → α) (b : Fin n → α) : Fin (m + n) → α := addCases a b

def vecEmpty : Fin 0 → α := elim0

def vecCons (x : α) (p : Fin n → α) (i : Fin (n + 1)) : α := cases x p i

end

end Fin

syntax (name := vecNotation) "![" term,* "]" : term

macro_rules
  | `(![$x:term, $xs:term,*]) => `(Fin.vecCons $x ![$xs,*])
  | `(![$x:term]) => `(Fin.vecCons $x ![])
  | `(![]) => `(Fin.vecEmpty)

end Metalean

end

namespace Metalean

universe u v w

class InstLevel (σ : Type u) (α : Type v) (β : outParam (Type w)) where
  inst : σ → α → β

namespace InstLevel

macro:max a:term noWs "{" ls:term "}" : term => `(inst $ls $a)

variable {σ : Type u} {α : Type v} {β : Type w}

instance {n : Nat} [InstLevel σ α β] :
    InstLevel σ (Fin n → α) (Fin n → β) where
  inst ls a i := inst ls (a i)

end Metalean.InstLevel

namespace Nat

variable {n m : Nat}

@[expose] def imax (n m : Nat) : Nat :=
  if m = 0 then 0 else Nat.max n m

end Nat

namespace Metalean

abbrev Param ℓ := Fin ℓ

inductive RawLevel (ℓ : Nat) where
  | zero
  | succ (l : RawLevel ℓ)
  | max (l₁ l₂ : RawLevel ℓ)
  | imax (l₁ l₂ : RawLevel ℓ)
  | param (p : Param ℓ)
deriving DecidableEq, Hashable

namespace RawLevel

variable {ℓ : Nat}

variable (ν : Param ℓ → Nat) in
def eval : RawLevel ℓ → Nat
  | zero => 0
  | succ u => u.eval + 1
  | max u₁ u₂ => Nat.max u₁.eval u₂.eval
  | imax u₁ u₂ => Nat.imax u₁.eval u₂.eval
  | param p => ν p

end Metalean.RawLevel

namespace Metalean.RawLevel

variable {ℓ : Nat} {l l₁ l₂ l₃ l₄ : RawLevel ℓ}

@[expose] protected def Equiv (l₁ l₂ : RawLevel ℓ) : Prop := l₁.eval = l₂.eval

instance : HasEquiv (RawLevel ℓ) := ⟨RawLevel.Equiv⟩

theorem Equiv.eval (h : l₁ ≈ l₂) (ν : Param ℓ → Nat) : l₁.eval ν = l₂.eval ν := proof_omitted

@[refl] theorem Equiv.refl (l : RawLevel ℓ) : l ≈ l := proof_omitted

theorem Equiv.symm (h : l₁ ≈ l₂) : l₂ ≈ l₁ := proof_omitted

theorem Equiv.trans {l₃ : RawLevel ℓ} (h : l₁ ≈ l₂) (h' : l₂ ≈ l₃) : l₁ ≈ l₃ := proof_omitted

theorem Equiv.succ (h : l₁ ≈ l₂) : l₁.succ ≈ l₂.succ := proof_omitted

theorem Equiv.max (h₁ : l₁ ≈ l₂) (h₂ : l₃ ≈ l₄) : l₁.max l₃ ≈ l₂.max l₄ := proof_omitted

theorem Equiv.imax (h₁ : l₁ ≈ l₂) (h₂ : l₃ ≈ l₄) : l₁.imax l₃ ≈ l₂.imax l₄ := proof_omitted

instance setoid (ℓ : Nat) : Setoid (RawLevel ℓ) where
  r := (· ≈ ·)
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end Metalean.RawLevel

namespace Metalean

abbrev Level (ℓ : Nat) := Quotient (RawLevel.setoid ℓ)

namespace Level

variable {ℓ ℓ₁ : Nat}

def zero : Level ℓ := .mk _ .zero

def param (p : Param ℓ) : Level ℓ := .mk _ (.param p)

def succ (u : Level ℓ) : Level ℓ :=
  Quotient.liftOn u (fun u => .mk _ (.succ u))
    fun _ _ h => Quotient.sound h.succ

def max (u v : Level ℓ) : Level ℓ :=
  Quotient.liftOn₂ u v (fun u v => .mk _ (.max u v))
    fun _ _ _ _ ha hb => Quotient.sound (ha.max hb)

def imax (u v : Level ℓ) : Level ℓ :=
  Quotient.liftOn₂ u v (fun u v => .mk _ (.imax u v))
    fun _ _ _ _ ha hb => Quotient.sound (ha.imax hb)

def one : Level ℓ := succ zero

def eval (ν : Param ℓ → Nat) (u : Level ℓ) : Nat :=
  Quotient.liftOn u (·.eval ν) fun _ _ h => h.eval ν

@[ext] theorem ext {u v : Level ℓ} (h : ∀ ν, eval ν u = eval ν v) : u = v := proof_omitted

def instRaw (σ : Param ℓ → Level ℓ₁) : RawLevel ℓ → Level ℓ₁
  | .zero => zero
  | .param p => σ p
  | .succ u => (instRaw σ u).succ
  | .max u v => (instRaw σ u).max (instRaw σ v)
  | .imax u v => (instRaw σ u).imax (instRaw σ v)

def inst (σ : Param ℓ → Level ℓ₁) (u : Level ℓ) : Level ℓ₁ :=
  u.liftOn (instRaw σ) fun a b h => ext fun ν => proof_omitted

instance : InstLevel (Param ℓ → Level ℓ₁) (Level ℓ) (Level ℓ₁) := ⟨inst⟩

end Metalean.Level

section

universe u v w

namespace Metalean

class PartialOrder (α : Type u) extends LE α where
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b

section

variable {α : Type u} [PartialOrder α] {a b : α}

@[refl, simp] theorem le_rfl : a ≤ a := proof_omitted

end

instance : PartialOrder Nat := ⟨Nat.le_refl, fun _ _ _ => Nat.le_trans, fun _ _ => Nat.le_antisymm⟩

def Monotone {α : Type u} {β : Type v} [LE α] [LE β] (f : α → β) : Prop := ∀ ⦃a b⦄, a ≤ b → f a ≤ f b

structure OrderHom (α : Type u) (β : Type v) [LE α] [LE β] where
  toFun : α → β
  monotone' : Monotone toFun

infixr:25 " →o " => OrderHom

instance {α : Type u} {β : Type v} [LE α] [LE β] : CoeFun (α →o β) fun _ => α → β := ⟨OrderHom.toFun⟩

end Metalean

end

namespace Metalean.Level

variable {ℓ : Nat}

instance : PartialOrder (Level ℓ) where
  le l₁ l₂ := ∀ ν, l₁.eval ν ≤ l₂.eval ν
  le_refl _ _ := Nat.le_refl _
  le_trans _ _ _ h h' ν := Nat.le_trans (h ν) (h' ν)
  le_antisymm _ _ h h' := Level.ext fun ν => Nat.le_antisymm (h ν) (h' ν)

end Metalean.Level

namespace Metalean

abbrev Var := Fin

end Metalean

namespace Metalean

variable {m n : Nat}

@[reducible] def Ren (m n : Nat) : Type := Var m → Var n

namespace Ren

def lift (ρ : Ren m n) : Ren (m + 1) (n + 1) := fun v =>
  if h : v.val < m then (ρ ⟨v.val, h⟩).castSucc else Fin.last n

def wkFrom (cut : Nat) : Ren n (n + 1) := fun v =>
  if _ : v.val < cut then v.castSucc else v.succ

end Metalean.Ren

namespace Metalean

inductive ConstKind where
  | «axiom»
  | «opaque»
  | «def»

structure GSig where
  nsorts : Nat
  nindices : Fin nsorts → Nat
  nctors : Fin nsorts → Nat
  nfields (s : Fin nsorts) : Fin (nctors s) → Nat

/-- Shape of a block: its own types, which of them may have eta and projections, whether the recursors may go into every sort, and its
container instances. The rules ask for these rights beside their own conditions. -/
inductive IndSig where
  | mk (nlevels nparams : Nat) (types : GSig) (eta proj : Fin types.nsorts → Bool) (elim : Bool) {ninsts : Nat}
    (insts : Fin ninsts → IndSig)

namespace IndSig

@[reducible] def nlevels : IndSig → Nat
  | mk n .. => n

@[reducible] def nparams : IndSig → Nat
  | mk _ n .. => n

@[reducible] def types : IndSig → GSig
  | mk _ _ G .. => G

@[reducible] def eta : (ι : IndSig) → Fin ι.types.nsorts → Bool
  | mk _ _ _ e _ _ _ => e

@[reducible] def proj : (ι : IndSig) → Fin ι.types.nsorts → Bool
  | mk _ _ _ _ p _ _ => p

@[reducible] def elim : IndSig → Bool
  | mk _ _ _ _ _ l _ => l

@[reducible] def ninsts : IndSig → Nat
  | mk (ninsts := n) .. => n

@[reducible] def insts : (ι : IndSig) → Fin ι.ninsts → IndSig
  | mk _ _ _ _ _ _ f => f

abbrev nsorts (ι : IndSig) : Nat := ι.types.nsorts

abbrev nindices (ι : IndSig) : Fin ι.nsorts → Nat := ι.types.nindices

abbrev nctors (ι : IndSig) : Fin ι.nsorts → Nat := ι.types.nctors

abbrev nfields (ι : IndSig) (s : Fin ι.nsorts) : Fin (ι.nctors s) → Nat := ι.types.nfields s

abbrev Grp (ι : IndSig) := Option (Fin ι.ninsts)

@[reducible] def sigOf (ι : IndSig) : ι.Grp → IndSig
  | none => ι
  | some g => ι.insts g

/-- A class: a group and one of its types. The recursor has one motive for each class. -/
abbrev Cls (ι : IndSig) := (g : ι.Grp) × Fin (ι.sigOf g).nsorts

abbrev ar (ι : IndSig) (k : ι.Cls) : Nat := (ι.sigOf k.1).nindices k.2

end IndSig

namespace Eq

@[reducible] def sig : IndSig :=
  .mk 1 2 ⟨1, fun _ => 1, fun _ => 1, fun _ _ => 0⟩ (fun _ => false) (fun _ => false) true (ninsts := 0) nofun

end Eq

inductive Sig where
  | const (kind : ConstKind) (nlevels : Nat)
  | inductive (ι : IndSig)
  | init_quot

abbrev Sig.levels : Sig → Nat
  | .const _ n => n
  | .inductive ι => ι.nlevels
  | .init_quot => 0

inductive Sigs where
  | nil
  | snoc (ζ : Sigs) (sig : Sig)

namespace Sigs

def length : Sigs → Nat
  | .nil => 0
  | .snoc pre _ => pre.length + 1

inductive IsPrefix (ζ : Sigs) : Sigs → Prop
  | refl : IsPrefix ζ ζ
  | step {ζ' : Sigs} {sig : Sig} :
    IsPrefix ζ ζ' → IsPrefix ζ (.snoc ζ' sig)

structure Prefix (ζ₁ ζ₂ : Sigs) : Type where
  valid : IsPrefix ζ₁ ζ₂

def Prefix.refl {ζ : Sigs} : Prefix ζ ζ := ⟨.refl⟩

def Prefix.step {ζ₁ ζ₂ : Sigs} {sig : Sig} (pre : Prefix ζ₁ ζ₂) :
    Prefix ζ₁ (.snoc ζ₂ sig) := ⟨.step pre.valid⟩

inductive At (sig : Sig) : Sigs → Nat → Prop
  | here {ζ : Sigs} : At sig (.snoc ζ sig) ζ.length
  | there {ζ : Sigs} {sig₁ : Sig} {p : Nat} :
    At sig ζ p → At sig (.snoc ζ sig₁) p

theorem At.map {ζ₁ ζ₂ : Sigs} {sig : Sig} {p : Nat}
    (pre : IsPrefix ζ₁ ζ₂) (h : At sig ζ₁ p) : At sig ζ₂ p := proof_omitted

end Sigs

structure Head (ζ : Sigs) (sig : Sig) where
  position : Nat
  valid : Sigs.At sig ζ position

namespace Head

def here {ζ : Sigs} {sig : Sig} : Head (.snoc ζ sig) sig :=
  ⟨ζ.length, .here⟩

def there {ζ : Sigs} {sig sig₁ : Sig} (η : Head ζ sig) : Head (.snoc ζ sig₁) sig :=
  ⟨η.position, .there η.valid⟩

def map {sig : Sig} {ζ₁ ζ₂ : Sigs} (pre : Sigs.Prefix ζ₁ ζ₂)
    (η : Head ζ₁ sig) : Head ζ₂ sig :=
  ⟨η.position, η.valid.map pre.valid⟩

end Metalean.Head

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m p a k : Nat} {ι : IndSig}

/-- Terms over declarations of the shapes `ζ`, with `ℓ` level parameters and `n` variables. Types, constructors and recursors of blocks and
quotients carry all their arguments; one that is applied to fewer is read as a function. -/
inductive Expr (ζ : Sigs) (ℓ : Nat) : (n : Nat) → Type
  | var {n : Nat} (x : Var n) : Expr ζ ℓ n
  | sort {n : Nat} (l : Level ℓ) : Expr ζ ℓ n
  | const {n : Nat} {kind : ConstKind} {nlevels : Nat}
      (η : Head ζ (.const kind nlevels))
      (ls : Fin nlevels → Level ℓ) : Expr ζ ℓ n
  | ind {n : Nat} {ι : IndSig}
      (η : Head ζ (.inductive ι))
      (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n)
      (is : Fin (ι.nindices s) → Expr ζ ℓ n) : Expr ζ ℓ n
  | ctor {n : Nat} {ι : IndSig}
      (η : Head ζ (.inductive ι))
      (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n)
      (fds : Fin (ι.nfields s c) → Expr ζ ℓ n) : Expr ζ ℓ n
  | proj {n : Nat} (idx : Nat) (maj : Expr ζ ℓ n) : Expr ζ ℓ n
  | recr {n : Nat} {ι : IndSig}
      (η : Head ζ (.inductive ι))
      (k : ι.Cls)
      (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr ζ ℓ n)
      (u : Level ℓ)
      (ms : ι.Cls → Expr ζ ℓ n)
      (mins : (g : ι.Grp) → (s : Fin (ι.sigOf g).nsorts) → Fin ((ι.sigOf g).nctors s) → Expr ζ ℓ n)
      (is : Fin (ι.ar k) → Expr ζ ℓ n)
      (maj : Expr ζ ℓ n) : Expr ζ ℓ n
  | quot {n : Nat} (η : Head ζ .init_quot) (l : Level ℓ)
      (α r : Expr ζ ℓ n) : Expr ζ ℓ n
  | quotMk {n : Nat} (η : Head ζ .init_quot) (l : Level ℓ)
      (α r a : Expr ζ ℓ n) : Expr ζ ℓ n
  | quotLift {n : Nat} (η : Head ζ .init_quot) (l₁ l₂ : Level ℓ)
      (α r β f h a : Expr ζ ℓ n) : Expr ζ ℓ n
  | quotInd {n : Nat} (η : Head ζ .init_quot) (l : Level ℓ)
      (α r β f a : Expr ζ ℓ n) : Expr ζ ℓ n
  | app {n : Nat} (e₁ e₂ : Expr ζ ℓ n) : Expr ζ ℓ n
  | lam {n : Nat} (e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) : Expr ζ ℓ n
  | forallE {n : Nat} (e : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) : Expr ζ ℓ n
  | letE {n : Nat} (e₁ e₂ : Expr ζ ℓ n) (e' : Expr ζ ℓ (n + 1)) : Expr ζ ℓ n

@[match_pattern] def Expr.appList (η : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) : Expr ζ ℓ n :=
  args.foldl .app η

abbrev Expr.prop : Expr ζ ℓ n := .sort .zero

@[simp] def Expr.map (pre : Sigs.Prefix ζ₁ ζ₂) {n : Nat} : Expr ζ₁ ℓ n → Expr ζ₂ ℓ n
  | .var v => .var v
  | .sort u => .sort u
  | .const η ls => .const (η.map pre) ls
  | .ind η s us ps is =>
    .ind (η.map pre) s us (fun i => (ps i).map pre) fun i => (is i).map pre
  | .ctor η s c us ps fds =>
    .ctor (η.map pre) s c us (fun i => (ps i).map pre) fun i => (fds i).map pre
  | .proj idx maj => .proj idx (maj.map pre)
  | .recr η k us ps u ms mins is maj =>
    .recr (η.map pre) k us (fun i => (ps i).map pre) u (fun k => (ms k).map pre)
      (fun g s c => (mins g s c).map pre) (fun i => (is i).map pre) (maj.map pre)
  | .quot η l α r => .quot (η.map pre) l (α.map pre) (r.map pre)
  | .quotMk η l α r a => .quotMk (η.map pre) l (α.map pre) (r.map pre) (a.map pre)
  | .quotLift η l₁ l₂ α r β f h a =>
    .quotLift (η.map pre) l₁ l₂ (α.map pre) (r.map pre) (β.map pre)
      (f.map pre) (h.map pre) (a.map pre)
  | .quotInd η l α r β f a =>
    .quotInd (η.map pre) l (α.map pre) (r.map pre) (β.map pre) (f.map pre) (a.map pre)
  | .app e₁ e₂ => .app (e₁.map pre) (e₂.map pre)
  | .lam dom body => .lam (dom.map pre) (body.map pre)
  | .forallE dom cod => .forallE (dom.map pre) (cod.map pre)
  | .letE type value body => .letE (type.map pre) (value.map pre) (body.map pre)

@[simp] def Expr.rename {m n : Nat} (ρ : Ren m n) : Expr ζ ℓ m → Expr ζ ℓ n
  | .var v => .var (ρ v)
  | .sort u => .sort u
  | .const η ls => .const η ls
  | .ind η s us ps is =>
    .ind η s us (fun i => (ps i).rename ρ) fun i => (is i).rename ρ
  | .ctor η s c us ps fds =>
    .ctor η s c us (fun i => (ps i).rename ρ) fun i => (fds i).rename ρ
  | .proj idx maj => .proj idx (maj.rename ρ)
  | .recr η k us ps u ms mins is maj =>
    .recr η k us (fun i => (ps i).rename ρ) u (fun k => (ms k).rename ρ)
      (fun g s c => (mins g s c).rename ρ) (fun i => (is i).rename ρ) (maj.rename ρ)
  | .quot η l α r => .quot η l (α.rename ρ) (r.rename ρ)
  | .quotMk η l α r a => .quotMk η l (α.rename ρ) (r.rename ρ) (a.rename ρ)
  | .quotLift η l₁ l₂ α r β f h a =>
    .quotLift η l₁ l₂ (α.rename ρ) (r.rename ρ) (β.rename ρ)
      (f.rename ρ) (h.rename ρ) (a.rename ρ)
  | .quotInd η l α r β f a =>
    .quotInd η l (α.rename ρ) (r.rename ρ) (β.rename ρ) (f.rename ρ) (a.rename ρ)
  | .app e₁ e₂ => .app (e₁.rename ρ) (e₂.rename ρ)
  | .lam dom body => .lam (dom.rename ρ) (body.rename ρ.lift)
  | .forallE dom cod => .forallE (dom.rename ρ) (cod.rename ρ.lift)
  | .letE type value body => .letE (type.rename ρ) (value.rename ρ) (body.rename ρ.lift)

@[simp] def Expr.instL (ls : Param ℓ → Level ℓ') {n : Nat} : Expr ζ ℓ n → Expr ζ ℓ' n
  | .var v => .var v
  | .sort u => .sort u{ls}
  | .const η us => .const η us{ls}
  | .ind η s us ps is =>
    .ind η s us{ls} (fun i => (ps i).instL ls) fun i => (is i).instL ls
  | .ctor η s c us ps fds =>
    .ctor η s c us{ls} (fun i => (ps i).instL ls) fun i => (fds i).instL ls
  | .proj idx maj => .proj idx (maj.instL ls)
  | .recr η k us ps u ms mins is maj =>
    .recr η k us{ls} (fun i => (ps i).instL ls) u{ls} (fun k => (ms k).instL ls)
      (fun g s c => (mins g s c).instL ls) (fun i => (is i).instL ls) (maj.instL ls)
  | .quot η l α r => .quot η l{ls} (α.instL ls) (r.instL ls)
  | .quotMk η l α r a => .quotMk η l{ls} (α.instL ls) (r.instL ls) (a.instL ls)
  | .quotLift η l₁ l₂ α r β f h a =>
    .quotLift η l₁{ls} l₂{ls} (α.instL ls) (r.instL ls) (β.instL ls)
      (f.instL ls) (h.instL ls) (a.instL ls)
  | .quotInd η l α r β f a =>
    .quotInd η l{ls} (α.instL ls) (r.instL ls) (β.instL ls) (f.instL ls) (a.instL ls)
  | .app e₁ e₂ => .app (e₁.instL ls) (e₂.instL ls)
  | .lam dom body => .lam (dom.instL ls) (body.instL ls)
  | .forallE dom cod => .forallE (dom.instL ls) (cod.instL ls)
  | .letE type value body => .letE (type.instL ls) (value.instL ls) (body.instL ls)

namespace Expr

def wkFrom (cut : Nat) (e : Expr ζ ℓ n) : Expr ζ ℓ (n + 1) :=
  e.rename (Ren.wkFrom cut)

def wk (e : Expr ζ ℓ n) : Expr ζ ℓ (n + 1) := e.wkFrom n

def wkN (e : Expr ζ ℓ n) : (k : Nat) → Expr ζ ℓ (n + k)
  | 0 => e
  | k + 1 => (e.wkN k).wk

def wkClosed (e : Expr ζ ℓ 0) : {n : Nat} → Expr ζ ℓ n
  | 0 => e
  | _ + 1 => e.wkClosed.wk

instance : InstLevel (Param ℓ → Level ℓ') (Expr ζ ℓ n) (Expr ζ ℓ' n) where
  inst ls e := e.instL ls

def boundVars (ambient count suffix : Nat) :
    Fin count → Expr ζ ℓ (ambient + count + suffix) :=
  fun i => .var ((Fin.natAdd ambient i).castAdd suffix)

end Expr

abbrev Subst (ζ : Sigs) (ℓ m n : Nat) : Type := Var m → Expr ζ ℓ n

namespace Subst

def id : Subst ζ ℓ n n := .var

def wk : Subst ζ ℓ n (n + 1) := fun v => .var v.castSucc

def wkN (k : Nat) : Subst ζ ℓ n (n + k) := fun v => .var (v.castAdd k)

def lift (σ : Subst ζ ℓ m n) : Subst ζ ℓ (m + 1) (n + 1) := fun v =>
  if h : v.val < m then (σ ⟨v.val, h⟩).wk else .var (Fin.last n)

def extend (σ : Subst ζ ℓ m n) (value : Expr ζ ℓ n) : Subst ζ ℓ (m + 1) n :=
  Fin.snoc σ value

def liftN (σ : Subst ζ ℓ m n) : (k : Nat) → Subst ζ ℓ (m + k) (n + k)
  | 0 => σ
  | k + 1 => (σ.liftN k).lift

abbrev map (pre : Sigs.Prefix ζ₁ ζ₂) (σ : Subst ζ₁ ℓ m n) :
    Subst ζ₂ ℓ m n := fun v => (σ v).map pre

end Subst

@[simp] def Expr.subst {n m : Nat} (σ : Subst ζ ℓ m n) : Expr ζ ℓ m → Expr ζ ℓ n
  | .var v => σ v
  | .sort u => .sort u
  | .const η ls => .const η ls
  | .ind η s us ps is =>
    .ind η s us (fun i => (ps i).subst σ) fun i => (is i).subst σ
  | .ctor η s c us ps fds =>
    .ctor η s c us (fun i => (ps i).subst σ) fun i => (fds i).subst σ
  | .proj idx maj => .proj idx (maj.subst σ)
  | .recr η k us ps u ms mins is maj =>
    .recr η k us (fun i => (ps i).subst σ) u (fun k => (ms k).subst σ)
      (fun g s c => (mins g s c).subst σ) (fun i => (is i).subst σ) (maj.subst σ)
  | .quot η l α r => .quot η l (α.subst σ) (r.subst σ)
  | .quotMk η l α r a =>
    .quotMk η l (α.subst σ) (r.subst σ) (a.subst σ)
  | .quotLift η l₁ l₂ α r β f h a =>
    .quotLift η l₁ l₂ (α.subst σ) (r.subst σ) (β.subst σ)
      (f.subst σ) (h.subst σ) (a.subst σ)
  | .quotInd η l α r β f a =>
    .quotInd η l (α.subst σ) (r.subst σ) (β.subst σ)
      (f.subst σ) (a.subst σ)
  | .app e₁ e₂ => .app (e₁.subst σ) (e₂.subst σ)
  | .lam dom body => .lam (dom.subst σ) (body.subst σ.lift)
  | .forallE dom cod => .forallE (dom.subst σ) (cod.subst σ.lift)
  | .letE type value body =>
      .letE (type.subst σ) (value.subst σ) (body.subst σ.lift)

def Expr.inst (e' : Expr ζ ℓ (n + 1)) (value : Expr ζ ℓ n) : Expr ζ ℓ n :=
  e'.subst (Subst.id.extend value)

@[simp, reducible] def Subst.comp (σ₁ : Subst ζ ℓ m n) (σ₂ : Subst ζ ℓ n p) : Subst ζ ℓ m p :=
  fun v => (σ₁ v).subst σ₂

end Metalean

namespace Metalean.Quot

open Relation

variable {ζ : Sigs} {ℓ n : Nat}

abbrev relType (α : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .forallE α (.forallE α.wk .prop)

abbrev eqApp (ηeq : Head ζ (.inductive Eq.sig)) (l : Level ℓ)
    (α e₁ e₂ : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηeq 0 ![l] ![α, e₁] ![e₂]

abbrev compatType (ηeq : Head ζ (.inductive Eq.sig)) (l : Level ℓ)
    (α r β f : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .forallE α
    (.forallE α.wk
      (.forallE
        (.appList r.wk.wk [.var (Fin.last n).castSucc, .var (Fin.last (n + 1))])
        (eqApp ηeq l β.wk.wk.wk
          (.app f.wk.wk.wk (.var (Fin.last n).castSucc.castSucc))
          (.app f.wk.wk.wk (.var (Fin.last (n + 1)).castSucc)))))

abbrev motiveType (η : Head ζ .init_quot) (l : Level ℓ) (α r : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .forallE (.quot η l α r) .prop

abbrev minorQuotMk (η : Head ζ .init_quot) (l : Level ℓ) (α r : Expr ζ ℓ n) : Expr ζ ℓ (n + 1) :=
  .quotMk η l α.wk r.wk (.var (Fin.last n))

abbrev minorType (η : Head ζ .init_quot) (l : Level ℓ)
    (α r β : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .forallE α (.app β.wk (minorQuotMk η l α r))

end Metalean.Quot

section

universe u v

inductive Tele (T : Nat → Type u) : Nat → Nat → Type u
  | nil {a} : Tele T a a
  | snoc {a b} : Tele T a b → T b → Tele T a (b + 1)

syntax "#t[" term,* "]" : term

macro_rules
  | `(#t[$elements,*]) => do
    let mut result ← `(Tele.nil)
    for element in elements.getElems do
      result ← `(($result).snoc $element)
    pure result

namespace Tele

variable {T : Nat → Type u} {S : Nat → Type v}

def map {a b} (f : {d : Nat} → Tele T a d → T d → S d) : Tele T a b → Tele S a b
  | nil => nil
  | snoc Δ A => snoc (map f Δ) (f Δ A)

def foldr {a b} (f : {d : Nat} → T d → S (d + 1) → S d) (s : S b) : Tele T a b → S a
  | nil => s
  | snoc Δ A => foldr f (f A s) Δ

def append {a b c} (Γ : Tele T a b) : Tele T b c → Tele T a c
  | nil => Γ
  | snoc Δ A => snoc (append Γ Δ) A

variable {a} (P : {b : Nat} → Tele T a b → T b → Prop) in
inductive Forall : {b : Nat} → Tele T a b → Prop
  | nil : Forall nil
  | snoc {b} {Δ : Tele T a b} {A : T b} : Forall Δ → P Δ A → Forall (snoc Δ A)

end Tele

end

namespace Metalean.Expr

variable {ζ : Sigs} {ℓ n k : Nat}

def apps {k} (η : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n) : Expr ζ ℓ n :=
  Fin.foldl k (fun η i => .app η (args i)) η

end Metalean.Expr

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m p a b k : Nat}

abbrev Ctx (ζ : Sigs) (ℓ : Nat) := Tele (Expr ζ ℓ)

@[reducible] instance {a b c : Nat} :
    HAppend (Ctx ζ ℓ a b) (Ctx ζ ℓ b c) (Ctx ζ ℓ a c) :=
  ⟨Tele.append⟩

namespace Ctx

def get {n : Nat} (v : Var n) : Ctx ζ ℓ 0 n → Expr ζ ℓ n
  | .nil => nomatch v
  | .snoc (b := m) Γ t =>
    if h : v.val = m then t.wk else (Ctx.get (v.castLT (by omega)) Γ).wk

def substN (σ : Subst ζ ℓ m n) : (k : Nat) →
    Ctx ζ ℓ m (m + k) → Ctx ζ ℓ n (n + k)
  | 0, _ => .nil
  | k + 1, .snoc Γ t => .snoc (Ctx.substN σ k Γ) (t.subst (σ.liftN k))

abbrev nil : Ctx ζ ℓ a a := #t[]

abbrev snoc : Ctx ζ ℓ a b → Expr ζ ℓ b → Ctx ζ ℓ a (b + 1) :=
  Tele.snoc

@[reducible] def map (pre : Sigs.Prefix ζ₁ ζ₂) (Γ : Ctx ζ₁ ℓ a b) : Ctx ζ₂ ℓ a b :=
  Tele.map (fun _ e => e.map pre) Γ

def instL (ls : Param ℓ → Level ℓ') : Ctx ζ ℓ a b → Ctx ζ ℓ' a b :=
  Tele.map fun _ e => e{ls}

instance : InstLevel (Param ℓ → Level ℓ') (Ctx ζ ℓ a b) (Ctx ζ ℓ' a b) := ⟨instL⟩

def proj : {k : Nat} → (f : Fin k) → Ctx ζ ℓ a (a + k) → Expr ζ ℓ (a + f)
  | 0, f, _ => nomatch f
  | k + 1, f, .snoc Γ t =>
      if h : f.val = k then cast (proof_omitted) t
      else Γ.proj (f.castLT (by omega))

abbrev pi : Expr ζ ℓ n → Ctx ζ ℓ a n → Expr ζ ℓ a := Tele.foldr Expr.forallE

abbrev lam : Expr ζ ℓ n → Ctx ζ ℓ a n → Expr ζ ℓ a := Tele.foldr Expr.lam

def entry {m : Nat} : Ctx ζ ℓ b m → b ≤ p → p < m → Expr ζ ℓ p
  | .nil => by omega
  | .snoc (b := c) Δ t => fun hb hp =>
      if h : p = c then h.symm ▸ t else Δ.entry hb (by omega)

@[simp] def ofEntries : {k : Nat} → ((i : Fin k) → Expr ζ ℓ (n + i.val)) → Ctx ζ ℓ n (n + k)
  | 0 => fun _ => .nil
  | k + 1 => fun ts =>
    (ofEntries fun i => ts i.castSucc).snoc (ts (Fin.last k))

abbrev ofTypes (types : Fin k → Expr ζ ℓ n) : Ctx ζ ℓ n (n + k) :=
  ofEntries fun i => (types i).wkN i.val

end Metalean.Ctx

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m k : Nat} {ι : IndSig}

/-- How a field recurses: it is a function to a type of class `k` at indices `is`, or it is not recursive. -/
inductive Form (ζ : Sigs) (ℓ : Nat) {K : Type} (α : K → Nat) : Nat → Type
  | const {n : Nat} : Form ζ ℓ α n
  | pi {n : Nat} (A : Expr ζ ℓ n) (φ : Form ζ ℓ α (n + 1)) : Form ζ ℓ α n
  | recur {n : Nat} (k : K) (is : Subst ζ ℓ (α k) n) : Form ζ ℓ α n

namespace Form

variable {K : Type} {α : K → Nat}

def map (pre : Sigs.Prefix ζ₁ ζ₂) {n : Nat} : Form ζ₁ ℓ α n → Form ζ₂ ℓ α n
  | .const => .const
  | .pi A φ => .pi (A.map pre) (φ.map pre)
  | .recur k is => .recur k (is.map pre)

def instL (ls : Param ℓ → Level ℓ') {n : Nat} : Form ζ ℓ α n → Form ζ ℓ' α n
  | .const => .const
  | .pi A φ => .pi A{ls} (φ.instL ls)
  | .recur k is => .recur k is{ls}

instance : InstLevel (Param ℓ → Level ℓ') (Form ζ ℓ α n) (Form ζ ℓ' α n) := ⟨fun ls φ => φ.instL ls⟩

def subst {n m : Nat} (σ : Subst ζ ℓ n m) : Form ζ ℓ α n → Form ζ ℓ α m
  | .const => .const
  | .pi A φ => .pi (A.subst σ) (φ.subst σ.lift)
  | .recur k is => .recur k (is.comp σ)

end Form

/-- Mutual types over a context. In their constructors the variables `n, …, n + nsorts - 1` are the types. -/
structure Group (ζ : Sigs) (ℓ n : Nat) (G : GSig) where
  indices (s : Fin G.nsorts) : Ctx ζ ℓ n (n + G.nindices s)
  level : Level ℓ
  fieldLevel (s : Fin G.nsorts) (c : Fin (G.nctors s)) : Fin (G.nfields s c) → Level ℓ
  type (s : Fin G.nsorts) (c : Fin (G.nctors s)) (f : Fin (G.nfields s c)) :
    Expr ζ ℓ (n + G.nsorts + f.val)
  target (s : Fin G.nsorts) (c : Fin (G.nctors s)) : Subst ζ ℓ (G.nindices s) (n + G.nsorts + G.nfields s c)

structure IndArgs (ζ : Sigs) (ℓ n : Nat) (ι : IndSig) where
  head : Head ζ (.inductive ι)
  levels : Fin ι.nlevels → Level ℓ
  params : Subst ζ ℓ ι.nparams n

/-- `inst`: the container instances through which the block is nested. `forms`: how the fields recurse, those of the instances included. -/
structure Inductive (ζ : Sigs) (ι : IndSig) where
  params : Ctx ζ ι.nlevels 0 ι.nparams
  types : Group ζ ι.nlevels ι.nparams ι.types
  inst (g : Fin ι.ninsts) : IndArgs ζ ι.nlevels (ι.nparams + ι.nsorts) (ι.insts g)
  forms (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) :
    (f : Fin ((ι.sigOf g).nfields s c)) → Form ζ ι.nlevels ι.ar (ι.nparams + f.val)

namespace Group

variable {G : GSig}

def map (pre : Sigs.Prefix ζ₁ ζ₂) (S : Group ζ₁ ℓ n G) : Group ζ₂ ℓ n G where
  indices s := (S.indices s).map pre
  level := S.level
  fieldLevel := S.fieldLevel
  type s c f := (S.type s c f).map pre
  target s c := (S.target s c).map pre

def fams (S : Group ζ ℓ n G) : Ctx ζ ℓ n (n + G.nsorts) :=
  Ctx.ofTypes fun s => (S.indices s).pi (.sort S.level)

def tele (S : Group ζ ℓ n G) (s : Fin G.nsorts) (c : Fin (G.nctors s)) (count : Nat)
    (h : count ≤ G.nfields s c) : Ctx ζ ℓ (n + G.nsorts) (n + G.nsorts + count) :=
  Ctx.ofEntries fun f : Fin count => S.type s c (f.castLE h)

def inst (S : Group ζ ℓ m G) (ls : Param ℓ → Level ℓ') (σ : Subst ζ ℓ' m n) : Group ζ ℓ' n G where
  indices s := (S.indices s){ls}.substN σ _
  level := S.level{ls}
  fieldLevel s c := (S.fieldLevel s c){ls}
  type s c f := (S.type s c f){ls}.subst ((σ.liftN G.nsorts).liftN f.val)
  target s c := Subst.comp (S.target s c){ls} ((σ.liftN G.nsorts).liftN _)

end Group

namespace IndArgs

abbrev subst (σ : Subst ζ ℓ n m) (a : IndArgs ζ ℓ n ι) : IndArgs ζ ℓ m ι where
  head := a.head
  levels := a.levels
  params := a.params.comp σ

def map (pre : Sigs.Prefix ζ₁ ζ₂) (a : IndArgs ζ₁ ℓ n ι) : IndArgs ζ₂ ℓ n ι where
  head := a.head.map pre
  levels := a.levels
  params := a.params.map pre

def instL (ls : Param ℓ → Level ℓ') (a : IndArgs ζ ℓ n ι) : IndArgs ζ ℓ' n ι where
  head := a.head
  levels := a.levels{ls}
  params := a.params{ls}

instance : InstLevel (Param ℓ → Level ℓ') (IndArgs ζ ℓ n ι) (IndArgs ζ ℓ' n ι) := ⟨instL⟩

def ind (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (is : Subst ζ ℓ (ι.nindices s) n) : Expr ζ ℓ n :=
  .ind a.head s a.levels a.params is

def ctor (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (fs : Subst ζ ℓ (ι.nfields s c) n) : Expr ζ ℓ n :=
  .ctor a.head s c a.levels a.params fs

end IndArgs

namespace Inductive

def map (pre : Sigs.Prefix ζ₁ ζ₂) (I : Inductive ζ₁ ι) : Inductive ζ₂ ι where
  params := I.params.map pre
  types := I.types.map pre
  inst g := (I.inst g).map pre
  forms g s c f := (I.forms g s c f).map pre

abbrev level (I : Inductive ζ ι) : Level ι.nlevels := I.types.level

abbrev indices (I : Inductive ζ ι) (s : Fin ι.nsorts) : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.nindices s) :=
  I.types.indices s

variable (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level ℓ) (s : Fin ι.nsorts) (ps : Subst ζ ℓ ι.nparams n) (is : Subst ζ ℓ (ι.nindices s) n)

def paramType (f : Fin ι.nparams) : Expr ζ ℓ n :=
  (I.params.entry (Nat.zero_le f.val) f.isLt){ls}.subst
    fun previous : Fin f.val => ps (previous.castLE (by omega))

def indexType (f : Fin (ι.nindices s)) : Expr ζ ℓ n :=
  ((I.indices s).proj f){ls}.subst
    (Fin.append ps fun previous => is (previous.castLE f.isLt.le))

def indexTele : Ctx ζ ℓ n (n + ι.nindices s) :=
  (I.indices s){ls}.substN ps (ι.nindices s)

def LevelOK (l : Level ι.nlevels) : Prop := I.level = .zero ∨ l ≤ I.level

end Metalean.Inductive

namespace Metalean.Eq

variable {ζ : Sigs}

@[reducible] def block : Inductive ζ sig where
  params := #t[.sort (.param ⟨0, by decide⟩), .var 0]
  types := {
    indices _ := #t[.var 0]
    level := .zero
    fieldLevel _ _ := nofun
    type _ _ := nofun
    target _ _ _ := .var 1 }
  inst := nofun
  forms
    | none => fun _ _ => nofun
    | some g => g.elim0

end Metalean.Eq

namespace Metalean

variable {ζ : Sigs} {sig : Sig}

theorem Sigs.At.last {sig₁ : Sig} {p : Nat} (h : At sig (ζ.snoc sig₁) p) (hp : p = ζ.length) : sig₁ = sig := proof_omitted

theorem Sigs.At.init {sig₁ : Sig} {p : Nat} (h : At sig (ζ.snoc sig₁) p) (hp : p ≠ ζ.length) : At sig ζ p := proof_omitted

namespace Sigs

def lookup (p : Nat) : (ζ : Sigs) → Option (Σ sig : Sig, Head ζ sig)
  | .nil => none
  | .snoc ζ sig =>
    if p = ζ.length then some ⟨sig, .here⟩
    else (ζ.lookup p).map fun ⟨sig', η⟩ => ⟨sig', .there η⟩

end Metalean.Sigs

namespace Metalean

inductive Entry (ζ : Sigs) : Sig → Type
  | axiom {ℓ : Nat} (t : Expr ζ ℓ 0) : Entry ζ (.const .axiom ℓ)
  | opaque {ℓ : Nat} (t : Expr ζ ℓ 0) : Entry ζ (.const .opaque ℓ)
  | def {ℓ : Nat} (t e : Expr ζ ℓ 0) : Entry ζ (.const .def ℓ)
  | inductive {ι : IndSig} (I : Inductive ζ ι) : Entry ζ (.inductive ι)
  /-- `legacy`: `Quot.{u}` is in `Sort u`, as before Lean 4.38, and not in `Sort (max 1 u)`. -/
  | quot (η : Head ζ (.inductive Eq.sig)) (legacy : Bool) : Entry ζ .init_quot

variable {sig : Sig} {ζ ζ₁ ζ₂ : Sigs} {nlevels : Nat} {ι : IndSig} {kind : ConstKind}

namespace Entry

def map (pre : Sigs.Prefix ζ₁ ζ₂) : Entry ζ₁ sig → Entry ζ₂ sig
  | .axiom t => .axiom (t.map pre)
  | .opaque t => .opaque (t.map pre)
  | .def t e => .def (t.map pre) (e.map pre)
  | .inductive I => .inductive (I.map pre)
  | .quot η legacy => .quot (η.map pre) legacy

def constType : Entry ζ (.const kind nlevels) → Expr ζ nlevels 0
  | .axiom t | .opaque t | .def t _ => t

def defValue : Entry ζ (.const .def nlevels) → Expr ζ nlevels 0
  | .def _ e => e

def block : Entry ζ (.inductive ι) → Inductive ζ ι
  | .inductive I => I

def eqHead : Entry ζ .init_quot → Head ζ (.inductive Eq.sig)
  | .quot η _ => η

def quotLevel {ℓ : Nat} : Entry ζ .init_quot → Level ℓ → Level ℓ
  | .quot _ legacy, l => if legacy then l else .max .one l

end Entry

inductive Env : Sigs → Type
  | nil : Env .nil
  | snoc {sig : Sig} {ζ : Sigs} (E : Env ζ) (entry : Entry ζ sig) : Env (ζ.snoc sig)

namespace Env

def size (_ : Env ζ) : Nat := ζ.length

variable {E : Env ζ}

def get {sig : Sig} : {ζ : Sigs} → Env ζ → Head ζ sig → Entry ζ sig
  | _, .nil, η => nomatch η.valid
  | .snoc ζ _, .snoc E entry, η =>
    if h : η.position = ζ.length then (η.valid.last h ▸ entry).map (.step .refl)
    else (E.get ⟨η.position, η.valid.init h⟩).map (.step .refl)

end Metalean.Env

namespace Metalean

variable {ζ ζ₁ : Sigs} {ℓ n m k : Nat} {ι : IndSig}

abbrev Recs (ζ : Sigs) (ℓ : Nat) {K : Type} (α : K → Nat) (n : Nat) :=
  {m : Nat} → Subst ζ ℓ n m → (k : K) → Subst ζ ℓ (α k) m → Expr ζ ℓ m → Expr ζ ℓ m

namespace Form

variable {K : Type} {α : K → Nat}

def ihType {n : Nat} (C : K → Expr ζ ℓ n) : Form ζ ℓ α n → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .const, _ => none
  | .pi A φ, x => (φ.ihType (fun k => (C k).wk) (.app x.wk (.var (Fin.last _)))).map (.forallE A)
  | .recur k is, x => some (.app ((C k).apps is) x)

def ihTerm {n : Nat} (r : Recs ζ ℓ α n) : Form ζ ℓ α n → Expr ζ ℓ n → Option (Expr ζ ℓ n)
  | .const, _ => none
  | .pi A φ, x =>
    (φ.ihTerm (fun σ => r (Subst.wk.comp σ)) (.app x.wk (.var (Fin.last _)))).map (.lam A)
  | .recur k is, x => some (r Subst.id k is x)

end Form

def Expr.arrows (As : List (Expr ζ ℓ n)) (B : Expr ζ ℓ n) : Expr ζ ℓ n :=
  As.foldr (fun A B => .forallE A B.wk) B

namespace IndArgs

variable (E : Env ζ) (a : IndArgs ζ ℓ n ι)

abbrev block : Inductive ζ ι := (E.get a.head).block

def former (s : Fin ι.nsorts) : Expr ζ ℓ n :=
  ((a.block E).indexTele a.levels s a.params).lam
    ((a.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0))

def base : Subst ζ ℓ (ι.nparams + ι.nsorts) n := Fin.append a.params (a.former E)

def grp : (g : ι.Grp) → IndArgs ζ ℓ n (ι.sigOf g)
  | none => a
  | some g => ((a.block E).inst g){a.levels}.subst (a.base E)

variable (s : Fin ι.nsorts) (c : Fin (ι.nctors s))

def fieldTele : Ctx ζ ℓ n (n + ι.nfields s c) :=
  Ctx.ofEntries fun f => ((a.block E).types.type s c f){a.levels}.subst ((a.base E).liftN f.val)

variable (fs : Subst ζ ℓ (ι.nfields s c) n)

def fieldType (f : Fin (ι.nfields s c)) : Expr ζ ℓ n :=
  ((a.block E).types.type s c f){a.levels}.subst
    (Fin.append (a.base E) fun j => fs (j.castLE f.isLt.le))

def target (i : Fin (ι.nindices s)) : Expr ζ ℓ n :=
  ((a.block E).types.target s c i){a.levels}.subst (Fin.append (a.base E) fs)

end IndArgs

abbrev Inductive.motiveResult (motive : Expr ζ ℓ n) (is : Fin k → Expr ζ ℓ n) (maj : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  (motive.apps is).app maj

structure Eliminator (ζ : Sigs) (ℓ n : Nat) (ι : IndSig) where
  args : IndArgs ζ ℓ n ι
  level : Level ℓ
  motive : ι.Cls → Expr ζ ℓ n
  minor (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) : Expr ζ ℓ n

namespace Eliminator

abbrev subst (σ : Subst ζ ℓ n m) (F : Eliminator ζ ℓ n ι) : Eliminator ζ ℓ m ι where
  args := F.args.subst σ
  level := F.level
  motive k := (F.motive k).subst σ
  minor g s c := (F.minor g s c).subst σ

def apply (F : Eliminator ζ ℓ n ι) (k : ι.Cls) (is : Subst ζ ℓ (ι.ar k) n) (x : Expr ζ ℓ n) :
    Expr ζ ℓ n :=
  .recr F.args.head k F.args.levels F.args.params F.level F.motive F.minor is x

variable (E : Env ζ) (F : Eliminator ζ ℓ n ι)

def motiveType (k : ι.Cls) : Expr ζ ℓ n :=
  let a := F.args.grp E k.1
  (((a.block E).indexTele a.levels k.2 a.params).snoc
    ((a.subst (Subst.wkN _)).ind k.2 (Expr.boundVars n _ 0))).pi (.sort F.level)

variable (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) (fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n)

def form (f : Fin ((ι.sigOf g).nfields s c)) : Form ζ ℓ ι.ar n :=
  ((F.args.block E).forms g s c f){F.args.levels}.subst
    (Fin.append F.args.params fun j => fs (j.castLE f.isLt.le))

def ihTypes : List (Expr ζ ℓ n) :=
  (List.finRange _).filterMap fun f => (F.form E g s c fs f).ihType F.motive (fs f)

def ihTerms : List (Expr ζ ℓ n) :=
  (List.finRange _).filterMap fun f =>
    (F.form E g s c fs f).ihTerm (fun σ => (F.subst σ).apply) (fs f)

def iotaType : Expr ζ ℓ n :=
  Inductive.motiveResult (F.motive ⟨g, s⟩) ((F.args.grp E g).target E s c fs)
    ((F.args.grp E g).ctor s c fs)

def iotaLhs : Expr ζ ℓ n :=
  F.apply ⟨g, s⟩ ((F.args.grp E g).target E s c fs) ((F.args.grp E g).ctor s c fs)

def iotaRhs : Expr ζ ℓ n :=
  ((F.minor g s c).apps fs).appList (F.ihTerms E g s c fs)

def minorType : Expr ζ ℓ n :=
  let G := F.subst (Subst.wkN ((ι.sigOf g).nfields s c))
  let fs := Expr.boundVars n ((ι.sigOf g).nfields s c) 0
  ((F.args.grp E g).fieldTele E s c).pi (.arrows (G.ihTypes E g s c fs) (G.iotaType E g s c fs))

end Metalean.Eliminator

namespace Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

def Expr.Only (P : Var n → Prop) (e : Expr ζ ℓ n) : Prop :=
  ∃ (m : Nat) (ρ : Ren m n) (e₀ : Expr ζ ℓ m), e = e₀.rename ρ ∧ ∀ v, P (ρ v)

namespace Inductive

variable (I : Inductive ζ ι)

def LargeElim : Prop :=
  ι.elim = true ∧ (.one ≤ I.level ∨ ι.ninsts = 0 ∧ ι.nsorts = 1 ∧ (∀ s, ∀ c₁ c₂ : Fin (ι.nctors s), c₁ = c₂) ∧
    ∀ s c f, I.types.fieldLevel s c f ≤ I.level ∨
      ∃ i, I.types.target s c i = .var (f.natAdd (ι.nparams + ι.nsorts)))

def RecAllowed (l : Level ℓ) : Prop := I.LargeElim ∨ l = .zero

/-- Field `f` can be projected at the levels `ls`: if the block is a proposition, then the fields up to `f` are proofs there. -/
def ProjAllowed (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.nfields s c))
    (ls : Fin ι.nlevels → Level ℓ) : Prop :=
  I.level = .zero → ∀ g ≤ f, (I.types.fieldLevel s c g){ls} = .zero

end Metalean.Inductive

namespace Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}

structure Projectible (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop where
  ctor_unique : ∀ d, d = c
  no_indices : Fin (ι.nindices s) → False
  allowed : ι.proj s

structure IsStructure (ι : IndSig) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Prop
    extends Projectible ι s c where
  eta : ι.eta s

namespace Projectible

variable (h : Projectible ι s c)

def indices {α : Sort _} : Fin (ι.nindices s) → α :=
  fun i => (h.no_indices i).elim

end Projectible

namespace IndArgs

variable (a : IndArgs ζ ℓ n ι)

def projType (E : Env ζ) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (maj : Expr ζ ℓ n)
    (f : Fin (ι.nfields s c)) : Expr ζ ℓ n :=
  a.fieldType E s c (fun j => .proj j.val maj) f

def rebuild (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (maj : Expr ζ ℓ n) : Expr ζ ℓ n :=
  a.ctor s c fun f => .proj f.val maj

end Metalean.IndArgs

namespace Metalean

variable {ζ : Sigs}

set_option hygiene false in
notation:65 E "[" Γ "]" " ⊢ " e₁:51 " ≡ " e₂:51 " : " t:lead => Defeq E Γ e₁ e₂ t

set_option hygiene false in
notation:65 E "[" Γ "]" " ⊢ " e:51 " : " t:lead => Defeq E Γ e e t

judgement Defeq (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ Γ.get v : .sort l
  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {v : Var n} {l}
  E[Γ] ⊢ .var v : Γ.get v

  E[Γ] ⊢ e₁ ≡ e₂ : t
  ──────────────────── symm {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}
  E[Γ] ⊢ e₂ ≡ e₁ : t

  E[Γ] ⊢ e₁ ≡ e₂ : t
  E[Γ] ⊢ e₂ ≡ e₃ : t
  ──────────────────── trans {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ e₃ t}
  E[Γ] ⊢ e₁ ≡ e₃ : t

  ──────────────────── sortDF {n} {Γ : Ctx ζ ℓ 0 n} {l}
  E[Γ] ⊢ .sort l : .sort (.succ l)

  E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort l
  ──────────────────── constDF {n nlevels kind} {Γ : Ctx ζ ℓ 0 n}
    {η : Head ζ (.const kind nlevels)} {ls l}
  E[Γ] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i
  ──────────────────── indDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s is₁ is₂}
  E[Γ] ⊢ a₁.ind s is₁ ≡ a₂.ind s is₂ : .sort (a₁.block E).level{a₁.levels}

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  ∀ f, E[Γ] ⊢ fs₁ f ≡ fs₂ f : a₁.fieldType E s c fs₁ f
  ∀ f, E[Γ] ⊢ a₁.fieldType E s c fs₁ f ≡ a₂.fieldType E s c fs₂ f :
    .sort ((a₁.block E).types.fieldLevel s c f){a₁.levels}
  E[Γ] ⊢ a₁.ind s (a₁.target E s c fs₁) ≡ a₂.ind s (a₂.target E s c fs₂) :
    .sort (a₁.block E).level{a₁.levels}
  ──────────────────── ctorDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c fs₁ fs₂}
  E[Γ] ⊢ a₁.ctor s c fs₁ ≡ a₂.ctor s c fs₂ : a₁.ind s (a₁.target E s c fs₁)

  (a₁.block E).ProjAllowed s c f a₁.levels
  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices
  E[Γ] ⊢ a₁.projType E s c maj₁ f ≡ a₂.projType E s c maj₂ f :
    .sort ((a₁.block E).types.fieldLevel s c f){a₁.levels}
  ──────────────────── projDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c f maj₁ maj₂} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (Fin.val f) maj₁ ≡ .proj (Fin.val f) maj₂ : a₁.projType E s c maj₁ f

  (a.block E).ProjAllowed s c f a.levels
  ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p
  ∀ j, E[Γ] ⊢ fs j : a.fieldType E s c fs j
  E[Γ] ⊢ a.projType E s c (a.ctor s c fs) f : .sort ((a.block E).types.fieldLevel s c f){a.levels}
  E[Γ] ⊢ .proj (Fin.val f) (a.ctor s c fs) : a.projType E s c (a.ctor s c fs) f
  E[Γ] ⊢ fs f : a.projType E s c (a.ctor s c fs) f
  ──────────────────── projCtor {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a : IndArgs ζ ℓ n ι} {s c f fs} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (Fin.val f) (a.ctor s c fs) ≡ fs f : a.projType E s c (a.ctor s c fs) f

  F₁.args.head = F₂.args.head
  F₁.args.levels = F₂.args.levels
  ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
    (F₁.args.block E).paramType F₁.args.levels F₁.args.params p
  F₁.level = F₂.level
  (F₁.args.block E).RecAllowed F₁.level
  ∀ k, E[Γ] ⊢ F₁.motive k ≡ F₂.motive k : F₁.motiveType E k
  ∀ g s c, E[Γ] ⊢ F₁.minor g s c ≡ F₂.minor g s c : F₁.minorType E g s c
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : ((F₁.args.grp E k.1).block E).indexType
    (F₁.args.grp E k.1).levels k.2 (F₁.args.grp E k.1).params is₁ i
  E[Γ] ⊢ maj₁ ≡ maj₂ : (F₁.args.grp E k.1).ind k.2 is₁
  E[Γ] ⊢ Inductive.motiveResult (F₁.motive k) is₁ maj₁ ≡
    Inductive.motiveResult (F₂.motive k) is₂ maj₂ : .sort F₁.level
  ──────────────────── recrDF {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F₁ F₂ : Eliminator ζ ℓ n ι} {k is₁ is₂ maj₁ maj₂}
  E[Γ] ⊢ F₁.apply k is₁ maj₁ ≡ F₂.apply k is₂ maj₂ :
    Inductive.motiveResult (F₁.motive k) is₁ maj₁

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE t t'
  E[Γ] ⊢ a₁ ≡ a₂ : t
  E[Γ] ⊢ t'.inst a₁ ≡ t'.inst a₂ : .sort l₂
  ──────────────────── appDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ f₁ f₂ a₁ a₂ t t'}
  E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : t'.inst a₁

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁
  E[Γ.snoc t₁] ⊢ t' : .sort l₂
  E[Γ.snoc t₂] ⊢ t' : .sort l₂
  E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t'
  E[Γ.snoc t₂] ⊢ e₁' ≡ e₂' : t'
  ──────────────────── lamDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ e₁' e₂' t'}
  E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t'

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁
  E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂
  E[Γ.snoc t₂] ⊢ t₁' ≡ t₂' : .sort l₂
  ──────────────────── forallEDF {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ t₁' t₂'}
  E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂)

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l
  E[Γ] ⊢ e₁ ≡ e₂ : t₁
  ──────────────────── defeqDF {n} {Γ : Ctx ζ ℓ 0 n} {l e₁ e₂ t₁ t₂}
  E[Γ] ⊢ e₁ ≡ e₂ : t₂

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ.snoc t] ⊢ e' : t'
  E[Γ] ⊢ e : t
  E[Γ] ⊢ t'.inst e : .sort l₂
  E[Γ] ⊢ e'.inst e : t'.inst e
  ──────────────────── beta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ e t e' t'}
  E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e

  E[Γ] ⊢ t : .sort l₁
  E[Γ] ⊢ v : t
  E[Γ] ⊢ r : .sort l₂
  E[Γ] ⊢ e'.inst v : r
  ──────────────────── zeta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t v r e'}
  E[Γ] ⊢ .letE t v e' ≡ e'.inst v : r

  E[Γ] ⊢ t : .sort l₁
  E[Γ.snoc t] ⊢ t' : .sort l₂
  E[Γ.snoc t] ⊢ t.wk : .sort l₁
  E[Γ.snoc t] ⊢ e.wk : .forallE t.wk (t'.wkFrom n)
  E[Γ] ⊢ e : .forallE t t'
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ e t t'}
  E[Γ] ⊢ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t'

  ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p
  E[Γ] ⊢ maj : a.ind s is
  E[Γ] ⊢ a.rebuild s c maj : a.ind s is
  ──────────────────── etaStruct {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a : IndArgs ζ ℓ n ι} {s c is maj} (h : IsStructure ι s c)
  E[Γ] ⊢ a.rebuild s c maj ≡ maj : a.ind s is

  E[Γ] ⊢ p : .prop
  E[Γ] ⊢ h₁ : p
  E[Γ] ⊢ h₂ : p
  ──────────────────── proofIrrel {n} {Γ : Ctx ζ ℓ 0 n} {p h₁ h₂}
  E[Γ] ⊢ h₁ ≡ h₂ : p

  (F.args.block E).LargeElim
  ∀ p, E[Γ] ⊢ F.args.params p : (F.args.block E).paramType F.args.levels F.args.params p
  ∀ k, E[Γ] ⊢ F.motive k : F.motiveType E k
  ∀ g s c, E[Γ] ⊢ F.minor g s c : F.minorType E g s c
  ∀ f, E[Γ] ⊢ fs f : (F.args.grp E g).fieldType E s c fs f
  E[Γ] ⊢ F.iotaType E g s c fs : .sort F.level
  E[Γ] ⊢ F.iotaLhs E g s c fs : F.iotaType E g s c fs
  E[Γ] ⊢ F.iotaRhs E g s c fs : F.iotaType E g s c fs
  ──────────────────── iota {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {F : Eliminator ζ ℓ n ι} {g s c fs}
  E[Γ] ⊢ F.iotaLhs E g s c fs ≡ F.iotaRhs E g s c fs : F.iotaType E g s c fs

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  ──────────────────── quotDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l α₁ α₂ r₁ r₂}
  E[Γ] ⊢ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort ((E.get η).quotLevel l)

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ a₁ ≡ a₂ : α₁
  ──────────────────── quotMkDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ a₁ a₂}
  E[Γ] ⊢ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk
  E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁
  ──────────────────── quotLiftDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂}
  E[Γ] ⊢ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
    .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁
  E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁
  E[Γ] ⊢ .app β₁ a₁ ≡ .app β₂ a₂ : .prop
  ──────────────────── quotIndDF {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂}
  E[Γ] ⊢ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

  E[Γ] ⊢ α : .sort l₁
  E[Γ] ⊢ r : Quot.relType α
  E[Γ] ⊢ β : .sort l₂
  E[Γ] ⊢ f : .forallE α β.wk
  E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f
  E[Γ] ⊢ a : α
  E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) : β
  E[Γ] ⊢ .app f a : β
  ──────────────────── quotIota {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α r β f h a}
  E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β

  E[Γ] ⊢ (E.get η).constType{ls}.wkClosed : .sort u
  E[Γ] ⊢ (E.get η).defValue{ls}.wkClosed :
    (E.get η).constType{ls}.wkClosed
  ──────────────────── delta {n nlevels : Nat} {Γ : Ctx ζ ℓ 0 n}
    {η : Head ζ (.const .def nlevels)} {ls u}
  E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed :
    (E.get η).constType{ls}.wkClosed

section

variable {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}

@[implicit_reducible] def IsType (E : Env ζ) {ℓ n : Nat}
    (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) : Prop :=
  ∃ u, E[Γ] ⊢ t : .sort u

notation:65 E "[" Γ "]" " ⊢ " t:51 " typ" => IsType E Γ t

end

end Metalean

/-! The rule for blocks of mutual and nested types. An occurrence of a container at arguments that mention the types of the block is judged
with these arguments put into the constructors of the container. -/

namespace Metalean

variable {ζ : Sigs} {ℓ n m : Nat}

abbrev TypingRel (ζ : Sigs) (ℓ : Nat) :=
  {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop

abbrev typing (E : Env ζ) : TypingRel ζ ℓ := fun Γ a b t => E[Γ] ⊢ a ≡ b : t

variable (J : TypingRel ζ ℓ)

structure ArgsEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) {ι : IndSig} (a a' : IndArgs ζ ℓ n ι) : Prop where
  head : a.head = a'.head
  levels : a.levels = a'.levels
  params : ∀ p, J Γ (a.params p) (a'.params p) ((a.block E).paramType a.levels a.params p)

variable {ι : IndSig}

inductive Role (ζ : Sigs) (ι : IndSig) (n : Nat) where
  | param (v : Var ι.nparams)
  | type (k : ι.Cls)
  | field (φ : Form ζ ι.nlevels ι.ar n)

namespace Role

def subst (σ : Subst ζ ι.nlevels n m) : Role ζ ι n → Role ζ ι m
  | .param v => .param v
  | .type k => .type k
  | .field φ => .field (φ.subst σ)

/-- Not a type of the block. Indices may mention recursive fields: their values stay when the types grow. -/
def Fixed : Role ζ ι n → Prop
  | .type _ => False
  | _ => True

/-- Not a type of the block and not a recursive field, whose type grows with the types of the block. -/
def Plain : Role ζ ι n → Prop
  | .param _ | .field .const => True
  | _ => False

end Role

abbrev Roles (ζ : Sigs) (ι : IndSig) (n : Nat) := Var n → Role ζ ι n

namespace Roles

def bind (R : Roles ζ ι n) (g : ι.Grp) : Roles ζ ι (n + (ι.sigOf g).nsorts) :=
  Fin.append (fun v => (R v).subst (Subst.wkN _)) fun s => .type ⟨g, s⟩

def fields (R : Roles ζ ι n) (count : Nat) (φ : (f : Fin count) → Form ζ ι.nlevels ι.ar (n + f.val)) :
    Roles ζ ι (n + count) :=
  Fin.append (fun v => (R v).subst (Subst.wkN _)) fun f =>
    .field ((φ f).subst fun v => .var (v.castLE (by omega)))

def snoc (R : Roles ζ ι n) : Roles ζ ι (n + 1) :=
  Fin.snoc (fun v => (R v).subst Subst.wk) (.field .const)

end Roles

namespace Inductive

variable (E : Env ζ) (I : Inductive ζ ι)

def ctx : Ctx ζ ι.nlevels 0 (ι.nparams + ι.nsorts) := I.params ++ I.types.fams

@[reducible] def amb (ι : IndSig) : ι.Grp → Nat
  | none => ι.nparams
  | some _ => ι.nparams + ι.nsorts

def ambCtx : (g : ι.Grp) → Ctx ζ ι.nlevels 0 (amb ι g)
  | none => I.params
  | some _ => I.ctx

def ambRoles : (g : ι.Grp) → Roles ζ ι (amb ι g)
  | none => .param
  | some _ => Roles.bind .param none

def group : (g : ι.Grp) → Group ζ ι.nlevels (amb ι g) (ι.sigOf g).types
  | none => I.types
  | some g => ((I.inst g).block E).types.inst (I.inst g).levels (I.inst g).params

def groupForm (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (f : Fin ((ι.sigOf g).nfields s c)) :
    Form ζ ι.nlevels ι.ar (amb ι g + (ι.sigOf g).nsorts + f.val) :=
  (I.forms g s c f).subst (Fin.append
    (fun v => .var (((v.castLE (proof_omitted)).castAdd _).castAdd _))
    fun j => .var (j.natAdd _))

def former : ι.Cls → Expr ζ ι.nlevels (ι.nparams + ι.nsorts)
  | ⟨none, s⟩ => .var (s.natAdd _)
  | ⟨some g, s⟩ => (I.inst g).former E s

def close (R : Roles ζ ι n) : Subst ζ ι.nlevels n (ι.nparams + ι.nsorts) := fun v =>
  match R v with
  | .param v => .var (v.castAdd _)
  | .type k => I.former E k
  | .field _ => .prop

def embed (ζ : Sigs) (ι : IndSig) (g : ι.Grp) (count : Nat) :
    Subst ζ ι.nlevels (ι.nparams + ι.nsorts) (amb ι g + (ι.sigOf g).nsorts + count) := fun v =>
  .var ((v.castLE (proof_omitted)).castAdd _)

def classIndexType (σ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) n) (k : ι.Cls)
    (is : Subst ζ ι.nlevels (ι.ar k) n) (i : Fin (ι.ar k)) : Expr ζ ι.nlevels n :=
  (((I.group E k.1).indices k.2).proj i).subst (Fin.append
    (fun v => σ (v.castLE (proof_omitted))) fun j => is (j.castLE i.isLt.le))

inductive FormEq (J : TypingRel ζ ι.nlevels) : {n : Nat} → Ctx ζ ι.nlevels 0 n →
    Subst ζ ι.nlevels (ι.nparams + ι.nsorts) n → Form ζ ι.nlevels ι.ar n → Form ζ ι.nlevels ι.ar n → Prop
  | const {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {σ} : FormEq J Γ σ .const .const
  | pi {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {σ A A' φ φ' u} :
    J Γ A A' (.sort u) → FormEq J (Γ.snoc A) (σ.comp Subst.wk) φ φ' → FormEq J Γ σ (.pi A φ) (.pi A' φ')
  | recur {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {σ k is is'} :
    (∀ i, J Γ (is i) (is' i) (I.classIndexType E σ k is i)) → FormEq J Γ σ (.recur k is) (.recur k is')

structure Restrict (Γ : Ctx ζ ι.nlevels 0 n) (R : Roles ζ ι n) (Γ₀ : Ctx ζ ι.nlevels 0 m)
    (R₀ : Roles ζ ι m) (ρ : Ren m n) : Prop where
  types : ∀ v, Γ.get (ρ v) = (Γ₀.get v).rename ρ
  roles : ∀ v, match R₀ v with
    | .param w => R (ρ v) = .param w
    | .type k => R (ρ v) = .type k
    | .field _ => False

variable (J : TypingRel ζ ι.nlevels)

mutual

/-- `t : Sort u` is positive in the types of the block and recurses as the form says. -/
inductive Pos : {n : Nat} → Ctx ζ ι.nlevels 0 n → Roles ζ ι n → Expr ζ ι.nlevels n → Level ι.nlevels →
    Form ζ ι.nlevels ι.ar n → Prop
  | const {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R t u} (e : Expr ζ ι.nlevels n) :
    J Γ t e (.sort u) → e.Only (fun v => (R v).Plain) → Pos Γ R t u .const
  | pi {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R t φ} (A : Expr ζ ι.nlevels n)
    (b : Expr ζ ι.nlevels (n + 1)) (v w) :
    J Γ t (.forallE A b) (.sort (.imax v w)) → J Γ A A (.sort v) → A.Only (fun v => (R v).Plain) →
    Pos (Γ.snoc A) R.snoc b w φ → Pos Γ R t (.imax v w) (.pi A φ)
  | type {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R t u} (x : Var n) (k : ι.Cls) (is) :
    J Γ t ((Expr.var x).apps is) (.sort u) → R x = .type k →
    (∀ i, (is i).Only fun v => (R v).Fixed) → Pos Γ R t u (.recur k is)
  | nest {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R t} {m : Nat} {Γ₀ : Ctx ζ ι.nlevels 0 m}
    {R₀ : Roles ζ ι m} (ρ : Ren m n) (g : Fin ι.ninsts) (a : IndArgs ζ ι.nlevels m (ι.insts g)) (s) (is) :
    J Γ t ((a.subst fun v => .var (ρ v)).ind s is) (.sort I.level) →
    ArgsEq J E Γ (a.subst fun v => .var (ρ v)) (a.subst fun v => .var (ρ v)) →
    (∀ i, (is i).Only fun v => (R v).Fixed) →
    Restrict Γ R Γ₀ R₀ ρ →
    (∀ v, J I.ctx (I.close E R₀ v) (I.close E R₀ v) ((Γ₀.get v).subst (I.close E R₀))) →
    ArgsEq J E I.ctx (a.subst (I.close E R₀)) (I.inst g) →
    GroupPos Γ₀ R₀ (some g) ((a.block E).types.inst a.levels a.params) (I.close E R₀) →
    Pos Γ R t I.level (.recur ⟨some g, s⟩ is)

/-- Every field of every constructor is positive and recurses as the block states, and the target indices do not mention the types. -/
inductive GroupPos : {n : Nat} → Ctx ζ ι.nlevels 0 n → Roles ζ ι n → (g : ι.Grp) →
    Group ζ ι.nlevels n (ι.sigOf g).types → Subst ζ ι.nlevels n (amb ι g) → Prop
  | mk {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R} {g : ι.Grp} {S : Group ζ ι.nlevels n (ι.sigOf g).types} {σ}
    (φ : ∀ s c (f : Fin ((ι.sigOf g).nfields s c)),
      Form ζ ι.nlevels ι.ar (n + (ι.sigOf g).nsorts + f.val)) :
    (∀ s c f, Pos (Γ ++ S.fams ++ S.tele s c f.val f.isLt.le)
      ((R.bind g).fields f.val fun j => φ s c (j.castLE f.isLt.le)) (S.type s c f) (S.fieldLevel s c f)
      (φ s c f)) →
    (∀ s c i, ∃ e t, J (Γ ++ S.fams ++ S.tele s c _ le_rfl) (S.target s c i) e t ∧
      e.Only fun v => ((R.bind g).fields _ (φ s c) v).Fixed) →
    (∀ s c f, I.FormEq E J (I.ambCtx g ++ (I.group E g).fams ++ (I.group E g).tele s c f.val f.isLt.le)
      (embed ζ ι g f.val)
      ((φ s c f).subst ((σ.liftN _).liftN _)) (I.groupForm g s c f)) →
    GroupPos Γ R g S σ

end

end Inductive

def TypedTele (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n m) : Prop :=
  Δ.Forall fun Δ' t => ∃ u, J (Γ ++ Δ') t t (.sort u)

structure BlockWF (J : TypingRel ζ ι.nlevels) (E : Env ζ) (I : Inductive ζ ι) : Prop where
  params : TypedTele J .nil I.params
  indices : ∀ s, TypedTele J I.params (I.indices s)
  fields : ∀ s c f, J (I.ctx ++ I.types.tele s c f.val f.isLt.le) (I.types.type s c f) (I.types.type s c f)
    (.sort (I.types.fieldLevel s c f))
  levelOK : ∀ s c f, I.LevelOK (I.types.fieldLevel s c f)
  targets : ∀ s c i, J (I.ctx ++ I.types.tele s c _ le_rfl) (I.types.target s c i) (I.types.target s c i)
    (((I.indices s).proj i).subst (Fin.append
      (fun v => .var ((v.castAdd _).castAdd _)) fun j => I.types.target s c (j.castLE i.isLt.le)))
  insts : ∀ g, ArgsEq J E I.ctx (I.inst g) (I.inst g)
  levels : ∀ g, ((I.inst g).block E).level{(I.inst g).levels} = I.level
  positive : ∀ g, I.GroupPos E J (I.ambCtx g) (Inductive.ambRoles g) g (I.group E g) Subst.id
  eta : ∀ s, ι.eta s → ι.nctors s = 1 ∧ ι.nindices s = 0 ∧
    ∀ c f, I.forms none s c f = .const ∧ I.types.fieldLevel s c f ≤ I.level

abbrev InductiveWF (E : Env ζ) (I : Inductive ζ ι) : Prop := BlockWF (typing E) E I

end Metalean

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat}

judgement EntryWF (E : Env ζ) : {sig : Sig} → Entry ζ sig → Prop where

  E[.nil] ⊢ t typ
  ──────────────────── «axiom» {ℓ : Nat} {t : Expr ζ ℓ 0}
  EntryWF E (.axiom t)

  E[.nil] ⊢ e : t
  E[.nil] ⊢ t typ
  ──────────────────── «opaque» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  EntryWF E (.opaque t)

  E[.nil] ⊢ t typ
  E[.nil] ⊢ e : t
  ──────────────────── «def» {ℓ : Nat} {e t : Expr ζ ℓ 0}
  EntryWF E (.def t e)

  (E.get η).block = Eq.block
  ──────────────────── quot {η : Head ζ (.inductive Eq.sig)} {legacy : Bool}
  EntryWF E (.quot η legacy)

  InductiveWF E I
  ──────────────────── «inductive» {ι : IndSig} {I : Inductive ζ ι}
  EntryWF E (.inductive I)

end Metalean

section

universe u v w

def Set (α : Type u) : Type u := α → Prop

namespace Set

variable {α : Type u} {a b : α} {s t : Set α}

instance : Membership α (Set α) := ⟨fun s a => s a⟩

instance : EmptyCollection (Set α) := ⟨fun _ => False⟩

instance : Singleton α (Set α) := ⟨fun a b => b = a⟩

instance : Union (Set α) := ⟨fun s t a => a ∈ s ∨ a ∈ t⟩

end Set

namespace Function

variable {α : Type u} {β : α → Type v} [DecidableEq α]

def update (f : ∀ a, β a) (a : α) (v : β a) (b : α) : β b := if h : b = a then h ▸ v else f b

end Function

end

namespace Soulgem

deriving instance DecidableEq for Literal, RawLevel, Tree, Const, Flags, IndType, Ctor, Rule, Recursor

inductive Version
  | v310
  | v320
deriving DecidableEq

def Version.legacy (v : Version) : Bool := v == .v310

def Version.quotSort (v : Version) (u : RawLevel) : RawLevel :=
  if v.legacy then u else .max (.succ .zero) u

def Flags.projects : Flags → Bool | v310 _ => true | v320 _ _ p _ _ => p

structure RawBlock where
  types : List IndType
  ctors : List Ctor
  recs : List Recursor
deriving DecidableEq

inductive RawDecl
  | axiom (params : List Name) (type : Tree)
  | def (params : List Name) (type value : Tree)
  | opaque (params : List Name) (type : Tree)
  | thm (params : List Name) (type : Tree)
  | block (b : RawBlock)
  | quot
deriving DecidableEq

def recNames (types : List Name) (nnested : Nat) : List Name :=
  types.map (·.str "rec") ++
    (List.range nnested).map fun i => (types.headD .anonymous).str s!"rec_{i + 1}"

namespace RawBlock

def nnested (b : RawBlock) : Nat := (b.types.head?.map (·.nnested)).getD 0

def members (b : RawBlock) : List Const :=
  b.types.map (·.toConst) ++ b.ctors.map (·.toConst) ++ b.recs.map (·.toConst)

def names (b : RawBlock) : List Name :=
  b.types.map (·.name) ++ b.ctors.map (·.name) ++ recNames (b.types.map (·.name)) b.nnested

end RawBlock

def quotNames : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

def RawDecl.declares (c : Name) : RawDecl → List Name
  | .block b => b.names
  | .quot => quotNames
  | _ => [c]

structure Table where
  version : Version
  lines : List (Name × RawDecl)
  nodup : (lines.flatMap fun x => x.2.declares x.1).Nodup

namespace Table

def decl (Φ : Table) (c : Name) : Option RawDecl :=
  (Φ.lines.find? fun x => decide (x.1 = c)).map (·.2)

def home (Φ : Table) (c : Name) : Name :=
  ((Φ.lines.find? fun x => decide (c ∈ x.2.declares x.1)).map (·.1)).getD c

def projects (Φ : Table) (S : Name) : Bool :=
  match Φ.decl (Φ.home S) with
  | some (.block b) => b.types.any fun t => t.name == S && t.flags.projects
  | _ => false

end Soulgem.Table

/-! Lean's records behind the standard axioms, `Nat` and `False`, as version 4.38.0-rc2 has them; `tools/Fixed.lean` compares. -/

namespace Soulgem

def Version.flags : Version → Flags → Flags
  | .v310, _ => .v310 false
  | .v320, f => f

def eqRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `Eq, params := [`u_1],
        type := (.pi (.sort (.param `u_1)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))),
        nparams := 2, nindices := 1, all := [`Eq], ctors := [`Eq.refl], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 false true false false true) }],
    ctors := [{
        name := `Eq.refl, params := [`u_1],
        type := (.pi (.sort (.param `u_1)) (.pi (.bvar 0) (.app (.app (.app (.const `Eq [(.param
            `u_1)]) (.bvar 1)) (.bvar 0)) (.bvar 0)))),
        induct := `Eq, cidx := 0, nparams := 2, nfields := 0, isUnsafe := false }],
    recs := [{
        name := `Eq.rec, params := [`u, `u_1],
        type := (.pi (.sort (.param `u_1)) (.pi (.bvar 0) (.pi (.pi (.bvar 1) (.pi (.app (.app
            (.app (.const `Eq [(.param `u_1)]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param
            `u)))) (.pi (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const `Eq.refl [(.param
            `u_1)]) (.bvar 2)) (.bvar 1))) (.pi (.bvar 3) (.pi (.app (.app (.app (.const `Eq
            [(.param `u_1)]) (.bvar 4)) (.bvar 3)) (.bvar 0)) (.app (.app (.bvar 3) (.bvar 1))
            (.bvar 0)))))))),
        all := [`Eq], nparams := 2, nindices := 1, nmotives := 1, nminors := 1,
        rules := [⟨`Eq.refl, 0,
          (.lam (.sort (.param `u_1)) (.lam (.bvar 0) (.lam (.pi (.bvar 1) (.pi (.app (.app (.app
            (.const `Eq [(.param `u_1)]) (.bvar 2)) (.bvar 1)) (.bvar 0)) (.sort (.param `u))))
            (.lam (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const `Eq.refl [(.param `u_1)])
            (.bvar 2)) (.bvar 1))) (.bvar 0)))))⟩], k := true, isUnsafe := false }] }

def iffRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `Iff, params := [],
        type := (.pi (.sort .zero) (.pi (.sort .zero) (.sort .zero))),
        nparams := 2, nindices := 0, all := [`Iff], ctors := [`Iff.intro], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 false false true true true) }],
    ctors := [{
        name := `Iff.intro, params := [],
        type := (.pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.bvar 1) (.bvar 1)) (.pi (.pi
            (.bvar 1) (.bvar 3)) (.app (.app (.const `Iff []) (.bvar 3)) (.bvar 2)))))),
        induct := `Iff, cidx := 0, nparams := 2, nfields := 2, isUnsafe := false }],
    recs := [{
        name := `Iff.rec, params := [`u],
        type := (.pi (.sort .zero) (.pi (.sort .zero) (.pi (.pi (.app (.app (.const `Iff [])
            (.bvar 1)) (.bvar 0)) (.sort (.param `u))) (.pi (.pi (.pi (.bvar 2) (.bvar 2)) (.pi
            (.pi (.bvar 2) (.bvar 4)) (.app (.bvar 2) (.app (.app (.app (.app (.const `Iff.intro
            []) (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))) (.pi (.app (.app (.const `Iff [])
            (.bvar 3)) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))),
        all := [`Iff], nparams := 2, nindices := 0, nmotives := 1, nminors := 1,
        rules := [⟨`Iff.intro, 2,
          (.lam (.sort .zero) (.lam (.sort .zero) (.lam (.pi (.app (.app (.const `Iff []) (.bvar
            1)) (.bvar 0)) (.sort (.param `u))) (.lam (.pi (.pi (.bvar 2) (.bvar 2)) (.pi (.pi
            (.bvar 2) (.bvar 4)) (.app (.bvar 2) (.app (.app (.app (.app (.const `Iff.intro [])
            (.bvar 4)) (.bvar 3)) (.bvar 1)) (.bvar 0))))) (.lam (.pi (.bvar 3) (.bvar 3)) (.lam
            (.pi (.bvar 3) (.bvar 5)) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))))))⟩], k :=
            false, isUnsafe := false }] }

def nonemptyRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `Nonempty, params := [`u],
        type := (.pi (.sort (.param `u)) (.sort .zero)),
        nparams := 1, nindices := 0, all := [`Nonempty], ctors := [`Nonempty.intro], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 true false false false false) }],
    ctors := [{
        name := `Nonempty.intro, params := [`u],
        type := (.pi (.sort (.param `u)) (.pi (.bvar 0) (.app (.const `Nonempty [(.param `u)])
            (.bvar 1)))),
        induct := `Nonempty, cidx := 0, nparams := 1, nfields := 1, isUnsafe := false }],
    recs := [{
        name := `Nonempty.rec, params := [`u],
        type := (.pi (.sort (.param `u)) (.pi (.pi (.app (.const `Nonempty [(.param `u)]) (.bvar
            0)) (.sort .zero)) (.pi (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const
            `Nonempty.intro [(.param `u)]) (.bvar 2)) (.bvar 0)))) (.pi (.app (.const `Nonempty
            [(.param `u)]) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))),
        all := [`Nonempty], nparams := 1, nindices := 0, nmotives := 1, nminors := 1,
        rules := match v with
          | .v310 => [⟨`Nonempty.intro, 1,
              (.lam (.sort (.param `u)) (.lam (.pi (.app (.const `Nonempty [(.param `u)]) (.bvar 0))
                (.sort .zero)) (.lam (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const
                `Nonempty.intro [(.param `u)]) (.bvar 2)) (.bvar 0)))) (.lam (.bvar 2) (.app
                (.bvar 1) (.bvar 0))))))⟩]
          | .v320 => [], k := false, isUnsafe := false }] }

def natRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `Nat, params := [],
        type := (.sort (.succ .zero)),
        nparams := 0, nindices := 0, all := [`Nat], ctors := [`Nat.zero, `Nat.succ], nnested := 0,
        isRec := true, isUnsafe := false, flags := v.flags (.v320 false false false false true) }],
    ctors := [{
        name := `Nat.zero, params := [],
        type := (.const `Nat []),
        induct := `Nat, cidx := 0, nparams := 0, nfields := 0, isUnsafe := false },
      {
        name := `Nat.succ, params := [],
        type := (.pi (.const `Nat []) (.const `Nat [])),
        induct := `Nat, cidx := 1, nparams := 0, nfields := 1, isUnsafe := false }],
    recs := [{
        name := `Nat.rec, params := [`u],
        type := (.pi (.pi (.const `Nat []) (.sort (.param `u))) (.pi (.app (.bvar 0) (.const
            `Nat.zero [])) (.pi (.pi (.const `Nat []) (.pi (.app (.bvar 2) (.bvar 0)) (.app
            (.bvar 3) (.app (.const `Nat.succ []) (.bvar 1))))) (.pi (.const `Nat []) (.app
            (.bvar 3) (.bvar 0)))))),
        all := [`Nat], nparams := 0, nindices := 0, nmotives := 1, nminors := 2,
        rules := [⟨`Nat.zero, 0,
          (.lam (.pi (.const `Nat []) (.sort (.param `u))) (.lam (.app (.bvar 0) (.const
            `Nat.zero [])) (.lam (.pi (.const `Nat []) (.pi (.app (.bvar 2) (.bvar 0)) (.app
            (.bvar 3) (.app (.const `Nat.succ []) (.bvar 1))))) (.bvar 1))))⟩,
      ⟨`Nat.succ, 1,
          (.lam (.pi (.const `Nat []) (.sort (.param `u))) (.lam (.app (.bvar 0) (.const
            `Nat.zero [])) (.lam (.pi (.const `Nat []) (.pi (.app (.bvar 2) (.bvar 0)) (.app
            (.bvar 3) (.app (.const `Nat.succ []) (.bvar 1))))) (.lam (.const `Nat []) (.app
            (.app (.bvar 1) (.bvar 0)) (.app (.app (.app (.app (.const `Nat.rec [(.param `u)])
            (.bvar 3)) (.bvar 2)) (.bvar 1)) (.bvar 0)))))))⟩], k := false, isUnsafe := false }] }

def falseRaw (v : Version) : RawBlock :=
  {
    types := [{
        name := `False, params := [],
        type := (.sort .zero),
        nparams := 0, nindices := 0, all := [`False], ctors := [], nnested := 0,
        isRec := false, isUnsafe := false, flags := v.flags (.v320 false false false false true) }],
    ctors := [],
    recs := [{
        name := `False.rec, params := [`u],
        type := (.pi (.pi (.const `False []) (.sort (.param `u))) (.pi (.const `False []) (.app
            (.bvar 1) (.bvar 0)))),
        all := [`False], nparams := 0, nindices := 0, nmotives := 1, nminors := 0,
        rules := [], k := false, isUnsafe := false }] }

def propextRaw : Tree :=
  (.pi (.sort .zero) (.pi (.sort .zero) (.pi (.app (.app (.const `Iff []) (.bvar 1)) (.bvar 0))
            (.app (.app (.app (.const `Eq [(.succ .zero)]) (.sort .zero)) (.bvar 2)) (.bvar 1)))))

def choiceRaw : Tree :=
  (.pi (.sort (.param `u)) (.pi (.app (.const `Nonempty [(.param `u)]) (.bvar 0)) (.bvar 1)))

def quotSoundRaw (v : Version) : Tree :=
  (.pi (.sort (.param `u)) (.pi (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))) (.pi (.bvar 1) (.pi
            (.bvar 2) (.pi (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) (.app (.app (.app (.const
            `Eq [v.quotSort (.param `u)]) (.app (.app (.const `Quot [(.param `u)])
            (.bvar 4)) (.bvar 3))) (.app (.app (.app (.const `Quot.mk [(.param `u)]) (.bvar 4))
            (.bvar 3)) (.bvar 2))) (.app (.app (.app (.const `Quot.mk [(.param `u)]) (.bvar 4))
            (.bvar 3)) (.bvar 1))))))))

def fixedRecord (v : Version) (c : Name) : Option RawDecl :=
  if c = `Eq then some (.block (eqRaw v))
  else if c = `Iff then some (.block (iffRaw v))
  else if c = `Nonempty then some (.block (nonemptyRaw v))
  else if c = `Nat then some (.block (natRaw v))
  else if c = `False then some (.block (falseRaw v))
  else if c = `Quot then some .quot
  else if c = `propext then some (.axiom [] propextRaw)
  else if c = `Classical.choice then some (.axiom [`u] choiceRaw)
  else if c = `Quot.sound then some (.axiom [`u] (quotSoundRaw v))
  else none

def Table.fixed (Φ : Table) : Name → Option RawDecl := fixedRecord Φ.version

end Soulgem

namespace Soulgem

open Metalean

def RawLevel.eval {ℓ : Nat} (lv : Name → Level ℓ) : RawLevel → Level ℓ
  | zero => .zero
  | succ a => .succ (a.eval lv)
  | max a b => .max (a.eval lv) (b.eval lv)
  | imax a b => .imax (a.eval lv) (b.eval lv)
  | param u => lv u

def RawLevel.levelsIn (ps : List Name) : RawLevel → Bool
  | zero => true
  | succ a => a.levelsIn ps
  | max a b | imax a b => a.levelsIn ps && b.levelsIn ps
  | param u => decide (u ∈ ps)

def natTree : Nat → Tree
  | 0 => .const `Nat.zero []
  | n + 1 => .app (.const `Nat.succ []) (natTree n)

namespace Tree

abbrev u8 : Tree := .const `UInt8 []

abbrev nil (A : Tree) : Tree := .app (.const `List.nil [.zero]) A

abbrev cons (A a l : Tree) : Tree := .app (.app (.app (.const `List.cons [.zero]) A) a) l

abbrev bytes : Tree := .const `ByteArray []

abbrev mkBytes (l : Tree) : Tree :=
  .app (.const `ByteArray.mk []) (.app (.app (.const `Array.mk [.zero]) u8) l)

abbrev char : Tree := .const `Char []

abbrev byte (b : UInt8) : Tree := .app (.const `UInt8.ofNat []) (natTree b.toNat)

abbrev charTree (c : Char) : Tree := .app (.const `Char.ofNat []) (natTree c.toNat)

def list (A : Tree) : List Tree → Tree
  | [] => nil A
  | a :: l => cons A a (list A l)

def bytesTree (bs : List UInt8) : Tree := mkBytes (list u8 (bs.map byte))

abbrev utf8Of (cs : List Char) : List UInt8 := cs.flatMap String.utf8EncodeChar

def strTree (cs : List Char) : Tree :=
  let b := bytesTree (utf8Of cs)
  .app (.app (.const `String.ofByteArray []) b)
    (.app (.app (.app (.const `ByteArray.IsValidUTF8.intro []) b) (list char (cs.map charTree)))
      (.app (.app (.const `Eq.refl [.succ .zero]) bytes) b))

end Tree

def Table.expand (_ : Table) : Literal → Tree
  | .nat n => natTree n
  | .bytes b => Tree.bytesTree b
  | .str s => Tree.strTree s.toList

namespace Tree

def names : Tree → Set Name
  | atom _ A => A.names
  | bvar _ | sort _ | lit _ => ∅
  | const c _ => {c}
  | app f a => f.names ∪ a.names
  | lam A b | pi A b => A.names ∪ b.names
  | letE A v b => A.names ∪ v.names ∪ b.names
  | proj S _ e => {S} ∪ e.names

def levelsIn (ps : List Name) : Tree → Bool
  | atom _ _ | bvar _ | lit _ => true
  | sort l => l.levelsIn ps
  | const _ ls => ls.all (·.levelsIn ps)
  | app f a => f.levelsIn ps && a.levelsIn ps
  | lam A b | pi A b => A.levelsIn ps && b.levelsIn ps
  | letE A v b => A.levelsIn ps && v.levelsIn ps && b.levelsIn ps
  | proj _ _ e => e.levelsIn ps

end Tree

def RawBlock.LevelsOK (b : RawBlock) : Prop :=
  ∀ x ∈ b.members, x.params.Nodup ∧ x.type.levelsIn x.params

end Soulgem

/-! The translation of raw terms to the theory. A constant becomes a closed term. -/

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ℓ n : Nat}

structure Interp (ζ : Sigs) (ℓ : Nat) where
  lv : Name → Level ℓ
  const : Name → List (Level ℓ) → Option (Expr ζ ℓ 0)
  lit : Literal → Option (Expr ζ ℓ 0)
  proj : Name → Bool

abbrev Val (ζ : Sigs) (ℓ n : Nat) := Nat × Tree → Option (Expr ζ ℓ n)

def Val.up (v : Val ζ ℓ n) : Val ζ ℓ (n + 1) := fun x => (v x).map Expr.wk

def upBv (bv : List (Expr ζ ℓ n)) : List (Expr ζ ℓ (n + 1)) :=
  .var (Fin.last n) :: bv.map Expr.wk

/-- `val` reads open variables, `bv` bound ones. -/
def go (I : Interp ζ ℓ) : {n : Nat} → Val ζ ℓ n → List (Expr ζ ℓ n) → Tree → Option (Expr ζ ℓ n)
  | _, val, _, .atom k A => val (k, A)
  | _, _, bv, .bvar i => bv[i]?
  | _, _, _, .sort l => some (.sort (l.eval I.lv))
  | _, _, _, .const c ls => (I.const c (ls.map (·.eval I.lv))).map (·.wkClosed)
  | _, _, _, .lit l => (I.lit l).map (·.wkClosed)
  | _, val, bv, .app f a => (go I val bv f).bind fun f' => (go I val bv a).map (.app f')
  | _, val, bv, .lam A b =>
    (go I val bv A).bind fun A' => (go I val.up (upBv bv) b).map (.lam A')
  | _, val, bv, .pi A b =>
    (go I val bv A).bind fun A' => (go I val.up (upBv bv) b).map (.forallE A')
  | _, val, bv, .letE A v b =>
    (go I val bv A).bind fun A' => (go I val bv v).bind fun v' =>
      (go I val.up (upBv bv) b).map (.letE A' v')
  | _, val, bv, .proj S i e => if I.proj S then (go I val bv e).map (.proj i) else none

abbrev noVal : Val ζ ℓ n := fun _ => none

abbrev Place := Name → Option Nat

structure Blocks (Φ : Table) where
  entry : {ζ : Sigs} → Env ζ → Place → Name → RawBlock → Option (Σ ι, Inductive ζ ι)
  term : {ζ : Sigs} → Env ζ → {ι : IndSig} → Head ζ (.inductive ι) → RawBlock → Name →
    Option (Σ nl, Expr ζ nl 0)

def quotTerm (E : Env ζ) (η : Head ζ .init_quot) (c : Name) : Option (Σ nl, Expr ζ nl 0) :=
  if c = `Quot then
    some ⟨1, .lam (.sort (.param 0)) (.lam (Quot.relType (.var 0))
      (.quot η (.param 0) (.var 0) (.var 1)))⟩
  else if c = `Quot.mk then
    some ⟨1, .lam (.sort (.param 0)) (.lam (Quot.relType (.var 0)) (.lam (.var 0)
      (.quotMk η (.param 0) (.var 0) (.var 1) (.var 2))))⟩
  else if c = `Quot.lift then
    some ⟨2, .lam (.sort (.param 0)) (.lam (Quot.relType (.var 0)) (.lam (.sort (.param 1))
      (.lam (.forallE (.var 0) (.var 2))
        (.lam (Quot.compatType (E.get η).eqHead (.param 1) (.var 0) (.var 1) (.var 2) (.var 3))
          (.lam (.quot η (.param 0) (.var 0) (.var 1))
            (.quotLift η (.param 0) (.param 1) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
              (.var 5)))))))⟩
  else if c = `Quot.ind then
    some ⟨1, .lam (.sort (.param 0)) (.lam (Quot.relType (.var 0))
      (.lam (Quot.motiveType η (.param 0) (.var 0) (.var 1))
        (.lam (Quot.minorType η (.param 0) (.var 0) (.var 1) (.var 2))
          (.lam (.quot η (.param 0) (.var 0) (.var 1))
            (.quotInd η (.param 0) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))))))⟩
  else none

variable {Φ : Table} (B : Blocks Φ)

def headTerm (E : Env ζ) (c : Name) : (x : Σ sig, Head ζ sig) → Option (Σ nl, Expr ζ nl 0)
  | ⟨.const _ nl, η⟩ => if Φ.home c = c then some ⟨nl, .const η .param⟩ else none
  | ⟨.inductive _, η⟩ =>
    match Φ.decl (Φ.home c) with
    | some (.block b) => B.term E η b c
    | _ => none
  | ⟨.init_quot, η⟩ => quotTerm E η c

def argLevels {k : Nat} (ls : List (Level ℓ)) (h : ls.length = k) : Param k → Level ℓ :=
  fun j => ls[j.val]'(proof_omitted)

def atLevels (ls : List (Level ℓ)) (x : Σ nl, Expr ζ nl 0) : Option (Expr ζ ℓ 0) :=
  if h : ls.length = x.1 then some x.2{argLevels ls h} else none

def trConst (E : Env ζ) (pl : Place) (c : Name) (ls : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  (pl (Φ.home c)).bind fun i => (ζ.lookup i).bind fun x => (headTerm B E c x).bind (atLevels ls)

def canProj (Φ : Table) (pl : Place) (S : Name) : Bool :=
  (pl (Φ.home S)).isSome && Φ.projects S

def bareInterp (E : Env ζ) (pl : Place) (lv : Name → Level ℓ) : Interp ζ ℓ where
  lv := lv
  const := trConst B E pl
  lit := fun _ => none
  proj := canProj Φ pl

def trLit (E : Env ζ) (pl : Place) (l : Literal) : Option (Expr ζ 0 0) :=
  if (Φ.expand l).levelsIn [] then
    go (bareInterp B E pl fun _ => .zero) noVal [] (Φ.expand l)
  else none

def interp (E : Env ζ) (pl : Place) (lv : Name → Level ℓ) : Interp ζ ℓ where
  lv := lv
  const := trConst B E pl
  lit := fun l => (trLit B E pl l).map fun e => e{(fun p => p.elim0 : Param 0 → Level ℓ)}
  proj := canProj Φ pl

def ownLevel (ps : List Name) (u : Name) : Level ps.length :=
  if h : ps.idxOf u < ps.length then .param ⟨ps.idxOf u, h⟩ else .zero

/-- A term of a record: no free variable, no loose index, no undeclared or repeated level parameter. -/
def trClosed (E : Env ζ) (pl : Place) (ps : List Name) (t : Tree) : Option (Expr ζ ps.length 0) :=
  if t.levelsIn ps ∧ ps.Nodup then go (interp B E pl (ownLevel ps)) noVal [] t else none

open Classical in
noncomputable def eqEntry (Φ : Table) (pl : Place) : Option (Head ζ (.inductive Eq.sig)) :=
  (pl (Φ.home `Eq)).bind fun i => (ζ.lookup i).bind fun x =>
    if h : x.1 = .inductive Eq.sig then some (h ▸ x.2) else none

open Classical in
noncomputable def trEntry (E : Env ζ) (pl : Place) (c : Name) : RawDecl → Option (Σ sig, Entry ζ sig)
  | .axiom ps A => (trClosed B E pl ps A).map fun A' => ⟨_, .axiom A'⟩
  | .opaque ps A | .thm ps A => (trClosed B E pl ps A).map fun A' => ⟨_, .opaque A'⟩
  | .def ps A v => (trClosed B E pl ps A).bind fun A' =>
      (trClosed B E pl ps v).map fun v' => ⟨_, .def A' v'⟩
  | .block b => if b.LevelsOK then (B.entry E pl c b).map fun x => ⟨_, .inductive x.2⟩ else none
  | .quot => (eqEntry Φ pl).map fun η => ⟨_, .quot η Φ.version.legacy⟩

end Soulgem

namespace Metalean

universe u

variable {ζ : Sigs}

namespace Iff

@[reducible] def sig : IndSig :=
  .mk 0 2 ⟨1, fun _ => 0, fun _ => 1, fun _ _ => 2⟩ (fun _ => true) (fun _ => true) true (ninsts := 0) nofun

@[reducible] def block : Inductive ζ sig where
  params := #t[.prop, .prop]
  types := {
    indices _ := #t[]
    level := .zero
    fieldLevel _ _ _ := .zero
    type _ _
      | ⟨0, _⟩ => .forallE (.var ⟨0, proof_omitted⟩) (.var ⟨1, proof_omitted⟩)
      | ⟨1, _⟩ => .forallE (.var ⟨1, proof_omitted⟩) (.var ⟨0, proof_omitted⟩)
    target _ _ := nofun }
  inst := nofun
  forms
    | none => fun _ _ _ => .const
    | some g => g.elim0

end Iff

namespace Nonempty

@[reducible] def sig (r : Bool) : IndSig :=
  .mk 1 1 ⟨1, fun _ => 0, fun _ => 1, fun _ _ => 1⟩ (fun _ => false) (fun _ => r) r (ninsts := 0) nofun

@[reducible] def block (r : Bool) : Inductive ζ (sig r) where
  params := #t[.sort (.param 0)]
  types := {
    indices _ := #t[]
    level := .zero
    fieldLevel _ _ _ := .param 0
    type _ _ _ := .var ⟨0, proof_omitted⟩
    target _ _ := nofun }
  inst := nofun
  forms
    | none => fun _ _ _ => .const
    | some g => g.elim0

end Nonempty

namespace ClassicalEnv

variable {r : Bool} {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot} {ηiff : Head ζ (.inductive Iff.sig)} {η : Head ζ (.inductive (Nonempty.sig r))}

variable (ηeq ηquot) in
def quotSoundType (l : Level 1) : Expr ζ 1 0 :=
  let r : Expr ζ 1 5 := .var 1
  .forallE (.sort (.param ⟨0, by decide⟩)) <|
    .forallE (.forallE (.var 0) (.forallE (.var 0) .prop)) <|
      .forallE (.var 0) <|
        .forallE (.var 0) <|
          .forallE (.appList (.var 1) [.var 2, .var 3]) <|
            Quot.eqApp ηeq l
              (.quot ηquot (.param ⟨0, by decide⟩) (.var 0) r)
              (.quotMk ηquot (.param ⟨0, by decide⟩) (.var 0) r (.var 2))
              (.quotMk ηquot (.param ⟨0, by decide⟩) (.var 0) r (.var 3))

variable (ηeq ηiff) in
def propextType : Expr ζ 0 0 :=
  .forallE .prop <| .forallE .prop <| .forallE
      (.ind ηiff 0 nofun ![.var 0, .var 1] nofun) <|
        Quot.eqApp ηeq .one .prop (.var 0) (.var 1)

variable (η) in
def classicalChoiceType : Expr ζ 1 0 :=
  .forallE (.sort (.param 0)) <|
    .forallE (.ind η 0 (fun _ => .param 0) (fun _ => .var 0) nofun) (.var 0)

end Metalean.ClassicalEnv

namespace Soulgem

open Metalean

@[reducible] def falseSig : IndSig :=
  .mk 0 0 ⟨1, fun _ => 0, fun _ => 0, fun _ => nofun⟩ (fun _ => false) (fun _ => false) true (ninsts := 0) nofun

@[reducible] def falseBlock {ζ : Sigs} : Inductive ζ falseSig where
  params := .nil
  types := {
    indices _ := .nil
    level := .zero
    fieldLevel _ := nofun
    type _ := nofun
    target _ := nofun }
  inst := nofun
  forms
    | none => fun _ => nofun
    | some g => g.elim0

@[reducible] def natSig : IndSig :=
  .mk 0 0 ⟨1, fun _ => 0, fun _ => 2, fun _ => ![0, 1]⟩ (fun _ => false) (fun _ => false) true (ninsts := 0) nofun

@[reducible] def natBlock {ζ : Sigs} : Inductive ζ natSig where
  params := .nil
  types := {
    indices _ := .nil
    level := .succ .zero
    fieldLevel _ _ _ := .succ .zero
    type _ _ _ := .var ⟨0, proof_omitted⟩
    target _ _ := nofun }
  inst := nofun
  forms
    | none => fun _ _ _ => .recur ⟨none, 0⟩ nofun
    | some g => g.elim0

variable {ζ : Sigs} {ℓ n : Nat}

def eqTerm (η : Head ζ (.inductive Eq.sig)) : Expr ζ 1 0 :=
  .lam (.sort (.param 0)) (.lam (.var 0) (.lam (.var 0)
    (.ind η 0 (fun _ => .param 0) ![.var 0, .var 1] ![.var 2])))

def iffTerm (η : Head ζ (.inductive Iff.sig)) : Expr ζ 0 0 :=
  .lam .prop (.lam .prop (.ind η 0 nofun ![.var 0, .var 1] nofun))

def nonemptyTerm {r : Bool} (η : Head ζ (.inductive (Nonempty.sig r))) : Expr ζ 1 0 :=
  .lam (.sort (.param 0)) (.ind η 0 (fun _ => .param 0) (fun _ => .var 0) nofun)

def falseTerm (η : Head ζ (.inductive falseSig)) : Expr ζ 0 0 :=
  .ind η 0 nofun nofun nofun

def natTerm (η : Head ζ (.inductive natSig)) : Expr ζ ℓ n :=
  .ind η 0 nofun nofun nofun

def zeroTerm (η : Head ζ (.inductive natSig)) : Expr ζ ℓ n :=
  .ctor η 0 0 nofun nofun nofun

def succOf (η : Head ζ (.inductive natSig)) (k : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ctor η 0 1 nofun nofun fun _ => k

def succTerm (η : Head ζ (.inductive natSig)) : Expr ζ 0 0 :=
  .lam (natTerm η) (succOf η (.var 0))

def natMinor (z s : Expr ζ ℓ n) :
    (g : natSig.Grp) → (t : Fin (natSig.sigOf g).nsorts) → Fin ((natSig.sigOf g).nctors t) → Expr ζ ℓ n
  | none => fun _ => ![z, s]
  | some g => g.elim0

def natRecTerm (η : Head ζ (.inductive natSig)) : Expr ζ 1 0 :=
  .lam (.forallE (natTerm η) (.sort (.param 0)))
    (.lam (.app (.var 0) (zeroTerm η))
      (.lam (.forallE (natTerm η) (.forallE (.app (.var 0) (.var 2))
          (.app (.var 0) (succOf η (.var 2)))))
        (.lam (natTerm η)
          (.recr η ⟨none, 0⟩ nofun nofun (.param 0) (fun _ => .var 0) (natMinor (.var 1) (.var 2)) nofun
            (.var 3)))))

structure Blocks.Std {Φ : Table} (B : Blocks Φ) : Prop where
  own : ∀ {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) b c x,
    B.term E η b c = some x → c ∈ b.names
  eqBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r, B.entry E pl c (eqRaw Φ.version) = some r → r = ⟨_, Eq.block⟩
  iffBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r, B.entry E pl c (iffRaw Φ.version) = some r → r = ⟨_, Iff.block⟩
  nonemptyBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r,
    B.entry E pl c (nonemptyRaw Φ.version) = some r → r = ⟨_, Nonempty.block Φ.version.legacy⟩
  natBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r, B.entry E pl c (natRaw Φ.version) = some r → r = ⟨_, natBlock⟩
  falseBlock : ∀ {ζ : Sigs} (E : Env ζ) pl c r,
    B.entry E pl c (falseRaw Φ.version) = some r → r = ⟨_, falseBlock⟩
  eq : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Eq.block →
    B.term E η (eqRaw Φ.version) `Eq = some x → x = ⟨1, eqTerm η⟩
  iff : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Iff.block →
    B.term E η (iffRaw Φ.version) `Iff = some x → x = ⟨0, iffTerm η⟩
  nonempty : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Nonempty.block Φ.version.legacy →
    B.term E η (nonemptyRaw Φ.version) `Nonempty = some x → x = ⟨1, nonemptyTerm η⟩
  false : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.falseBlock →
    B.term E η (falseRaw Φ.version) `False = some x → x = ⟨0, falseTerm η⟩
  nat : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.natBlock →
    B.term E η (natRaw Φ.version) `Nat = some x → x = ⟨0, natTerm η⟩
  zero : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.natBlock →
    B.term E η (natRaw Φ.version) `Nat.zero = some x → x = ⟨0, zeroTerm η⟩
  succ : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.natBlock →
    B.term E η (natRaw Φ.version) `Nat.succ = some x → x = ⟨0, succTerm η⟩
  natRec : ∀ {ζ : Sigs} (E : Env ζ) η x, (E.get η).block = Soulgem.natBlock →
    B.term E η (natRaw Φ.version) `Nat.rec = some x → x = ⟨1, natRecTerm η⟩

end Soulgem

namespace Soulgem

open Metalean

variable {Φ : Table} (B : Blocks Φ)

/-- The environments of the file: each entry is the translation of one record, no record twice. -/
inductive Builds : {ζ : Sigs} → Env ζ → Place → Prop
  | nil : Builds .nil (fun _ => none)
  | snoc {ζ : Sigs} {E : Env ζ} {pl : Place} {c : Name} {d : RawDecl} {sig : Sig}
      {e : Entry ζ sig} :
      Builds E pl → pl c = none → Φ.decl c = some d → trEntry B E pl c d = some ⟨sig, e⟩ →
      EntryWF E e → Builds (E.snoc e) (Function.update pl c (some E.size))

end Soulgem

/-! Closed-level derivations of bounded size. `Within A E k` has the rules of `Defeq` at closed levels, sorts up to
`k`, and only constants and blocks that are typed within `k - 1` at the levels where they are used. -/

namespace Metalean

variable {ζ : Sigs}

abbrev Uses (ζ : Sigs) := ∀ {sig : Sig}, Head ζ sig → (Fin sig.levels → Level 0) → Prop

bounded_copy DefeqIn of Defeq (N : Nat) (G : Uses ζ) where
  | sortDF => l.eval ![] ≤ N
  | constDF, delta => G η ls
  | indDF, ctorDF, projDF => G a₁.head a₁.levels
  | projCtor, etaStruct => G a.head a.levels
  | recrDF => G F₁.args.head F₁.args.levels
  | iota => G F.args.head F.args.levels
  | quotLiftDF, quotIota => G (E.get η).eqHead fun _ => l₂

variable (E : Env ζ) (N : Nat) (G : Uses ζ)

structure BlockIn {ι : IndSig} (I : Inductive ζ ι) (ls : Fin ι.nlevels → Level 0) : Prop where
  rule : BlockWF (fun Γ a b t => DefeqIn E N G Γ{ls} a{ls} b{ls} t{ls}) E I
  insts : ∀ g, G (I.inst g).head (I.inst g).levels{ls}

open ClassicalEnv in
inductive StandardType : Expr ζ 0 0 → Prop
  | quotSound {ηeq : Head ζ (.inductive Eq.sig)} {ηquot : Head ζ .init_quot} (us : Fin 1 → Level 0) :
    (E.get ηeq).block = Eq.block → G ηeq (fun _ => (E.get ηquot).quotLevel (us 0)) →
    StandardType (quotSoundType ηeq ηquot ((E.get ηquot).quotLevel (.param 0))){us}
  | propext {ηeq : Head ζ (.inductive Eq.sig)} {ηiff : Head ζ (.inductive Iff.sig)} (us : Fin 0 → Level 0) :
    (E.get ηeq).block = Eq.block → (E.get ηiff).block = Iff.block →
    G ηeq (fun _ => .one) → G ηiff us → StandardType (propextType ηeq ηiff){us}
  | choice {r : Bool} {η : Head ζ (.inductive (Nonempty.sig r))} (us : Fin 1 → Level 0) :
    (E.get η).block = Nonempty.block r → G η us → StandardType (classicalChoiceType η){us}

/-- The entry `entry` at position `p` is typed at the levels `ls`. The axioms at positions in `A` are assumed. -/
inductive EntryIn (A : Nat → Prop) (p : Nat) :
    {sig : Sig} → Entry ζ sig → (Fin sig.levels → Level 0) → Prop
  | assumed {ℓ : Nat} {t : Expr ζ ℓ 0} {ls : Fin ℓ → Level 0} :
    A p → EntryIn A p (.axiom t) ls
  | standard {ℓ : Nat} {t : Expr ζ ℓ 0} {ls : Fin ℓ → Level 0} {T u} :
    StandardType E G T → DefeqIn E N G .nil t{ls} T (.sort u) → EntryIn A p (.axiom t) ls
  | opaque {ℓ : Nat} {t : Expr ζ ℓ 0} {ls : Fin ℓ → Level 0} (e : Expr ζ 0 0) :
    DefeqIn E N G .nil e e t{ls} → EntryIn A p (.opaque t) ls
  | def {ℓ : Nat} {t e : Expr ζ ℓ 0} {ls : Fin ℓ → Level 0} :
    DefeqIn E N G .nil e{ls} e{ls} t{ls} → EntryIn A p (.def t e) ls
  | inductive {ι : IndSig} {I : Inductive ζ ι} {ls : Fin ι.nlevels → Level 0} :
    BlockIn E N G I ls → EntryIn A p (.inductive I) ls
  | quot {η : Head ζ (.inductive Eq.sig)} {legacy ls} : EntryIn A p (.quot η legacy) ls

variable (A : Nat → Prop)

def Good : Nat → Uses ζ
  | 0 => fun _ _ => False
  | k + 1 => fun η ls => EntryIn E k (Good k) A η.position (E.get η) ls

abbrev Within (k : Nat) {n : Nat} : Ctx ζ 0 0 n → Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n → Prop :=
  DefeqIn E k (Good E A k)

end Metalean

section

universe u

namespace Soulgem

open Metalean ZFSet

variable {Φ : Table}

def Table.Own (Φ : Table) (c : Name) : Prop := Φ.decl (Φ.home c) = Φ.fixed (Φ.home c)

end Soulgem

end

section

universe u

namespace Soulgem

open Metalean ZFSet Filter

variable {Φ : Table} {B : Blocks Φ} {ζ : Sigs} {E : Env ζ} {pl : Place}

/-- What the proof of `φ` needs of `k` universes. No universe of Lean occurs in it. -/
def Enough (φ : Plain) (k : Nat) : Prop :=
  ∃ (Φ : Table) (B : Blocks Φ) (ζ : Sigs) (E : Env ζ) (pl : Place) (lv : Name → Level 0) (t A : Expr ζ 0 0),
    B.Std ∧ Builds B E pl ∧ (∀ c ∈ φ.tree.names, Φ.Own c) ∧ go (interp B E pl lv) noVal ([]) φ.tree = some A ∧
    Within E (fun _ => False) k .nil t t A ∧
    (∀ η us, Good E (fun _ => False) k (sig := .inductive natSig) η us) ∧
    (∀ η us, Good E (fun _ => False) k (sig := .inductive falseSig) η us) ∧
    ∀ η, Good E (fun _ => False) k (sig := .inductive Eq.sig) η fun _ => .succ .zero

/-- A sentence whose proof needs `n` universes of sets is true. No universe level of Lean occurs in this. -/
def Upto (n : Nat) : Prop := ∀ φ, Enough φ n → φ.Holds

end Soulgem

end

namespace Soulgem.C.Fin

/-- An accepted input is a file; its theorems without an `UNPROVED` line are true if they are `Plain` sentences (`File.Sound`). Of other
theorems this does not say that they are proved. -/
theorem image_sound (universes : ∀ n, Upto n) : Claim (Cpu.Performs image) fun _ => True := proof_omitted

end Soulgem.C.Fin

/-! ## Soulgem.C.Fin.image_claim: the conclusion, 834 lines more -/

namespace Metalean.Var

variable {n : Nat}

instance : DecidableEq (Var n) := inferInstanceAs (DecidableEq (Fin n))

end Metalean.Var

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs}

/-- `E[Γ] ⊢ e₁ ≡ e₂ : t`: `e₁` and `e₂` are equal terms of type `t`. `E[Γ] ⊢ e : t` is `E[Γ] ⊢ e ≡ e : t`. -/
judgement Defeq (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Ctx ζ ℓ 0 n → Expr ζ ℓ n → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E[Γ] ⊢ Γ.get v : .sort l
  ──────────────────── var {n} {Γ : Ctx ζ ℓ 0 n} {v : Metalean.Var n} {l}
  E[Γ] ⊢ .var v : Γ.get v

  E[Γ] ⊢ e₁ ≡ e₂ : t
  ──────────────────── symm {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}
  E[Γ] ⊢ e₂ ≡ e₁ : t

  E[Γ] ⊢ e₁ ≡ e₂ : t
  E[Γ] ⊢ e₂ ≡ e₃ : t
  ──────────────────── trans {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ e₃ t}
  E[Γ] ⊢ e₁ ≡ e₃ : t

  ──────────────────── sort {n} {Γ : Ctx ζ ℓ 0 n} {l}
  E[Γ] ⊢ .sort l : .sort (.succ l)

  ──────────────────── const {n nlevels kind} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const kind nlevels)} {ls}
  E[Γ] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : (a₁.block E).indexType a₁.levels s a₁.params is₁ i
  ──────────────────── ind {n} {Γ : Ctx ζ ℓ 0 n} {ι} {a₁ a₂ : IndArgs ζ ℓ n ι} {s is₁ is₂}
  E[Γ] ⊢ a₁.ind s is₁ ≡ a₂.ind s is₂ : .sort (a₁.block E).level{a₁.levels}

  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  ∀ f, E[Γ] ⊢ fs₁ f ≡ fs₂ f : a₁.fieldType E s c fs₁ f
  ──────────────────── ctor {n} {Γ : Ctx ζ ℓ 0 n} {ι} {a₁ a₂ : IndArgs ζ ℓ n ι} {s c fs₁ fs₂}
  E[Γ] ⊢ a₁.ctor s c fs₁ ≡ a₂.ctor s c fs₂ : a₁.ind s (a₁.target E s c fs₁)

  (a₁.block E).ProjAllowed s c f a₁.levels
  a₁.head = a₂.head
  a₁.levels = a₂.levels
  ∀ p, E[Γ] ⊢ a₁.params p ≡ a₂.params p : (a₁.block E).paramType a₁.levels a₁.params p
  E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices
  ──────────────────── proj {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a₁ a₂ : IndArgs ζ ℓ n ι} {s c f maj₁ maj₂} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (Fin.val f) maj₁ ≡ .proj (Fin.val f) maj₂ : a₁.projType E s c maj₁ f

  (a.block E).ProjAllowed s c f a.levels
  ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p
  ∀ j, E[Γ] ⊢ fs j : a.fieldType E s c fs j
  ──────────────────── projCtor {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a : IndArgs ζ ℓ n ι} {s c f fs} (h : Projectible ι s c)
  E[Γ] ⊢ .proj (Fin.val f) (a.ctor s c fs) ≡ fs f : a.projType E s c (a.ctor s c fs) f

  F₁.args.head = F₂.args.head
  F₁.args.levels = F₂.args.levels
  ∀ p, E[Γ] ⊢ F₁.args.params p ≡ F₂.args.params p :
    (F₁.args.block E).paramType F₁.args.levels F₁.args.params p
  F₁.level = F₂.level
  (F₁.args.block E).RecAllowed F₁.level
  ∀ k, E[Γ] ⊢ F₁.motive k ≡ F₂.motive k : F₁.motiveType E k
  ∀ g s c, E[Γ] ⊢ F₁.minor g s c ≡ F₂.minor g s c : F₁.minorType E g s c
  ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : ((F₁.args.grp E k.1).block E).indexType
    (F₁.args.grp E k.1).levels k.2 (F₁.args.grp E k.1).params is₁ i
  E[Γ] ⊢ maj₁ ≡ maj₂ : (F₁.args.grp E k.1).ind k.2 is₁
  ──────────────────── recr {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F₁ F₂ : Eliminator ζ ℓ n ι} {k is₁ is₂ maj₁ maj₂}
  E[Γ] ⊢ F₁.apply k is₁ maj₁ ≡ F₂.apply k is₂ maj₂ :
    Inductive.motiveResult (F₁.motive k) is₁ maj₁

  E[Γ] ⊢ f₁ ≡ f₂ : .forallE t t'
  E[Γ] ⊢ a₁ ≡ a₂ : t
  ──────────────────── app {n} {Γ : Ctx ζ ℓ 0 n} {f₁ f₂ a₁ a₂ t t'}
  E[Γ] ⊢ .app f₁ a₁ ≡ .app f₂ a₂ : t'.inst a₁

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l
  E[Γ.snoc t₁] ⊢ e₁' ≡ e₂' : t'
  ──────────────────── lam {n} {Γ : Ctx ζ ℓ 0 n} {l t₁ t₂ e₁' e₂' t'}
  E[Γ] ⊢ .lam t₁ e₁' ≡ .lam t₂ e₂' : .forallE t₁ t'

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l₁
  E[Γ.snoc t₁] ⊢ t₁' ≡ t₂' : .sort l₂
  ──────────────────── forallE {n} {Γ : Ctx ζ ℓ 0 n} {l₁ l₂ t₁ t₂ t₁' t₂'}
  E[Γ] ⊢ .forallE t₁ t₁' ≡ .forallE t₂ t₂' : .sort (.imax l₁ l₂)

  E[Γ] ⊢ t₁ ≡ t₂ : .sort l
  E[Γ] ⊢ e₁ ≡ e₂ : t₁
  ──────────────────── conv {n} {Γ : Ctx ζ ℓ 0 n} {l e₁ e₂ t₁ t₂}
  E[Γ] ⊢ e₁ ≡ e₂ : t₂

  E[Γ.snoc t] ⊢ e' : t'
  E[Γ] ⊢ e : t
  ──────────────────── beta {n} {Γ : Ctx ζ ℓ 0 n} {e t e' t'}
  E[Γ] ⊢ .app (.lam t e') e ≡ e'.inst e : t'.inst e

  E[Γ] ⊢ v : t
  E[Γ] ⊢ e'.inst v : r
  ──────────────────── zeta {n} {Γ : Ctx ζ ℓ 0 n} {t v r e'}
  E[Γ] ⊢ .letE t v e' ≡ e'.inst v : r

  E[Γ] ⊢ e : .forallE t t'
  ──────────────────── eta {n} {Γ : Ctx ζ ℓ 0 n} {e t t'}
  E[Γ] ⊢ .lam t (.app e.wk (.var (Fin.last n))) ≡ e : .forallE t t'

  ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p
  E[Γ] ⊢ maj : a.ind s is
  ──────────────────── etaStruct {n} {Γ : Ctx ζ ℓ 0 n} {ι}
    {a : IndArgs ζ ℓ n ι} {s c is maj} (h : IsStructure ι s c)
  E[Γ] ⊢ a.rebuild s c maj ≡ maj : a.ind s is

  E[Γ] ⊢ p : .prop
  E[Γ] ⊢ h₁ : p
  E[Γ] ⊢ h₂ : p
  ──────────────────── proofIrrel {n} {Γ : Ctx ζ ℓ 0 n} {p h₁ h₂}
  E[Γ] ⊢ h₁ ≡ h₂ : p

  (F.args.block E).LargeElim
  ∀ p, E[Γ] ⊢ F.args.params p : (F.args.block E).paramType F.args.levels F.args.params p
  ∀ k, E[Γ] ⊢ F.motive k : F.motiveType E k
  ∀ g s c, E[Γ] ⊢ F.minor g s c : F.minorType E g s c
  ∀ f, E[Γ] ⊢ fs f : (F.args.grp E g).fieldType E s c fs f
  E[Γ] ⊢ F.iotaRhs E g s c fs : F.iotaType E g s c fs
  ──────────────────── iota {n} {Γ : Ctx ζ ℓ 0 n} {ι} {F : Eliminator ζ ℓ n ι} {g s c fs}
  E[Γ] ⊢ F.iotaLhs E g s c fs ≡ F.iotaRhs E g s c fs : F.iotaType E g s c fs

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  ──────────────────── quot {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l α₁ α₂ r₁ r₂}
  E[Γ] ⊢ .quot η l α₁ r₁ ≡ .quot η l α₂ r₂ : .sort ((E.get η).quotLevel l)

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ a₁ ≡ a₂ : α₁
  ──────────────────── quotMk {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l α₁ α₂ r₁ r₂ a₁ a₂}
  E[Γ] ⊢ .quotMk η l α₁ r₁ a₁ ≡ .quotMk η l α₂ r₂ a₂ : .quot η l α₁ r₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l₁
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : .sort l₂
  E[Γ] ⊢ f₁ ≡ f₂ : .forallE α₁ β₁.wk
  E[Γ] ⊢ h₁ ≡ h₂ : Quot.compatType (E.get η).eqHead l₂ α₁ r₁ β₁ f₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l₁ α₁ r₁
  ──────────────────── quotLift {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂}
  E[Γ] ⊢ .quotLift η l₁ l₂ α₁ r₁ β₁ f₁ h₁ a₁ ≡
    .quotLift η l₁ l₂ α₂ r₂ β₂ f₂ h₂ a₂ : β₁

  E[Γ] ⊢ α₁ ≡ α₂ : .sort l
  E[Γ] ⊢ r₁ ≡ r₂ : Quot.relType α₁
  E[Γ] ⊢ β₁ ≡ β₂ : Quot.motiveType η l α₁ r₁
  E[Γ] ⊢ f₁ ≡ f₂ : Quot.minorType η l α₁ r₁ β₁
  E[Γ] ⊢ a₁ ≡ a₂ : .quot η l α₁ r₁
  ──────────────────── quotInd {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot}
    {l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂}
  E[Γ] ⊢ .quotInd η l α₁ r₁ β₁ f₁ a₁ ≡ .quotInd η l α₂ r₂ β₂ f₂ a₂ : .app β₁ a₁

  E[Γ] ⊢ α : .sort l₁
  E[Γ] ⊢ r : Quot.relType α
  E[Γ] ⊢ β : .sort l₂
  E[Γ] ⊢ f : .forallE α β.wk
  E[Γ] ⊢ h : Quot.compatType (E.get η).eqHead l₂ α r β f
  E[Γ] ⊢ a : α
  ──────────────────── quotIota {n} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ .init_quot} {l₁ l₂ α r β f h a}
  E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁ α r a) ≡ .app f a : β

  ──────────────────── delta {n nlevels : Nat} {Γ : Ctx ζ ℓ 0 n} {η : Head ζ (.const .def nlevels)} {ls}
  E[Γ] ⊢ .const η ls ≡ (E.get η).defValue{ls}.wkClosed : (E.get η).constType{ls}.wkClosed

end Soulgem.Short

namespace Metalean

open Relation

variable {ζ : Sigs}

inductive Frame (ζ : Sigs) (ℓ n : Nat) where
  | app (a : Expr ζ ℓ n)
  | proj (idx : Nat)
  | recr {ι : IndSig} (F : Eliminator ζ ℓ n ι) (k : ι.Cls) (is : Subst ζ ℓ (ι.ar k) n)
  | quotLift (η : Head ζ .init_quot) (l₁ l₂ : Level ℓ) (α r β f h : Expr ζ ℓ n)
  | quotInd (η : Head ζ .init_quot) (l : Level ℓ) (α r β f : Expr ζ ℓ n)

def Frame.plug {ℓ n : Nat} (e : Expr ζ ℓ n) : Frame ζ ℓ n → Expr ζ ℓ n
  | .app a => .app e a
  | .proj idx => .proj idx e
  | .recr F k is => F.apply k is e
  | .quotLift η l₁ l₂ α r β f h => .quotLift η l₁ l₂ α r β f h e
  | .quotInd η l α r β f => .quotInd η l α r β f e

set_option hygiene false in
notation:65 E " ⊢ " e₁ " ⤳ " e₂:lead => WHRed E e₁ e₂

judgement WHRed (E : Env ζ) {ℓ : Nat} :
    {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ n → Prop where

  E ⊢ e₁ ⤳ e₂
  ──────────────────── frame {n} {e₁ e₂ : Expr ζ ℓ n} (K : Frame ζ ℓ n)
  E ⊢ K.plug e₁ ⤳ K.plug e₂

  ──────────────────── beta {n} {t a : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
  E ⊢ .app (.lam t e') a ⤳ e'.inst a

  ──────────────────── zeta {n} {t v : Expr ζ ℓ n} {e' : Expr ζ ℓ (n + 1)}
  E ⊢ .letE t v e' ⤳ e'.inst v

  ──────────────────── delta {n nlevels : Nat} {η : Head ζ (.const .def nlevels)} {ls}
  E ⊢ .const η (n := n) ls ⤳ (E.get η).defValue{ls}.wkClosed

  ──────────────────── proj {n : Nat} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {f : Fin (ι.nfields s c)}
    {ls : Fin ι.nlevels → Level ℓ} {ps : Subst ζ ℓ ι.nparams n} {fs}
  E ⊢ .proj f.val (.ctor η s c ls ps fs) ⤳ fs f

  ──────────────────── iota {n : Nat} {ι : IndSig} {F : Eliminator ζ ℓ n ι} {g : ι.Grp}
    {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
    {ls : Fin (ι.sigOf g).nlevels → Level ℓ} {ps : Subst ζ ℓ (ι.sigOf g).nparams n}
    {is : Subst ζ ℓ ((ι.sigOf g).nindices s) n} {fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n}
  E ⊢ F.apply ⟨g, s⟩ is (.ctor (F.args.grp E g).head s c ls ps fs) ⤳ F.iotaRhs E g s c fs

  ──────────────────── quotIota {n : Nat} {η : Head ζ .init_quot}
    {l₁ l₁' l₂ : Level ℓ} {α α' r r' β f h a : Expr ζ ℓ n}
  E ⊢ .quotLift η l₁ l₂ α r β f h (.quotMk η l₁' α' r' a) ⤳ f.app a

  ──────────────────── quotIndIota {n : Nat} {η : Head ζ .init_quot}
    {l l' : Level ℓ} {α α' r r' β f a : Expr ζ ℓ n}
  E ⊢ .quotInd η l α r β f (.quotMk η l' α' r' a) ⤳ f.app a

end Metalean

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {ι : IndSig}

namespace IndArgs

variable (a : IndArgs ζ ℓ n ι)

variable (s : Fin ι.nsorts)

abbrev majorPi (E : Env ζ) (a : IndArgs ζ ℓ n ι) (s : Fin ι.nsorts) (l : Level ℓ) : Expr ζ ℓ n :=
  (((a.block E).indexTele a.levels s a.params).snoc
    ((a.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0))).pi (.sort l)

end Metalean.IndArgs

section

universe u v w

namespace List

variable {α : Type u}

protected def sigma {β : α → Type v} (l : List α) (f : ∀ a, List (β a)) : List ((a : α) × β a) :=
  l.flatMap fun a => (f a).map (Sigma.mk a)

end List

end

namespace Soulgem

def RawLevel.subst (ps : List Name) (ls : List RawLevel) : RawLevel → RawLevel
  | zero => zero
  | succ a => succ (a.subst ps ls)
  | max a b => max (a.subst ps ls) (b.subst ps ls)
  | imax a b => imax (a.subst ps ls) (b.subst ps ls)
  | param u => ls.getD (ps.idxOf u) (param u)

def Flags.version : Flags → Version | v310 _ => .v310 | v320 .. => .v320

namespace RawBlock

def params (b : RawBlock) : List Name := (b.types.head?.map (·.params)).getD []

def nparams (b : RawBlock) : Nat := (b.types.head?.map (·.nparams)).getD 0

def ctorsOf (b : RawBlock) (t : Name) : List Ctor := b.ctors.filter fun k => k.induct = t

def flags (b : RawBlock) : Option Flags := b.types.head?.map (·.flags)

/-- Whether its recursor computes on every proof, in format 3.2.0: the flag of its type, if it has only one -/
def isK (b : RawBlock) : Option Bool :=
  b.flags.bind fun | .v320 _ k .. => some (k && b.types.length == 1) | .v310 _ => none

/-- Whether its recursors go into every sort, in format 3.2.0 -/
def isLarge (b : RawBlock) : Option Bool := b.flags.bind fun | .v320 _ _ _ _ l => some l | .v310 _ => none

/-- The level parameters of its recursor `r`: one more than the block has, if it goes into every sort. -/
def recParams (b : RawBlock) (r : Recursor) : List Name :=
  match b.isLarge with
  | some true => r.params.headD .anonymous :: b.params
  | some false => b.params
  | none => r.params

def flagsOf (b : RawBlock) (t : IndType) : Flags :=
  match b.flags, t.flags with
  | some (.v320 i _ _ _ l), .v320 _ _ p e _ => .v320 i (b.isK.getD false) p e l
  | some (.v310 _), .v310 r => .v310 r
  | first, f => first.getD f

/-- The block as it has to be if its records agree: what one repeats of another is computed. -/
def filled (b : RawBlock) : RawBlock where
  types := b.types.map fun t => {
    name := t.name, type := t.type, nindices := t.nindices, isRec := t.isRec
    params := b.params, nparams := b.nparams, nnested := b.nnested, isUnsafe := false, flags := b.flagsOf t
    all := b.types.map (·.name), ctors := (b.ctorsOf t.name).map (·.name) }
  ctors := b.types.flatMap fun t => (b.ctorsOf t.name).mapIdx fun i k => {
    name := k.name, type := k.type, nfields := k.nfields
    params := b.params, nparams := b.nparams, isUnsafe := false, induct := t.name, cidx := i }
  recs := b.recs.map fun r => {
    name := r.name, type := r.type, nindices := r.nindices, nmotives := r.nmotives, nminors := r.nminors
    rules := if b.isLarge = some false then [] else r.rules.map fun x => { ctor := x.ctor, nfields := x.nfields, rhs := x.rhs }
    params := b.recParams r, nparams := b.nparams, isUnsafe := false, k := b.isK.getD r.k, all := b.types.map (·.name) }

structure Agrees (b : RawBlock) : Prop where
  filled : b.filled = b
  recs : b.recs.map (·.name) = recNames (b.types.map (·.name)) b.nnested

end RawBlock

def quotType (v : Version) (c : Name) : Option (List Name × Tree) :=
  let u : RawLevel := .param `u
  let v' : RawLevel := .param `v
  let rel (a b : Nat) : Tree := .pi (.bvar a) (.pi (.bvar b) (.sort .zero))
  let quot (a r : Nat) : Tree := .app (.app (.const `Quot [u]) (.bvar a)) (.bvar r)
  if c = `Quot then
    some ([`u], .pi (.sort u) (.pi (rel 0 1) (.sort (v.quotSort u))))
  else if c = `Quot.mk then
    some ([`u], .pi (.sort u) (.pi (rel 0 1) (.pi (.bvar 1) (quot 2 1))))
  else if c = `Quot.lift then
    some ([`u, `v], .pi (.sort u) (.pi (rel 0 1) (.pi (.sort v') (.pi (.pi (.bvar 2) (.bvar 1))
      (.pi (.pi (.bvar 3) (.pi (.bvar 4) (.pi (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
        (.app (.app (.app (.const `Eq [v']) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
          (.app (.bvar 3) (.bvar 1))))))
        (.pi (quot 4 3) (.bvar 3)))))))
  else if c = `Quot.ind then
    some ([`u], .pi (.sort u) (.pi (rel 0 1) (.pi (.pi (quot 1 0) (.sort .zero))
      (.pi (.pi (.bvar 2) (.app (.bvar 1) (.app (.app (.app (.const `Quot.mk [u]) (.bvar 3))
        (.bvar 2)) (.bvar 0)))) (.pi (quot 3 2) (.app (.bvar 2) (.bvar 0)))))))
  else none

end Soulgem

namespace Soulgem

def distinct : List Lean.Name → Std.HashSet Lean.Name → Bool
  | [], _ => true
  | a :: l, s => !s.contains a && distinct l (s.insert a)

instance (priority := high) (l : List Lean.Name) : Decidable l.Nodup :=
  decidable_of_iff (distinct l ∅ = true) (proof_omitted)

end Soulgem

namespace Soulgem.File

variable (f : File)

def version : Option Version :=
  match f.header.filter (·.1 = "format") with
  | [(_, .obj l)] => match l.filter (·.1 = "version") with
    | [(_, .str s)] => if s = "3.1.0" then some .v310 else if s = "3.2.0" then some .v320 else none
    | _ => none
  | _ => none

end Soulgem.File

namespace Soulgem

def quotKind (c : Name) : QuotKind :=
  if c = `Quot then .type else if c = `Quot.mk then .ctor else if c = `Quot.lift then .lift else .ind

def fixedQuot (v : Version) (q : Const × QuotKind) : Prop :=
  quotType v q.1.name = some (q.1.params, q.1.type) ∧ q.2 = quotKind q.1.name

end Soulgem

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ k : Nat}

namespace IndSig

variable (ι : IndSig)

def classes : List ι.Cls := (none :: (List.finRange ι.ninsts).map some).sigma fun _ => List.finRange _

abbrev Minor := (k : ι.Cls) × Fin ((ι.sigOf k.1).nctors k.2)

def minors : List ι.Minor := ι.classes.sigma fun _ => List.finRange _

theorem mem_classes (k : ι.Cls) : k ∈ ι.classes := proof_omitted

theorem mem_minors (c : ι.Minor) : c ∈ ι.minors := proof_omitted

abbrev nmotives : Nat := ι.classes.length

abbrev nminors : Nat := ι.minors.length

def classPos (k : ι.Cls) : Fin ι.nmotives := ⟨ι.classes.idxOf k, List.idxOf_lt_length_of_mem (ι.mem_classes k)⟩

def minorPos (c : ι.Minor) : Fin ι.nminors := ⟨ι.minors.idxOf c, List.idxOf_lt_length_of_mem (ι.mem_minors c)⟩

abbrev nbefore : Nat := ι.nparams + ι.nmotives + ι.nminors

end IndSig

variable {ι : IndSig} (E) (η : Head ζ (.inductive ι))

abbrev Head.own (ls : Fin ι.nlevels → Level ℓ) : IndArgs ζ ℓ ι.nparams ι := ⟨η, ls, Subst.id⟩

def Head.formerCtx (s : Fin ι.nsorts) : Ctx ζ ι.nlevels 0 (ι.nparams + ι.nindices s) :=
  (E.get η).block.params ++ (E.get η).block.indices s

def Head.formerTerm (s : Fin ι.nsorts) : Expr ζ ι.nlevels 0 :=
  (η.formerCtx E s).lam (((η.own .param).subst (Subst.wkN _)).ind s (Expr.boundVars _ _ 0))

def Head.ctorCtx (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Ctx ζ ι.nlevels 0 (ι.nparams + ι.nfields s c) :=
  (E.get η).block.params ++ (η.own .param).fieldTele E s c

def Head.ctorTerm (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) : Expr ζ ι.nlevels 0 :=
  (η.ctorCtx E s c).lam (((η.own .param).subst (Subst.wkN _)).ctor s c (Expr.boundVars _ _ 0))

section

variable (ls : Fin ι.nlevels → Level ℓ) (u : Level ℓ)

def Head.motiveCtx : Ctx ζ ℓ 0 (ι.nparams + ι.nmotives) :=
  (E.get η).block.params{ls} ++ Ctx.ofTypes fun i : Fin ι.nmotives =>
    ((η.own ls).grp E ι.classes[i.val].1).majorPi E ι.classes[i.val].2 u

def Head.motives : Eliminator ζ ℓ (ι.nparams + ι.nmotives) ι where
  args := (η.own ls).subst (Subst.wkN _)
  level := u
  motive k := .var ((ι.classPos k).natAdd _)
  minor _ _ _ := .prop

def Head.elimCtx : Ctx ζ ℓ 0 ι.nbefore :=
  η.motiveCtx E ls u ++ Ctx.ofTypes fun i : Fin ι.nminors =>
    (η.motives ls u).minorType E ι.minors[i.val].1.1 ι.minors[i.val].1.2 ι.minors[i.val].2

def Head.elim : Eliminator ζ ℓ ι.nbefore ι where
  args := ((η.own ls).subst (Subst.wkN _)).subst (Subst.wkN _)
  level := u
  motive k := .var (((ι.classPos k).natAdd _).castAdd _)
  minor g s c := .var ((ι.minorPos ⟨⟨g, s⟩, c⟩).natAdd _)

def Head.recCtx (k : ι.Cls) : Ctx ζ ℓ 0 (ι.nbefore + ι.ar k + 1) :=
  let a := (η.elim ls u).args.grp E k.1
  (η.elimCtx E ls u ++ (a.block E).indexTele a.levels k.2 a.params).snoc
    ((a.subst (Subst.wkN _)).ind k.2 (Expr.boundVars _ _ 0))

def Head.recTerm (k : ι.Cls) : Expr ζ ℓ 0 :=
  (η.recCtx E ls u k).lam (((η.elim ls u).subst (Subst.wkN (ι.ar k + 1))).apply k
    (fun i => .var ((i.natAdd _).castSucc)) (.var (Fin.last _)))

def Head.ruleTerm (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s)) : Expr ζ ℓ 0 :=
  (η.elimCtx E ls u ++ ((η.elim ls u).args.grp E g).fieldTele E s c).lam
    (((η.elim ls u).subst (Subst.wkN _)).iotaRhs E g s c (Expr.boundVars _ _ 0))

end

def Head.grp (E : Env ζ) (η : Head ζ (.inductive ι)) : (g : ι.Grp) → Head ζ (.inductive (ι.sigOf g))
  | none => η
  | some g => ((E.get η).block.inst g).head

end Metalean

namespace Soulgem

open Metalean

namespace Tree

def apps (f : Tree) (as : List Tree) : Tree := as.foldl app f

end Soulgem.Tree

namespace Soulgem.Tree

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

def RawBlock.rest (b : RawBlock) (t : Tree) : Tree := ((t.cut b.nparams).map Prod.snd).getD (.sort .zero)

end Soulgem

/-! A nested block as a mutual one: every container at parameters that name the block becomes a type of its own. -/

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

end Soulgem.RawBlock

namespace Metalean

variable {ζ : Sigs} {ℓ : Nat}

/-- A step at the head. The major premise of a recursor may be replaced by an equal term: by any if it reads no variable of `N`, and else by the
constructor at its projections. -/
inductive HeadStep (J : TypingRel ζ ℓ) (E : Env ζ) {n : Nat} (Γ : Ctx ζ ℓ 0 n) (N : Var n → Prop) : Expr ζ ℓ n → Expr ζ ℓ n → Prop
  | red {t u} : WHRed E t u → HeadStep J E Γ N t u
  | major {ι} {F : Eliminator ζ ℓ n ι} {k is x y A} : J Γ x y A → x.Only (¬ N ·) ∨ (∃ c, y = (F.args.grp E k.1).rebuild k.2 c x) →
      HeadStep J E Γ N (F.apply k is x) (F.apply k is y)
  | frame {t u} (K : Frame ζ ℓ n) : HeadStep J E Γ N t u → HeadStep J E Γ N (K.plug t) (K.plug u)

/-- By steps at its head, `t` is binders whose domains read no variable of `N`, and then a variable of `N` at arguments that read none, or it reads none. -/
inductive Shown (J : TypingRel ζ ℓ) (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → (Var n → Prop) → Expr ζ ℓ n → Prop
  | free {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {t} : t.Only (¬ N ·) → Shown J E Γ N t
  | pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {A b} : A.Only (¬ N ·) → Shown J E (Γ.snoc A) (Fin.lastCases False N) b → Shown J E Γ N (.forallE A b)
  | type {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {x} {is : Subst ζ ℓ k n} : N x → (∀ i, (is i).Only (¬ N ·)) → Shown J E Γ N ((Expr.var x).apps is)
  | step {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {t u} : HeadStep J E Γ N t u → Shown J E Γ N u → Shown J E Γ N t

inductive ShownCtor (J : TypingRel ζ ℓ) (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → (Var n → Prop) → Expr ζ ℓ n → Prop
  | field {n : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {A b} : Shown J E Γ N A → ShownCtor J E (Γ.snoc A) (Fin.lastCases False N) b → ShownCtor J E Γ N (.forallE A b)
  | result {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {N : Var n → Prop} {x} {is : Subst ζ ℓ k n} : N x → (∀ i, (is i).Only (¬ N ·)) → ShownCtor J E Γ N ((Expr.var x).apps is)

end Metalean

namespace Metalean

variable {ζ : Sigs} {ℓ n : Nat}

namespace IndSig

variable (ι : IndSig)

@[reducible] def flat : IndSig :=
  .mk ι.nlevels ι.nparams ⟨ι.nmotives, fun j => ι.ar ι.classes[j], fun j => (ι.sigOf ι.classes[j].1).nctors ι.classes[j].2,
    fun j => (ι.sigOf ι.classes[j].1).nfields ι.classes[j].2⟩ (fun _ => false) (fun _ => false) false (ninsts := 0) nofun

end IndSig

def Form.cls {K : Type} {α : K → Nat} : {n : Nat} → Form ζ ℓ α n → Option K
  | _, .const => none
  | _, .pi _ φ => φ.cls
  | _, .recur k _ => some k

def IndSig.unflat {ι : IndSig} : ι.flat.Cls → ι.Cls
  | ⟨none, j⟩ => ι.classes[j]

end Metalean

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

def paramVars (np ns : Nat) : List (Expr ζ ℓ (np + ns)) := List.ofFn fun i : Fin np => .var ⟨np - 1 - i.val, by omega⟩

def ownVars (Ss ps : List Name) (np d : Nat) (t : Tree) : Tree :=
  match (List.range Ss.length).find? fun i => decide (t = Tree.ownApp (Ss.getD i .anonymous) ps np d) with
  | some i => .bvar (d + i)
  | none => match t with
    | .app f a => .app (ownVars Ss ps np d f) (ownVars Ss ps np d a)
    | .lam A b => .lam (ownVars Ss ps np d A) (ownVars Ss ps np (d + 1) b)
    | .pi A b => .pi (ownVars Ss ps np d A) (ownVars Ss ps np (d + 1) b)
    | .letE A v b => .letE (ownVars Ss ps np d A) (ownVars Ss ps np d v) (ownVars Ss ps np (d + 1) b)
    | .proj S i e => .proj S i (ownVars Ss ps np d e)
    | t => t

def SameType (J : TypingRel ζ ℓ) (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  Relation.TransGen fun A B => ∃ u, J Γ A B (.sort u)

section

variable (J : TypingRel ζ ι.nlevels) (E : Env ζ) (rd : ∀ {n : Nat}, List (Expr ζ ι.nlevels n) → Tree → Option (Expr ζ ι.nlevels n)) (b : RawBlock)

def ReadsNest (np ns : Nat) {κ : IndSig} (K : Nest) (a : IndArgs ζ ι.nlevels (np + ns) κ) : Prop :=
  K.block.types.length = κ.nsorts ∧ ∀ s : Fin κ.nsorts,
    rd (paramVars np ns ++ List.ofFn fun i : Fin ns => .var (i.natAdd np)) (ownVars b.typeNames b.params np np (K.type s)) =
      some (((a.head.formerTerm E s){a.levels}.wkClosed).apps a.params)

/-- `y` is the mutual block that `b` becomes when each container is replaced by a type of its own, and the block `I` recurses as `y` does. The fields
of `y` are shown to be positive, and no container has a recursor that computes on every proof. -/
structure ReadsMutual (I : Inductive ζ ι) (L : List Nest) (cs : List (List Tree)) (y : Inductive ζ ι.flat) : Prop where
  insts : L.length = ι.ninsts ∧ ∀ (g : Fin ι.ninsts) K, L[g.val]? = some K → ReadsNest E rd b ι.nparams ι.nsorts K (I.inst g)
  wf : BlockWF (ι := ι.flat) J E y
  params : y.params = I.params
  level : y.level = I.level
  types : ∀ (j : Fin ι.nmotives) t, (b.unnestedTypes L)[j.val]? = some t →
    ∃ A, rd (paramVars ι.nparams 0) t.2 = some A ∧ SameType J y.params A ((y.indices j).pi (.sort y.level))
  ctors : ∀ (j : Fin ι.nmotives) (c : Fin (ι.flat.nctors j)), ∃ r, (cs[j.val]?).bind (·[c.val]?) = some r ∧
    rd (paramVars ι.nparams ι.nmotives ++ List.ofFn fun i : Fin ι.nmotives => .var (i.natAdd ι.nparams))
      (ownVars ((b.unnestedTypes L).map (·.1)) b.params ι.nparams ι.nparams r) =
      some ((y.types.tele j c _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j c)))
  forms : ∀ (j : Fin ι.nmotives) c f, (I.forms ι.classes[j].1 ι.classes[j].2 c f).cls = (y.forms none j c f).cls.map IndSig.unflat
  shown : ∀ (j : Fin ι.nmotives) (c : Fin (ι.flat.nctors j)), ShownCtor J E y.ctx (fun v => ι.nparams ≤ v.val)
    ((y.types.tele j c _ le_rfl).pi ((Expr.var ((j.natAdd ι.nparams).castAdd _)).apps (y.types.target j c)))
  noK : ∀ K ∈ L, K.block.isK ≠ some true

/-- `find` gives the record of a type. Lean compares containers with names and kinds of binders and annotations, which the records leave
out. So `b` and each record may have marks in their place (`b'`, `marked`); a record has the same ones through whichever type it is found. -/
def Unnested (find : Name → Option RawBlock) (I : Inductive ζ ι) : Prop :=
  ∃ (marked : RawBlock → RawBlock) (b' : RawBlock) (L : List Nest) (cs : List (List Tree)) (y : Inductive ζ ι.flat),
    (∀ c, ((find c).map marked).map (·.unmark b.mark) = find c) ∧ b'.unmark b.mark = b ∧ b'.Unnests (fun c => (find c).map marked) L cs ∧
      ReadsMutual J E rd b I (L.map (·.unmark b.mark)) (cs.map (·.map (·.unmark b.mark))) y

end

end Soulgem

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ι : IndSig}

def recLevels (ι : IndSig) (nl : Nat) : Option ((Fin ι.nlevels → Level nl) × Level nl) :=
  if h : nl = ι.nlevels + 1 then some (fun i => .param ⟨i.val + 1, by omega⟩, .param ⟨0, by omega⟩)
  else if h : nl = ι.nlevels then some (fun i => .param (i.cast h.symm), .zero)
  else none

def RawBlock.recursive (b : RawBlock) : Prop :=
  ∃ k ∈ b.ctors, ∃ x, k.type.cut (b.nparams + k.nfields) = some x ∧ ∃ t ∈ b.types, t.name ∈ x.1.names

def SmallFields {ι : IndSig} (I : Inductive ζ ι) (s : Fin ι.nsorts) : Prop :=
  ι.nctors s = 1 ∧ ι.nindices s = 0 ∧ ∀ c f, I.types.fieldLevel s c f ≤ I.level

/-- Lean 4.38 lets the recursors go into every sort: never a proposition, or the only type, without containers and with
no constructor, or with one if a flag allows it (`e`). -/
def DataElim {ι : IndSig} (I : Inductive ζ ι) (e : Bool) : Prop :=
  .one ≤ I.level ∨ ι.nsorts = 1 ∧ ι.ninsts = 0 ∧ ∀ s, ι.nctors s = 0 ∨ ι.nctors s = 1 ∧ e = true

def ProofFields {ι : IndSig} (E : Env ζ) (I : Inductive ζ ι) : Prop := ∀ g s c f, (I.group E g).fieldLevel s c f = .zero

/-- The flags of type `s` of the record `b` are the rights of the block. A file of format 3.1.0 has no flags, and every block has all rights. -/
def FlagsOK {ι : IndSig} (E : Env ζ) (I : Inductive ζ ι) (b : RawBlock) (t : IndType) (s : Fin ι.nsorts) : Prop :=
  match t.flags with
  | .v310 _ => (ι.eta s = true ↔ t.isRec = false ∧ SmallFields I s) ∧ (ι.proj s = true ↔ ι.nctors s = 1 ∧ ι.nindices s = 0) ∧ ι.elim = true
  | .v320 i k p e l => ι.eta s = e ∧ ι.proj s = p ∧ ι.elim = l ∧ (e = true → p = true ∧ b.types.length = 1 ∧ t.isRec = false) ∧
      (p = true → SmallFields I s) ∧
      (k = true → I.level = .zero ∧ ι.nctors s = 1 ∧ ∀ c, ι.nfields s c = 0) ∧
      (l = true → DataElim I (e || k)) ∧
      (if i then I.level = .zero ∧ p = false ∧ l = false else I.level = .zero → ProofFields E I)

def beforeVars {ℓ : Nat} (ι : IndSig) : List (Expr ζ ℓ ι.nbefore) :=
  List.ofFn fun i : Fin ι.nbefore => .var ⟨ι.nbefore - 1 - i.val, by omega⟩

def ContainersFixed (E : Env ζ) (I : Inductive ζ ι) : Prop :=
  ∀ (g : Fin ι.ninsts) s i, (((I.group E (some g)).indices s).proj i).Only fun v => v.val < ι.nparams ∨ ι.nparams + ι.nsorts ≤ v.val

end Soulgem

namespace Soulgem.Short

open Metalean

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig}

/-- `term c`: the closed term of the constant `c`, and its number of level parameters. `projects c`: `c` is a type that allows projections. -/
structure Scope (ζ : Sigs) where
  term : Name → Option (Σ k, Expr ζ k 0)
  projects : Name → Bool
  block : Name → Option RawBlock

def level (ps : List Name) : RawLevel → Option (Level ℓ)
  | .zero => some .zero
  | .succ a => (level ps a).map .succ
  | .max a b => (level ps a).bind fun x => (level ps b).map (.max x)
  | .imax a b => (level ps a).bind fun x => (level ps b).map (.imax x)
  | .param u => if h : ps.idxOf u < ℓ then some (.param ⟨ps.idxOf u, h⟩) else none

def readWith (C : Scope ζ) (ps : List Name) (lit : Literal → Option (Expr ζ ℓ 0)) :
    {n : Nat} → List (Expr ζ ℓ n) → Tree → Option (Expr ζ ℓ n)
  | _, _, .atom .. => none
  | _, bv, .bvar i => bv[i]?
  | _, _, .sort l => (level ps l).map .sort
  | _, _, .const c ls => (C.term c).bind fun x => (ls.mapM (level ps)).bind fun us =>
      (atLevels us x).map (·.wkClosed)
  | _, _, .lit l => (lit l).map (·.wkClosed)
  | _, bv, .app f a => (readWith C ps lit bv f).bind fun f' => (readWith C ps lit bv a).map (.app f')
  | _, bv, .lam A b => (readWith C ps lit bv A).bind fun A' => (readWith C ps lit (upBv bv) b).map (.lam A')
  | _, bv, .pi A b => (readWith C ps lit bv A).bind fun A' => (readWith C ps lit (upBv bv) b).map (.forallE A')
  | _, bv, .letE A v b => (readWith C ps lit bv A).bind fun A' => (readWith C ps lit bv v).bind fun v' =>
      (readWith C ps lit (upBv bv) b).map (.letE A' v')
  | _, bv, .proj S i e => if C.projects S then (readWith C ps lit bv e).map (.proj i) else none

def read (C : Scope ζ) (ps : List Name) (bv : List (Expr ζ ℓ n)) (t : Tree) : Option (Expr ζ ℓ n) :=
  if ps.Nodup ∧ ps.length = ℓ then
    readWith C ps (fun l => readWith C ps (fun _ => none) [] (expand l)) bv t
  else none
where
  expand : Literal → Tree
    | .nat n => natTree n
    | .bytes b => Tree.bytesTree b
    | .str s => Tree.strTree s.toList

def recName (b : RawBlock) (k : ι.Cls) : Option Name :=
  (recNames (b.types.map (·.name)) b.nnested)[(ι.classPos k).val]?

inductive Stands (E : Env ζ) (η : Head ζ (.inductive ι)) (b : RawBlock) : Name → (Σ k, Expr ζ k 0) → Prop
  | type {s : Fin ι.nsorts} {t} : b.types[s.val]? = some t → Stands E η b t.name ⟨_, η.formerTerm E s⟩
  | ctor {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {t k} : b.types[s.val]? = some t →
      (b.ctorsOf t.name)[c.val]? = some k → Stands E η b k.name ⟨_, η.ctorTerm E s c⟩
  | recr {k : ι.Cls} {R x} : R ∈ b.recs → recName b k = some R.name → recLevels ι R.params.length = some x →
      Stands E η b R.name ⟨_, η.recTerm E x.1 x.2 k⟩

open Classical in
noncomputable def blockScope (E : Env ζ) (η : Head ζ (.inductive ι)) (b : RawBlock) : Scope ζ where
  term c := if h : ∃ x, Stands E η b c x then some (Classical.choose h) else none
  projects S := b.types.any fun t => t.name == S && t.flags.projects
  block S := if S ∈ b.typeNames then some b else none

def Scope.snoc {sig : Sig} (C : Scope ζ) (D : Scope (ζ.snoc sig)) : Scope (ζ.snoc sig) where
  term c := D.term c <|> (C.term c).map fun x => ⟨x.1, x.2.map (.step .refl)⟩
  projects c := D.projects c || C.projects c
  block c := D.block c <|> C.block c

section

variable (Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ)

section

variable (E : Env ζ) (C : Scope ζ) (b : RawBlock) (I : Inductive ζ ι)

structure ReadsType (s : Fin ι.nsorts) (t : IndType) : Prop where
  nindices : t.nindices = ι.nindices s
  nctors : (b.ctorsOf t.name).length = ι.nctors s
  flags : FlagsOK E I b t s
  type : ∃ f r A, t.type.cut ι.nparams = some (f, r) ∧ read C t.params (paramVars ι.nparams 0) r = some A ∧
    SameType (Defeq E) I.params A ((I.indices s).pi (.sort I.level))
  spelled : ∀ g l, ((t.type.cut ι.nparams).bind fun x => x.2.cut (ι.nindices s)) = some (g, .sort l) →
    read C t.params (paramVars ι.nparams 0) g = some ((I.indices s).pi .prop) ∧ level t.params l = some I.level

/-- Constructor `c` of type `s` is the constructor `k` of the type `t`: the same terms, own types as the variables of the block. -/
structure ReadsCtor (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (t : IndType) (k : Ctor) : Prop where
  nfields : k.nfields = ι.nfields s c
  result : ∃ g as, k.type.cut (ι.nparams + ι.nfields s c) = some (g, Tree.apps (.const t.name (k.params.map .param)) as)
  type : ∃ f r, ∃ Θ : Ctx ζ ι.nlevels 0 ι.nparams, k.type.cut ι.nparams = some (f, r) ∧
    read C k.params [] f = some (Θ.pi .prop) ∧
    read C k.params (paramVars ι.nparams ι.nsorts ++ List.ofFn fun i : Fin ι.nsorts => .var (i.natAdd ι.nparams))
      (ownVars (b.types.map (·.name)) k.params ι.nparams ι.nparams r) =
      some ((I.types.tele s c _ le_rfl).pi ((Expr.var ((s.natAdd ι.nparams).castAdd _)).apps (I.types.target s c)))

end

section

variable (E : Env ζ) (C : Scope ζ) (η : Head ζ (.inductive ι)) (k : ι.Cls) (R : Recursor) (ls : Fin ι.nlevels → Level R.params.length) (u : Level R.params.length)

def ReadsRule (c : Fin ((ι.sigOf k.1).nctors k.2)) (r : Rule) : Prop :=
  ∃ rhs T : Expr ζ R.params.length 0,
    r.nfields = (ι.sigOf k.1).nfields k.2 c ∧ C.term r.ctor = some ⟨_, (η.grp E k.1).ctorTerm E k.2 c⟩ ∧
    read C R.params [] r.rhs = some rhs ∧ E[.nil] ⊢ rhs ≡ η.ruleTerm E ls u k.1 k.2 c : T

/-- The type of the major premise is spelled as a constant at parameters and indices, and these parameters are those
of class `k` before the indices are bound. An index variable in them counts as `False`. -/
def ReadsMajor : Prop :=
  ∃ f T us as js B, R.type.cut (ι.nbefore + ι.ar k) = some (f, .pi (Tree.apps (.const T us) (as ++ js)) B) ∧
    js.length = ι.ar k ∧ ∃ a : IndArgs ζ R.params.length ι.nbefore (ι.sigOf k.1),
      us.mapM (level R.params) = some (List.ofFn a.levels) ∧
      as.mapM (read C R.params (List.replicate (ι.ar k) (.forallE .prop (.var (Fin.last _))) ++ beforeVars ι)) =
        some (List.ofFn a.params) ∧
      ArgsEq (Defeq E) E (η.elimCtx E ls u) a ((η.elim ls u).args.grp E k.1)

structure ReadsRec : Prop where
  nparams : R.nparams = ι.nparams
  nmotives : R.nmotives = ι.nmotives
  nminors : R.nminors = ι.nminors
  nindices : R.nindices = ι.ar k
  levels : recLevels ι R.params.length = some (ls, u)
  major : ReadsMajor Defeq E C η k R ls u
  isK : R.k = true → (E.get η).block.level = .zero ∧ ι.nmotives = 1 ∧ (ι.sigOf k.1).nctors k.2 = 1 ∧ ∀ c, (ι.sigOf k.1).nfields k.2 c = 0
  count : R.rules.length = (ι.sigOf k.1).nctors k.2 ∨ R.rules = [] ∧ R.params.length = ι.nlevels
  rules : ∀ (i : Nat) r, R.rules[i]? = some r → ∃ h, ReadsRule Defeq E C η k R ls u ⟨i, h⟩ r

end

end

def leanIff (v : Version) : RawBlock :=
  let prop : Tree := .sort .zero
  let b := Tree.bvar
  let arrow (i j : Nat) : Tree := .pi (b i) (b j)
  let iff (i j : Nat) : Tree := .app (.app (.const `Iff []) (b i)) (b j)
  let motive : Tree := .pi (iff 1 0) (.sort (.param `u))
  let minor : Tree := .pi (arrow 2 2) (.pi (arrow 2 4)
    (.app (b 2) (.app (.app (.app (.app (.const `Iff.intro []) (b 4)) (b 3)) (b 1)) (b 0))))
  ⟨[⟨⟨`Iff, [], .pi prop (.pi prop prop)⟩, 2, 0, [`Iff], [`Iff.intro], 0, false, false,
      match v with | .v310 => .v310 false | .v320 => .v320 false false true true true⟩],
   [⟨⟨`Iff.intro, [], .pi prop (.pi prop (.pi (arrow 1 1) (.pi (arrow 1 3) (iff 3 2))))⟩, `Iff, 0, 2, 2, false⟩],
   [⟨⟨`Iff.rec, [`u], .pi prop (.pi prop (.pi motive (.pi minor (.pi (iff 3 2) (.app (b 2) (b 0))))))⟩, [`Iff],
      2, 0, 1, 1, [⟨`Iff.intro, 2, .lam prop (.lam prop (.lam motive (.lam minor (.lam (arrow 3 3) (.lam (arrow 3 5)
        (.app (.app (b 2) (b 1)) (b 0)))))))⟩], false, false⟩]⟩

/-- The record `b` states the block `I` over `E`. `E'` and `C'` are the environment and the scope with the block. -/
structure ReadsBlock (Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ) (v : Version) (E : Env ζ) (C : Scope ζ) (b : RawBlock) (x : Σ ι, Inductive ζ ι) : Prop where
  wf : BlockWF (Defeq E) E x.2
  levels : b.params.length = x.1.nlevels
  nparams : b.nparams = x.1.nparams
  ntypes : b.types.length = x.1.nsorts
  nested : b.types.length + b.nnested = x.1.nmotives
  isRec : ∀ t ∈ b.types, (t.isRec = true ↔ b.recursive)
  params : ∀ t, b.types[0]? = some t → ∃ f r, t.type.cut x.1.nparams = some (f, r) ∧
    read C t.params [] f = some (x.2.params.pi .prop)
  types : ∀ (s : Fin x.1.nsorts) t, b.types[s.val]? = some t → ReadsType Defeq E C b x.2 s t ∧
    ∀ (c : Fin (x.1.nctors s)) k, (b.ctorsOf t.name)[c.val]? = some k → ReadsCtor C b x.2 s c t k
  containers : ContainersFixed E x.2
  unnested : Unnested (Defeq E) E (read C b.params) b C.block x.2
  typed : let E' := E.snoc (.inductive x.2)
    let C' := C.snoc (blockScope E' .here b)
    (∀ m ∈ b.members, ∃ t A, C'.term m.name = some ⟨m.params.length, t⟩ ∧ read C' m.params [] m.type = some A ∧
      E'[.nil] ⊢ t : A) ∧
    ∀ R ∈ b.recs, ∃ k ls u, recName b k = some R.name ∧ ReadsRec Defeq E' C' .here k R ls u
  eqName : x.1 = Eq.sig → `Eq ∈ b.names → b.types.head?.map (·.name) = some `Eq
  /-- The fields of Lean's `Iff` are stated as not recursive. -/
  iff : b = leanIff v → ∀ g s c f, x.2.forms g s c f = .const

def quotUnit : Decl := .quot ⟨`Quot, [], .const `Eq []⟩ .type

def declares : Decl → List Name
  | .inductive ts cs rs => RawBlock.names ⟨ts, cs, rs⟩
  | .quot .. => quotNames
  | d => d.names

/-- `u` is what the theory is given of the declaration `d`. `RawBlock.filled` and `ReadsBlock` fix the fields of a block, but for those that
`ReadsBlock.determined` leaves out, such as `isReflexive`. The flags `hasProjections`, `hasEta`, `isK` and `hasLargeElim` are given: each may
be false where Lean allows true. One of the four quotient records may stand for all. Of a plain constant, `all` and the hints are not read. -/
inductive Given (v : Version) : Decl → Decl → Prop
  | axiom {c u} : Given v (.axiom c u) (.axiom c u)
  | def {c x h s l} : Given v (.def c x h s l) (.def c x h s l)
  | opaque {c x u l} : Given v (.opaque c x u l) (.opaque c x u l)
  | thm {c x l} : Given v (.thm c x l) (.thm c x l)
  | quot {c k} : fixedQuot v (c, k) → Given v (.quot c k) quotUnit
  | block {ts cs rs ts' cs' rs'} : ts' ≠ [] → (∀ t ∈ ts, t.flags.version = v) →
      RawBlock.Agrees ⟨ts', cs', rs'⟩ → ts'.Perm ts → cs'.Perm cs → rs'.Perm rs →
      Given v (.inductive ts cs rs) (.inductive ts' cs' rs')

/-- `us` is what the theory is given of the safe declarations of the file. No name is declared twice. -/
structure Units (f : File) (v : Version) (us : List Decl) : Prop where
  version : f.version = some v
  once : (f.decls.flatMap Decl.names).Nodup ∧ (us.flatMap declares).Nodup
  all : ∀ d ∈ f.decls, d.isSafe → d.names ≠ [] → ∃ u ∈ us, Given v d u
  only : ∀ u ∈ us, ∃ d ∈ f.decls, d.isSafe ∧ Given v d u

section

variable (Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ)

inductive EntryOK (E : Env ζ) : {sig : Sig} → Entry ζ sig → Prop
  | axiom {k u} {A : Expr ζ k 0} : E[.nil] ⊢ A : .sort u → EntryOK E (.axiom A)
  | opaque {k X} {A : Expr ζ k 0} : E[.nil] ⊢ X : A → EntryOK E (.opaque A)
  | def {k X} {A : Expr ζ k 0} : E[.nil] ⊢ X : A → EntryOK E (.def A X)
  | quot {η : Head ζ (.inductive Eq.sig)} {old} : (E.get η).block = Eq.block → EntryOK E (.quot η old)
  | inductive {κ : IndSig} {I : Inductive ζ κ} : BlockWF (Defeq E) E I → EntryOK E (.inductive I)

def oneScope (c : Const) (kind : ConstKind) : Scope (ζ.snoc (.const kind c.params.length)) where
  term a := if a = c.name then some ⟨_, .const .here .param⟩ else none
  projects _ := false
  block _ := none

/-- If several blocks state one record, `Classical.choose` picks the same one each time. -/
inductive Adds (v : Version) (E : Env ζ) (C : Scope ζ) : Decl → {sig : Sig} → Entry ζ sig → Scope (ζ.snoc sig) → Prop
  | axiom {c u A} : read C c.params [] c.type = some A → Adds v E C (.axiom c u) (.axiom A) (oneScope c _)
  | def {c x h s l A X} : read C c.params [] c.type = some A → read C c.params [] x = some X →
      Adds v E C (.def c x h s l) (.def A X) (oneScope c _)
  | opaque {c x u l A X} : read C c.params [] c.type = some A → read C c.params [] x = some X → E[.nil] ⊢ X : A →
      Adds v E C (.opaque c x u l) (.opaque A) (oneScope c _)
  | thm {c x l A X} : read C c.params [] c.type = some A → read C c.params [] x = some X → E[.nil] ⊢ X : A →
      E[.nil] ⊢ A : .prop → Adds v E C (.thm c x l) (.opaque A) (oneScope c _)
  | quot {c k} {η : Head ζ (.inductive Eq.sig)} : C.term `Eq = some ⟨_, η.formerTerm E 0⟩ →
      Adds v E C (.quot c k) (.quot η v.legacy) ⟨quotTerm (E.snoc (.quot η v.legacy)) .here, fun _ => false, fun _ => none⟩
  | block {ts cs rs} (h : ∃ x, ReadsBlock Defeq v E C ⟨ts, cs, rs⟩ x) :
      Adds v E C (.inductive ts cs rs) (.inductive (Classical.choose h).2)
        (blockScope (E.snoc (.inductive (Classical.choose h).2)) .here ⟨ts, cs, rs⟩)

inductive Built (v : Version) : {ζ : Sigs} → Env ζ → Scope ζ → List Decl → Prop
  | nil : Built v .nil ⟨fun _ => none, fun _ => false, fun _ => none⟩ []
  | snoc {ζ : Sigs} {E : Env ζ} {C : Scope ζ} {us d sig} {e : Entry ζ sig} {D} :
      Built v E C us → d ∉ us → Adds Defeq v E C d e D → EntryOK Defeq E e → Built v (E.snoc e) (C.snoc D) (d :: us)

end

def Closed (S : List Decl) : Prop := ∀ u ∈ S, ∀ a ∈ u.uses, ∃ w ∈ S, a ∈ declares w

/-- The safe declarations use only safe declarations, and those of each closed set make up an environment of the type
theory in some order, each theorem and opaque constant with its proof. -/
def TypedOver (Defeq : ∀ {ζ : Sigs}, Env ζ → ∀ {ℓ : Nat}, TypingRel ζ ℓ) (f : File) : Prop :=
  ∃ v us, Units f v us ∧ Closed us ∧ ∀ S ⊆ us, Closed S →
    ∃ (ζ : Sigs) (E : Env ζ) (C : Scope ζ) (ds : List Decl), Built Defeq v E C ds ∧ ∀ u, u ∈ ds ↔ u ∈ S

end Soulgem.Short

namespace Soulgem.Short

open Metalean

def Typed (f : File) : Prop := TypedOver @Defeq f

end Soulgem.Short

/-! ## Soulgem.C.Fin.image_claim: the assumptions and the statement, 5 lines more -/

namespace Soulgem.C.Fin

/-- The same, and each safe declaration of an accepted file has a derivation in the type theory. A theorem counts as proved only if no
`UNPROVED` line names it. -/
theorem image_claim (universes : ∀ n, Upto n) : Claim (Cpu.Performs image) Short.Typed := proof_omitted

end Soulgem.C.Fin

/-! ## Soulgem.Upto.of_chain: the assumptions and the statement, 70 lines more -/

@[expose] public noncomputable section

universe u

namespace Metalean

inductive PSet : Type (u + 1)
  | mk (α : Type u) (A : α → PSet)

namespace PSet

def Equiv : PSet.{u} → PSet.{u} → Prop
  | mk _ A, mk _ B => (∀ a, ∃ b, Equiv (A a) (B b)) ∧ ∀ b, ∃ a, Equiv (A a) (B b)

theorem Equiv.refl : ∀ x, Equiv x x
  := proof_omitted

theorem Equiv.symm : ∀ {x y}, Equiv x y → Equiv y x
  := proof_omitted

theorem Equiv.trans : ∀ {x y z}, Equiv x y → Equiv y z → Equiv x z
  := proof_omitted

instance setoid : Setoid PSet := ⟨Equiv, Equiv.refl, Equiv.symm, Equiv.trans⟩

end PSet

def ZFSet : Type (u + 1) := Quotient PSet.setoid.{u}

namespace ZFSet

def rep (x : ZFSet.{u}) : PSet.{u} := (Quotient.exists_rep x).choose

def range {ι : Type u} (f : ι → ZFSet.{u}) : ZFSet.{u} := .mk _ (.mk ι fun i => (f i).rep)

theorem exists_range (x : ZFSet.{u}) : ∃ (ι : Type u) (f : ι → ZFSet.{u}), range f = x := proof_omitted

def Index (x : ZFSet.{u}) : Type u := (exists_range x).choose

def elem (x : ZFSet.{u}) : x.Index → ZFSet.{u} := (exists_range x).choose_spec.choose

instance : Membership ZFSet ZFSet := ⟨fun x y => ∃ i, x.elem i = y⟩

variable {x y z : ZFSet.{u}}

instance : CoeSort ZFSet.{u} (Type (u + 1)) := ⟨fun x => {y // y ∈ x}⟩

instance : HasSubset ZFSet := ⟨fun x y => ∀ ⦃z⦄, z ∈ x → z ∈ y⟩

def image (f : ZFSet.{u} → ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} := range fun i => f (x.elem i)

def powerset (x : ZFSet.{u}) : ZFSet.{u} :=
  range fun s : x.Index → Prop => range fun i : {i // s i} => x.elem i.val

def sUnion (x : ZFSet.{u}) : ZFSet.{u} := range fun p : (i : x.Index) × (x.elem i).Index => (x.elem p.1).elem p.2

@[inherit_doc] scoped prefix:110 "⋃₀ " => sUnion

instance : EmptyCollection ZFSet := ⟨range (ι := PEmpty) nofun⟩

instance : Singleton ZFSet ZFSet := ⟨fun x => range fun _ : PUnit => x⟩

end Metalean.ZFSet

end

section

universe u

namespace Metalean.ZFSet

variable {n : Nat}

noncomputable def numeral : Nat → ZFSet
  | 0 => ∅
  | n + 1 => {numeral n}

end Metalean.ZFSet

end

section

universe u v

namespace Metalean.ZFSet

noncomputable def omega : ZFSet.{u} := range fun n : ULift.{u} Nat => numeral n.down

structure IsUniverse (U : ZFSet.{u}) : Prop where
  omega : omega ∈ U
  trans : ∀ {x y}, x ∈ U → y ∈ x → y ∈ U
  powerset : ∀ {x}, x ∈ U → powerset x ∈ U
  sUnion : ∀ {x}, x ∈ U → ⋃₀ x ∈ U
  image : ∀ {x} {f : ZFSet → ZFSet}, x ∈ U → (∀ y ∈ x, f y ∈ U) → image f x ∈ U

end ZFSet

open ZFSet

/-- Universes `U 0 ⊆ U 1 ⊆ ...`, the first `n` of them each a member of the next. -/
def UniverseChain (n : Nat) : Prop :=
  ∃ U : Nat → ZFSet.{u}, (∀ i, IsUniverse (U i)) ∧ (∀ i, U i ⊆ U (i + 1)) ∧ ∀ i < n, U i ∈ U (i + 1)

end Metalean

end

section

universe u

namespace Soulgem

open Metalean ZFSet Filter

/-- Lean proves `Upto n` from a chain of `n + 1` universes, at any level `u` that has one (`UniverseChain.zero`, `UniverseChain.succ`). -/
theorem Upto.of_chain {n : Nat} (h : UniverseChain.{u} n) : Upto n := proof_omitted

end Soulgem

end

/-! ## Soulgem.File.Sound.no_false: the assumptions and the statement, 8 lines more -/

namespace Soulgem

open File

variable {f : File}

def absurdTree : Tree := .pi (.sort .zero) (.bvar 0)

/-- In a sound file, a proof of `∀ p : Prop, p` is unproved. -/
theorem File.Sound.no_false (h : f.Sound) {d : Decl} (hd : d ∈ f.decls) {t : Name}
    (hp : d.Proves t absurdTree) : f.Unproved t := proof_omitted

end Soulgem
