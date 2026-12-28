/-
The theorems about the program `bin/soulgem`, without proofs, and every definition that their meaning depends on.

The names in a theorem of a file mean what the file declares. Of a run that does not end with 0, only the complete lines `TRUE` and
`ACCEPT` are known to hold, as far as `write` has reported them as written. The input is standard input or, if the command names one file,
that file. It is not stated that a correct file is accepted. Every run ends (`image_ends`), as long as Linux lets the program go on:
it stands still while it is stopped, while nobody takes its output, while the file system of its input does not answer, or while `wait4` waits for a child from before the start. How a run ends is
open: with any exit code, or by a crash. So is how long it takes. `Performs` and `Ends` describe the processor and Linux, and no theorem compares
them with a machine.

Unsafe and partial declarations are not checked; what they declare counts as `Unproved`. A file may have axioms of its own and be accepted;
what needs them counts as `Unproved` too. The proof uses about 1,000,000 of Lean's universes. The program is made to
end with 2 if a file may need more, but no theorem says that it does. `Own.Typed` is about the typing rules in this
file (`LeanRules`). They allow a little more than Lean 4.38, for example `D : Prop | mk : True ∧ D → Nat → D`, and no theorem compares them
with what a version of Lean accepts. `image_sound` is `image_claim` without these rules. That a theorem of a file is true is stated only
if its type is literally a `Plain` sentence, which has no constants but `False`, `Eq`, `Nat`, `Nat.zero`, `Nat.succ` and `Nat.rec`, and the file
declares those in it as Lean does (`usual`). Of another theorem, for example
one with `+`, it is stated that the rules type its proof. A file of the format 3.1.0 is read by the rules of Lean 4.26 to 4.37, also if an older version wrote it.

theorem image_sound : Claim (Cpu.Performs image) fun _ => True := proof_omitted
theorem image_claim : Claim (Cpu.Performs image) Own.Typed := proof_omitted
theorem image_ends : Cpu.Ends image := proof_omitted
theorem File.Sound.no_false (h : f.Sound) {d : Decl} (hd : d ∈ f.decls) {t : Name}
    (hp : d.Proves t absurdTree) : f.Unproved t := proof_omitted

The text defines no notation but `proof_omitted` and gives none of Lean's another meaning.
characters beyond ASCII: « (ab) » (bb) × (d7) · (b7) → (2192) α (3b1) σ (3c3) ← (2190) ≠ (2260) ∧ (2227) ∈ (2208) ∃ (2203) ⟨ (27e8) ⟩ (27e9) ∀ (2200) ∨ (2228) Γ (393) ρ (3c1) ¬ (ac) ≤ (2264) ∣ (2223) φ (3c6) ∉ (2209) ↔ (2194) ⊕ (2295) ⊆ (2286) ∅ (2205) ∪ (222a) β (3b2) Δ (394) γ (3b3) ⱼ (2c7c) ≡ (2261) Θ (398) ₀ (2080)

This file compiles with nothing but Lean's own library: `lean STATEMENT.lean`, with the Lean that `lean-toolchain` names; 4.37 is too old. `tools/show.py` compares it with the proof, definition by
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

namespace LeanRules.Term end LeanRules.Term
namespace LeanRules end LeanRules
namespace Laws end Laws
namespace Soulgem.File end Soulgem.File

/-! ## Soulgem.C.Fin.image_sound: the conclusion, 1322 lines -/

namespace Soulgem

abbrev Bytes := List UInt8

/-- A name is a list of components: `«a.b»` and `a.b` differ. -/
abbrev Name := Lean.Name

/-- The literals of the export format, under the keys `natVal`, `strVal` and `byteArrayVal`. -/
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

/-! JSON (RFC 8259) without fractions and exponents. -/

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

namespace Soulgem

def Literal.names : Literal → List Name
  | .nat k => number (k ≠ 0)
  | .bytes b => [`ByteArray.mk, `Array.mk, `UInt8, `List.nil] ++ if b = [] then [] else [`List.cons, `UInt8.ofNat] ++ number (b.any (· ≠ 0))
  | .str s => [`String.ofList, `List.nil, `Char] ++ if s = "" then [] else [`List.cons, `Char.ofNat] ++ number (s.toList.any (·.toNat ≠ 0))
where
  number (positive : Bool) := if positive then [`Nat.zero, `Nat.succ] else [`Nat.zero]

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

/-- `False`, `Nat`, `Eq`, `Iff`, `Nonempty`, `Quot`, `Quot.mk` and the three axioms. `v`: the level parameter, `q`: the sort of `Quot`. -/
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

/-- If the file declares `c`, then as `usual` does, for one of two sorts `q`. -/
def Usual (c : Name) : Prop :=
  ∀ d ∈ f.decls, c ∈ d.names → ∃ s v q, (q = .param v ∨ q = .max (.succ .zero) (.param v)) ∧
    stated d = some s ∧ s ∈ usual v q

/-- `a` is one of the three axioms; it and what its type names are declared as in `usual`. -/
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

/-- No constant of `d` is unsafe or partial. -/
def Decl.isSafe : Decl → Bool
  | .axiom _ u | .opaque _ _ u _ => !u
  | .def _ _ _ s _ => (s matches .safe)
  | .inductive ts cs rs => !(ts.any (·.isUnsafe) || cs.any (·.isUnsafe) || rs.any (·.isUnsafe))
  | .thm .. | .quot .. => true

namespace File

variable (f : File)

/-- `a` is declared in a declaration that is not safe, or it needs an axiom that is not `Standard`. -/
def Unproved (a : Name) : Prop :=
  (∃ d ∈ f.decls, a ∈ d.names ∧ d.isSafe = false) ∨ ∃ x, f.Needs a x ∧ f.IsAxiom x ∧ ¬ f.Standard x

/-- What the file proves is true, unless it is `Unproved`, if its type is literally the raw term of a `Plain` sentence and the constants in
it are declared as in `usual`. -/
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

/-- The parity and the adjust flag are left out; no instruction here reads them. -/
structure Flags where
  (cf zf sf of : Bool)
deriving DecidableEq

/-- `mem`: the bytes that are known. `pc`: the address behind the instruction, until a jump changes it. -/
structure State where
  reg : Reg → Word
  flags : Flags
  mem : Word → Option UInt8
  pc : Word

/-- `deny`: where no read (`false`) or no write (`true`) succeeds. The others are results that are left open here (`flags`, `word`)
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

/-- `w`: operand size. A destination `d` stands before the sources. In `jmp` and `call` an immediate is a distance. -/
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
  | .tzcnt w d s => -- the flags are left open, and for 0 also `d`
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

/-- The stack and branch instructions are read without prefixes 66 and 67. -/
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

/-- One-byte opcodes that are refused with a prefix 66 (`byte`) or 67 (`alone`). -/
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

/-- The program in memory, and at `rsp` the number of arguments and a pointer to each. What else is in memory is open. -/
structure Loads (img : Bytes) (e : Elf) (args : List Bytes) (s : State) : Prop where
  image : Has s.mem e.base img
  count : ∃ bs, bs.length = 8 ∧ le bs = args.length ∧ Has s.mem (s.reg 4) bs
  each : ∀ i a, args[i]? = some a → 0 ∉ a ∧ ∃ bs, bs.length = 8 ∧ Has s.mem ((s.reg 4).plus (8 * i + 8)) bs ∧ Has s.mem (.ofNat 64 (le bs)) (a ++ [0])
  pc : s.pc = e.entry

end Soulgem.Cpu

end

/-! What a program does under Linux on this processor, for programs with one pipe and one memory file.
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

/-- The first process is at place 0. `args`: the command line, the program's name first. `opened`: `open` has answered 0, so
what `pread64` reads at 0 is the file that the second word names. `file`: the number of the memory file; what is in it is open. `reported`: the bytes that `write` has reported as written. `failed`: one such `write` has answered an error. -/
structure Kernel where
  procs : List Proc
  args : List Bytes := []
  opened : Bool := false
  pipe : Option Pipe := none
  file : Option Nat := none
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

/-- The first process may put the file that the command names in the place of descriptor 0, before it has read, made the pipe or forked. -/
def Kernel.Fresh (k : Kernel) : Prop := k.reads = [] ∧ k.pipe.isNone ∧ k.procs.length = 1

/-- A call for the memory file or for descriptor 0: the answer is open, and so are the `n` bytes at `rsi` afterwards. -/
def FileCall (n : Nat) (next : Word → Kernel) : Prop :=
  let s := p.cpu
  if Writable e s.mem s.rsi n then ∃ bs a s', bs.length = n ∧ Returns s s' a (fill s.mem s.rsi bs) ∧ c = .on { p with cpu := s' } (next a)
  else c = .wild

/-- `open` for reading and with O_NONBLOCK, of the file that the command names. If the answer is 0, descriptor 0 is this file. -/
def OpenInput : Prop :=
  if k.Fresh ∧ p.cpu.rsi = 0x800 ∧ ∃ name path, k.args = [name, path] ∧ Has p.cpu.mem p.cpu.rdi (path ++ [0]) then
    FileCall e p c 0 fun a => { k with opened := k.opened || a == 0 }
  else c = .wild

/-- With one word on the command line the input is standard input, with two the file that the second names. Any other read is `wild`. -/
def ReadInput : Prop :=
  let s := p.cpu
  if (k.args.length = 1 ∨ k.opened) ∧ s.rdi = 0 ∧ Writable e s.mem s.rsi s.rdx.toNat then
    ∃ got rest a s', got.length + rest.length ≤ s.rdx.toNat ∧ Returns s s' a (fill s.mem s.rsi (got ++ rest)) ∧
      ((a = .ofNat 64 got.length ∧ c = .on { p with cpu := s' } { k with reads := k.reads ++ [⟨s.r10.toNat, s.rdx.toNat, got⟩] })
        ∨ (isError a ∧ c = .on { p with cpu := s' } k))
  else c = .wild

/-- Fresh memory, or with no access rights a guard; the flags are PRIVATE, ANONYMOUS, NORESERVE, STACK and FIXED_NOREPLACE. -/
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

/-- `memfd_create`, by the first process after `pipe` and at most once answered with a number. It is neither 0 nor 1, for `pipe` took these if they were free;
nor can `pipe` get the number of a file that was closed. -/
def MakeFile : Prop :=
  if i = 0 ∧ k.file.isNone ∧ k.pipe.isSome then FileCall e p c 0 fun a => if isError a then k else { k with file := some a.toNat }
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

/-- `exit_group`. After a failed `write`, a first process that ends with 0 may leave any output. The answer may be an error. -/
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
  | 2 => OpenInput e k p c -- open
  | 3 => if s.rdi = 0 ∧ k.Fresh ∨ k.file = some s.rdi.toNat then FileCall e p c 0 fun _ => k else c = .wild -- close
  | 18 => if k.file = some s.rdi.toNat then FileCall e p c 0 fun _ => k else c = .wild -- pwrite64
  | 17 => -- pread64
    if s.rdi = 0 then if (k.ends 0).isNone then ReadInput e k p c else c = .wild
    else if k.file = some s.rdi.toNat then FileCall e p c s.rdx.toNat fun _ => k else c = .wild
  | 22 => MakePipe e k i p c -- pipe
  | 57 => Fork k i p c -- fork
  | 61 => Wait k i p c -- wait4
  | 231 => Leave k i p c -- exit_group
  | 319 => MakeFile e k i p c -- memfd_create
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
  | start {e : Elf} {args : List Bytes} {s : State} : elf? img = some e → Loads img e args s → Leads img (.live { procs := [{ cpu := s }], args })
  | step {e : Elf} {k : Kernel} {w : Moment} : elf? img = some e → Leads img (.live k) → Moves img e k w → Leads img w

/-- `x` is the run of the program up to some moment; its output is what `write` has reported as written, and
open if it ends with 0 after a failed `write`. If `wild` can be reached, every `x` is, and `Claim` fails. So `Claim` also says
where `x.reads` come from: standard input if the command has one word, the file that the second word names if it has two. -/
def Performs (img : Bytes) (x : Run) : Prop :=
  (∃ k, Leads img (.live k) ∧ x = k.run) ∨ Leads img .wild

end Soulgem.Cpu

end

namespace Soulgem.X86

def bytesOf : Nat → Nat → List UInt8
  | _, 0 => []
  | N, n + 1 => UInt8.ofNat N :: bytesOf (N >>> 8) n

end Soulgem.X86

namespace Soulgem.C.Fin

/-- The program. Its bytes are left out here, and of these empty ones the three theorems about it are false. In the proof they are those of the
file `bin/soulgem`: `show.py` prints their length and hash, and `check.py` compares the hash with the file. -/
def image : Bytes := List.append (X86.bytesOf (nat_lit 0) (nat_lit 0)) (X86.bytesOf (nat_lit 0) (nat_lit 0))

end Soulgem.C.Fin

/-! ## Soulgem.C.Fin.image_sound: the assumptions and the statement, 5 lines more -/

namespace Soulgem.C.Fin

/-- An accepted input is a file; its theorems without an `UNPROVED` line are true if they are `Plain` sentences and the
constants in them are declared as in `usual` (`File.Sound`). Of other theorems this does not say that they are proved. -/
theorem image_sound : Claim (Cpu.Performs image) fun _ => True := proof_omitted

end Soulgem.C.Fin

/-! ## Soulgem.C.Fin.image_claim: the conclusion, 1126 lines more -/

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

end

namespace Soulgem

deriving instance DecidableEq for Literal, RawLevel, Tree, Const, Flags, IndType, Ctor, Rule, Recursor

def RawLevel.subst (ps : List Name) (ls : List RawLevel) : RawLevel → RawLevel
  | zero => zero
  | succ a => succ (a.subst ps ls)
  | max a b => max (a.subst ps ls) (b.subst ps ls)
  | imax a b => imax (a.subst ps ls) (b.subst ps ls)
  | param u => ls.getD (ps.idxOf u) (param u)

inductive Version
  | v310
  | v320
deriving DecidableEq

def Version.legacy (v : Version) : Bool := v == .v310

def Version.quotSort (v : Version) (u : RawLevel) : RawLevel :=
  if v.legacy then u else .max (.succ .zero) u

def Flags.version : Flags → Version | v310 _ => .v310 | v320 .. => .v320

structure RawBlock where
  types : List IndType
  ctors : List Ctor
  recs : List Recursor
deriving DecidableEq

def recNames (types : List Name) (nnested : Nat) : List Name :=
  types.map (·.str "rec") ++
    (List.range nnested).map fun i => (types.headD .anonymous).str s!"rec_{i + 1}"

namespace RawBlock

def params (b : RawBlock) : List Name := (b.types.head?.map (·.params)).getD []

def nparams (b : RawBlock) : Nat := (b.types.head?.map (·.nparams)).getD 0

def nnested (b : RawBlock) : Nat := (b.types.head?.map (·.nnested)).getD 0

def members (b : RawBlock) : List Const :=
  b.types.map (·.toConst) ++ b.ctors.map (·.toConst) ++ b.recs.map (·.toConst)

def names (b : RawBlock) : List Name :=
  b.types.map (·.name) ++ b.ctors.map (·.name) ++ recNames (b.types.map (·.name)) b.nnested

def ctorsOf (b : RawBlock) (t : Name) : List Ctor := b.ctors.filter fun k => k.induct = t

def flags (b : RawBlock) : Option Flags := b.types.head?.map (·.flags)

/-- Whether its recursor computes on every proof, in format 3.2.0: the flag of its type, if it has only one -/
def isK (b : RawBlock) : Option Bool :=
  b.flags.bind fun | .v320 _ k .. => some (k && b.types.length == 1) | .v310 _ => none

/-- Whether its recursors go into every sort, in format 3.2.0 -/
def isLarge (b : RawBlock) : Option Bool := b.flags.bind fun | .v320 _ _ _ _ l => some l | .v310 _ => none

/-- The level parameters of its recursor `r`. The flags of format 3.2.0 say how many; in format 3.1.0 they are as stated. -/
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

def quotNames : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]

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

/-! The safe declarations of a file as a theory is given them. -/

namespace Soulgem.Short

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

def quotUnit : Decl := .quot ⟨`Quot, [], .const `Eq []⟩ .type

def declares : Decl → List Name
  | .inductive ts cs rs => RawBlock.names ⟨ts, cs, rs⟩
  | .quot .. => quotNames
  | d => d.names

/-- `u` is what the theory is given of the declaration `d`. `RawBlock.filled` and `ReadsBlock` bound the fields of a block and do not fix
them all. Free are, for example, `isReflexive`, `isImpredicative` of a proposition whose fields are all proofs, rights that a record does
not claim, how the recursors are spelled, and, since names of binders are dropped, whether a container that occurs twice counts once or
twice in `numNested` and in the recursors. One of the four quotient records may stand for all. Of a plain constant, `all` and the hints are
not read. -/
inductive Given (v : Version) : Decl → Decl → Prop
  | axiom {c u} : Given v (.axiom c u) (.axiom c u)
  | def {c x h s l} : Given v (.def c x h s l) (.def c x h s l)
  | opaque {c x u l} : Given v (.opaque c x u l) (.opaque c x u l)
  | thm {c x l} : Given v (.thm c x l) (.thm c x l)
  | quot {c k} : fixedQuot v (c, k) → Given v (.quot c k) quotUnit
  | block {ts cs rs ts' cs' rs'} : ts' ≠ [] → (∀ t ∈ ts, t.flags.version = v) →
      RawBlock.Agrees ⟨ts', cs', rs'⟩ → ts'.Perm ts → cs'.Perm cs → rs'.Perm rs →
      Given v (.inductive ts cs rs) (.inductive ts' cs' rs')

/-- `us` is what the theory is given of the safe declarations of the file. No name is declared twice. An inductive record that declares
nothing is left out. -/
structure Units (f : File) (v : Version) (us : List Decl) : Prop where
  version : f.version = some v
  once : (f.decls.flatMap Decl.names).Nodup ∧ (us.flatMap declares).Nodup
  all : ∀ d ∈ f.decls, d.isSafe → d.names ≠ [] → ∃ u ∈ us, Given v d u
  only : ∀ u ∈ us, ∃ d ∈ f.decls, d.isSafe ∧ Given v d u

def Closed (S : List Decl) : Prop := ∀ u ∈ S, ∀ a ∈ u.uses, ∃ w ∈ S, a ∈ declares w

end Soulgem.Short

namespace Soulgem.Tree

def names : Tree → Set Name
  | atom _ A => A.names
  | bvar _ | sort _ | lit _ => ∅
  | const c _ => {c}
  | app f a => f.names ∪ a.names
  | lam A b | pi A b => A.names ∪ b.names
  | letE A v b => A.names ∪ v.names ∪ b.names
  | proj S _ e => {S} ∪ e.names

def apps (f : Tree) (as : List Tree) : Tree := as.foldl app f

end Soulgem.Tree

/-! Terms without their first binders. -/

namespace Soulgem

def Tree.cut : Nat → Tree → Option (Tree × Tree)
  | 0, t => some (.sort .zero, t)
  | k + 1, .pi A b => (b.cut k).map fun x => (.pi A x.1, x.2)
  | _ + 1, _ => none

/-- `t` without the parameters of the block `b`. -/
def RawBlock.rest (b : RawBlock) (t : Tree) : Tree := ((t.cut b.nparams).map Prod.snd).getD (.sort .zero)

end Soulgem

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

end Soulgem

/-! A nested block as a mutual one: every container at parameters that name the block becomes a type of its own. -/

namespace Soulgem.RawLevel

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

/-- The name of the first recursor. Neither the constructors nor earlier declarations have it, so its projections can serve as marks:
`.proj b.mark k t` stands for `t` with something that the records leave out, the name or kind of a binder, at its type, or an annotation. -/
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

namespace Soulgem

def RawBlock.recursive (b : RawBlock) : Prop :=
  ∃ k ∈ b.ctors, ∃ x, k.type.cut (b.nparams + k.nfields) = some x ∧ ∃ t ∈ b.types, t.name ∈ x.1.names

end Soulgem

/-! Typing rules of Lean 4.38 and, with the switch `older`, of Lean 4.26 to 4.37, after the
published documentation and, where that is silent, after tests with Lean or by our own choice. -/

section

set_option autoImplicit false

namespace LeanRules

open Lean (Name)

inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (i : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace Level

def eval (v : Nat → Nat) : Level → Nat
  | zero => 0
  | succ l => l.eval v + 1
  | max a b => Nat.max (a.eval v) (b.eval v)
  | imax a b => if b.eval v = 0 then 0 else Nat.max (a.eval v) (b.eval v)
  | param i => v i

def inst (ls : List Level) : Level → Level
  | zero => zero
  | succ l => succ (l.inst ls)
  | max a b => max (a.inst ls) (b.inst ls)
  | imax a b => imax (a.inst ls) (b.inst ls)
  | param i => ls[i]?.getD (param i)

def Scoped (univs : Nat) : Level → Prop
  | zero => True
  | succ l => l.Scoped univs
  | max a b | imax a b => a.Scoped univs ∧ b.Scoped univs
  | param i => i < univs

def LE (a b : Level) : Prop := ∀ v, a.eval v ≤ b.eval v

def AlwaysProp (l : Level) : Prop := ∀ v, l.eval v = 0

def NeverProp (l : Level) : Prop := ∀ v, l.eval v ≠ 0

def params (univs : Nat) : List Level := (List.range univs).map param

end Level

def LevelsEquiv (ls ls' : List Level) : Prop := ∀ v, ls.map (·.eval v) = ls'.map (·.eval v)

inductive Literal where
  | nat (n : Nat)
  | str (s : String)
  | bytes (bs : List UInt8)
  deriving DecidableEq, Repr, Inhabited

inductive Term where
  | var (i : Nat)
  | sort (l : Level)
  | const (c : Name) (ls : List Level)
  | app (f a : Term)
  | lam (A b : Term)
  | pi (A B : Term)
  | letE (A e b : Term)
  | proj (T : Name) (i : Nat) (s : Term)
  | lit (l : Literal)
  deriving DecidableEq, Repr, Inhabited

/-- Entry 0 is the innermost variable; entry `i` lives in the context of the entries after it. -/
abbrev Ctx := List Term

/-- Entry 0 is the outermost binder; entry `i` lives in the context of the entries before it. -/
abbrev Tele := List Term

namespace Term

/-- Inserts `m` variables below the `k` innermost ones. -/
def shift (m : Nat) (k : Nat) : Term → Term
  | var i => if i < k then var i else var (i + m)
  | sort l => sort l
  | const c ls => const c ls
  | app f a => app (f.shift m k) (a.shift m k)
  | lam A b => lam (A.shift m k) (b.shift m (k + 1))
  | pi A B => pi (A.shift m k) (B.shift m (k + 1))
  | letE A e b => letE (A.shift m k) (e.shift m k) (b.shift m (k + 1))
  | proj T i s => proj T i (s.shift m k)
  | lit l => lit l

def up (σ : Nat → Term) : Nat → Term
  | 0 => var 0
  | i + 1 => (σ i).shift 1 0

def subst (σ : Nat → Term) : Term → Term
  | var i => σ i
  | sort l => sort l
  | const c ls => const c ls
  | app f a => app (f.subst σ) (a.subst σ)
  | lam A b => lam (A.subst σ) (b.subst (up σ))
  | pi A B => pi (A.subst σ) (B.subst (up σ))
  | letE A e b => letE (A.subst σ) (e.subst σ) (b.subst (up σ))
  | proj T i s => proj T i (s.subst σ)
  | lit l => lit l

/-- `as` replaces the innermost `as.length` variables, its last element the innermost one. -/
def instMany (b : Term) (as : List Term) : Term :=
  b.subst fun i => as.reverse[i]?.getD (var (i - as.length))

def inst (b a : Term) : Term := b.instMany [a]

def instL (ls : List Level) : Term → Term
  | var i => var i
  | sort l => sort (l.inst ls)
  | const c us => const c (us.map (·.inst ls))
  | app f a => app (f.instL ls) (a.instL ls)
  | lam A b => lam (A.instL ls) (b.instL ls)
  | pi A B => pi (A.instL ls) (B.instL ls)
  | letE A e b => letE (A.instL ls) (e.instL ls) (b.instL ls)
  | proj T i s => proj T i (s.instL ls)
  | lit l => lit l

def Mentions (Ts : List Name) : Term → Prop
  | var _ | sort _ | lit _ => False
  | const c _ => c ∈ Ts
  | app a b | lam a b | pi a b => a.Mentions Ts ∨ b.Mentions Ts
  | letE A e b => A.Mentions Ts ∨ e.Mentions Ts ∨ b.Mentions Ts
  | proj T _ s => T ∈ Ts ∨ s.Mentions Ts

def hasVar (i : Nat) : Term → Bool
  | var j => i == j
  | sort _ | const .. | lit _ => false
  | app a b => a.hasVar i || b.hasVar i
  | lam a b | pi a b => a.hasVar i || b.hasVar (i + 1)
  | letE a e b => a.hasVar i || e.hasVar i || b.hasVar (i + 1)
  | proj _ _ s => s.hasVar i

/-- `t`, whose context is parameters and then `p` further variables, at the levels `ls` and the parameters
`Ds`. -/
def instAt (ls : List Level) (Ds : List Term) (p : Nat) (t : Term) : Term :=
  (t.instL ls).subst fun i => if i < p then var i else
    (Ds.reverse[i - p]?.map (·.shift p 0)).getD (var (i - Ds.length))

def spine : Term → Term × List Term
  | app f a => (f.spine.1, f.spine.2 ++ [a])
  | t => (t, [])

/-- Whether one of the `n` variables from `p` on occurs in `t`. -/
def hasVars (n p : Nat) (t : Term) : Bool := (List.range n).any fun i => t.hasVar (p + i)

/-- Whether `t` leaves no nested occurrence unreplaced. The `n` families are the variables from `p`
on, and the first `r` of these stand for nested occurrences. An occurrence applies a type in
`containers`, listed with its number of parameters, to parameters of which one contains a family.
The indices of an occurrence stay as written. -/
def replaced (containers : List (Name × Nat)) (n r p : Nat) : Term → Bool
  | var _ | sort _ | const .. | lit _ => true
  | app f a =>
    let (h, as) := (app f a).spine
    let isNested := match h with
      | const g _ => containers.contains (g, as.length) && as.any (·.hasVars n p)
      | _ => false
    let isIndex := match h with
      | var i => decide (p ≤ i ∧ i < p + r)
      | _ => false
    !isNested && f.replaced containers n r p &&
      bif isIndex then !a.hasVars r p else a.replaced containers n r p
  | lam a b | pi a b => a.replaced containers n r p && b.replaced containers n r (p + 1)
  | letE a e b => a.replaced containers n r p && e.replaced containers n r p &&
      b.replaced containers n r (p + 1)
  | proj _ _ s => s.replaced containers n r p

/-- Equality of terms, the levels being compared by their values. -/
def EqUpToLevels : Term → Term → Prop
  | var i, var j => i = j
  | sort l, sort l' => LevelsEquiv [l] [l']
  | const c ls, const c' ls' => c = c' ∧ LevelsEquiv ls ls'
  | app a b, app a' b' | lam a b, lam a' b' | pi a b, pi a' b' =>
    a.EqUpToLevels a' ∧ b.EqUpToLevels b'
  | letE a e b, letE a' e' b' => a.EqUpToLevels a' ∧ e.EqUpToLevels e' ∧ b.EqUpToLevels b'
  | proj T i s, proj T' i' s' => T = T' ∧ i = i' ∧ s.EqUpToLevels s'
  | lit l, lit l' => l = l'
  | _, _ => False

def apps (f : Term) (as : List Term) : Term := as.foldl app f

def pis (Δ : Tele) (B : Term) : Term := Δ.foldr pi B

def lams (Δ : Tele) (b : Term) : Term := Δ.foldr lam b

end Term

open Term

def Tele.shift (Δ : Tele) (m k : Nat) : Tele := Δ.mapIdx fun i A => A.shift m (k + i)

/-- The `n` variables that lie above the `m` innermost ones, outermost first. -/
def vars (n m : Nat) : List Term := (List.range n).reverse.map fun i => var (i + m)

namespace Literal

def list (α : Term) (xs : List Term) : Term :=
  xs.foldr (fun x t => apps (const `List.cons [.zero]) [α, x, t]) (app (const `List.nil [.zero]) α)

def expand : Literal → Term
  | nat 0 => const `Nat.zero []
  | nat (n + 1) => app (const `Nat.succ []) (lit (nat n))
  | str s => app (const `String.ofList []) <| list (const `Char []) <|
      s.toList.map fun c => app (const `Char.ofNat []) (lit (nat c.toNat))
  | bytes bs => app (const `ByteArray.mk []) <| apps (const `Array.mk [.zero])
      [const `UInt8 [], list (const `UInt8 []) <|
        bs.map fun b => app (const `UInt8.ofNat []) (lit (nat b.toNat))]

end Literal

def Literal.NatMentions (Ts : List Name) : Nat → Prop
  | 0 => `Nat.zero ∈ Ts
  | n + 1 => `Nat.succ ∈ Ts ∨ NatMentions Ts n

/-- Whether a constant of the literal's constructor form is in `Ts`. -/
def Literal.Mentions (Ts : List Name) : Literal → Prop
  | nat n => NatMentions Ts n
  | str s => (str s).expand.Mentions Ts ∨ ∃ c ∈ s.toList, NatMentions Ts c.toNat
  | bytes bs => (bytes bs).expand.Mentions Ts ∨ ∃ b ∈ bs, NatMentions Ts b.toNat

def Term.LitMentions (Ts : List Name) : Term → Prop
  | var _ | sort _ | const .. => False
  | app a b | lam a b | pi a b => a.LitMentions Ts ∨ b.LitMentions Ts
  | letE A e b => A.LitMentions Ts ∨ e.LitMentions Ts ∨ b.LitMentions Ts
  | proj _ _ s => s.LitMentions Ts
  | lit l => l.Mentions Ts

/-- `type` lives in the context of the parameters, one variable per family and the earlier fields.
A recursive field has `recur = some (γ, j, is)`: its type is convertible to `∀ γ, Fⱼ is`, with `Fⱼ`
the `j`-th family variable. The family variables are not in scope in `γ`, `is`, `Ctor.indices`. -/
structure Field where
  type : Term
  level : Level
  recur : Option (Tele × Nat × List Term) := none
  deriving DecidableEq, Repr, Inhabited

structure Ctor where
  name : Name
  fields : List Field
  indices : List Term
  deriving DecidableEq, Repr, Inhabited

/-- `outer = none`: a type declared by the block. `outer = some (ls, Ds)`: the nested occurrence
`name.{ls} Ds` of an earlier inductive type, with its constructors at these parameters. -/
structure Family where
  name : Name
  indices : Tele
  ctors : List Ctor
  outer : Option (List Level × List Term) := none
  hasProj : Bool := false
  hasEta : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure Block where
  univs : Nat
  params : Tele
  level : Level
  own : List Family
  nested : List Family := []
  largeElim : Bool
  deriving DecidableEq, Repr, Inhabited

structure Const where
  name : Name
  univs : Nat
  type : Term
  deriving DecidableEq, Repr

/-- A pair of closed terms that the environment makes definitionally equal. -/
structure Eqn where
  univs : Nat
  lhs : Term
  rhs : Term
  deriving DecidableEq, Repr

/-- `type` is closed and takes the parameters and the projected value. -/
structure Projection where
  typeName : Name
  index : Nat
  univs : Nat
  type : Term
  deriving DecidableEq, Repr

/-- A projection to a proof. `type` is as in `Projection`, and `family` is the type of `type`. The levels
in `proofs` have to be 0 where the projection is used. -/
structure ProofProjection where
  typeName : Name
  index : Nat
  univs : Nat
  type : Term
  family : Term
  proofs : List Level
  deriving DecidableEq, Repr

def Family.at (f : Family) (B : Block) (c : Name) : Term :=
  match f.outer with
  | none => apps (const c (Level.params B.univs)) (vars B.params.length 0)
  | some (ls, Ds) => apps (const c ls) Ds

def Ctor.recs (c : Ctor) : List (Nat × Tele × Nat × List Term) :=
  c.fields.zipIdx.filterMap fun (a, p) => a.recur.map (p, ·)

namespace Block

variable (B : Block)

def fams : List Family := B.own ++ B.nested

def names : List Name := B.own.map (·.name)

/-- The declared types at the block's own universe levels and parameters. -/
def ownTypes : List Term := B.own.map fun f => f.at B f.name

def famType (f : Family) : Term := pis f.indices (sort B.level)

/-- Replaces the family variables, below `p` fields, by the families. -/
def close (p : Nat) (A : Term) : Term :=
  let n := B.fams.length
  A.subst fun v => if v < p then var v else
    match B.fams[n - 1 - (v - p)]? with
    | some f => if v < p + n then (f.at B f.name).shift p 0 else var (v - n)
    | none => var (v - n)

def types (c : Ctor) : Tele := c.fields.mapIdx fun p a => B.close p a.type

def ctorType (f : Family) (c : Ctor) : Term :=
  pis (B.types c) (apps ((f.at B f.name).shift c.fields.length 0) c.indices)

def typeConsts : List Const := B.own.map fun f => ⟨f.name, B.univs, pis B.params (B.famType f)⟩

def ctorConsts : List Const :=
  B.own.flatMap fun f => f.ctors.map fun c => ⟨c.name, B.univs, pis B.params (B.ctorType f c)⟩

def allCtors : List (Nat × Family × Ctor) :=
  B.fams.zipIdx.flatMap fun (f, j) => f.ctors.map fun c => (j, f, c)

def recUnivs : Nat := if B.largeElim then B.univs + 1 else B.univs

def motiveLevel : Level := if B.largeElim then .param B.univs else .zero

def recLevels : List Level :=
  if B.largeElim then .param B.univs :: Level.params B.univs else Level.params B.univs

def motiveFirst (t : Term) : Term :=
  if B.largeElim then t.instL ((List.range B.univs).map (.param <| · + 1) ++ [.param 0]) else t

def recName (j : Nat) : Name :=
  match B.own[j]? with
  | some f => .str f.name "rec"
  | none => .str (B.names.headD .anonymous) s!"rec_{j - B.own.length + 1}"

def motives : Tele :=
  B.fams.mapIdx fun j f =>
    let ni := f.indices.length
    let major := apps ((f.at B f.name).shift (j + ni) 0) (vars ni 0)
    pis (Tele.shift f.indices j 0 ++ [major]) (sort B.motiveLevel)

/-- Moves a term under `e` local binders after `p` of the `K` fields: `X` variables go below the
fields, and `s` variables go above them. -/
def move (X K p s e : Nat) (t : Term) : Term := (t.shift X (p + e)).shift (K - p + s) e

/-- The minor premise of constructor `c` of family `j`, preceded by `q` other minor premises. -/
def minor (q j : Nat) (f : Family) (c : Ctor) : Term :=
  let n := B.fams.length
  let K := c.fields.length
  let R := c.recs.length
  let X := n + q
  let ihs := c.recs.mapIdx fun s (p, γ, j', is) =>
    let g := γ.length
    let mv (e : Nat) := move X K p s e
    pis (γ.mapIdx mv) <| apps (var (g + s + K + q + (n - 1 - j')))
      (is.map (mv g) ++ [apps (var (g + s + (K - 1 - p))) (vars g 0)])
  pis (Tele.shift (B.types c) X 0 ++ ihs) <| apps (var (R + K + q + (n - 1 - j)))
    (c.indices.map (move X K K R 0) ++ [apps ((f.at B c.name).shift (X + K + R) 0) (vars K R)])

def minors : Tele := B.allCtors.mapIdx fun q (j, f, c) => B.minor q j f c

def recPrefix : Tele := B.params ++ B.motives ++ B.minors

def recConsts : List Const :=
  let X := B.fams.length + B.minors.length
  B.fams.mapIdx fun j f =>
    let ni := f.indices.length
    let major := apps ((f.at B f.name).shift (X + ni) 0) (vars ni 0)
    ⟨B.recName j, B.recUnivs, B.motiveFirst <|
      pis (B.recPrefix ++ Tele.shift f.indices X 0 ++ [major]) <|
        apps (var (1 + ni + B.minors.length + (B.fams.length - 1 - j))) (vars (ni + 1) 0)⟩

/-- `rec P C m is (c b) ≡ m_c b v`, with one `v` for each recursive field. -/
def iotaEqns : List Eqn :=
  let M := B.minors.length
  let X := B.fams.length + M
  let recApp (j e : Nat) (as : List Term) : Term :=
    apps (const (B.recName j) B.recLevels) (vars (B.params.length + X) e ++ as)
  B.allCtors.mapIdx fun q (j, f, c) =>
    let K := c.fields.length
    let Θ := B.recPrefix ++ Tele.shift (B.types c) X 0
    let ihs := c.recs.map fun (p, γ, j', is) =>
      let g := γ.length
      let mv (e : Nat) := move X K p 0 e
      lams (γ.mapIdx mv) <| recApp j' (g + K)
        (is.map (mv g) ++ [apps (var (g + (K - 1 - p))) (vars g 0)])
    { univs := B.recUnivs
      lhs := B.motiveFirst <| lams Θ <| recApp j K <|
        c.indices.map (·.shift X K) ++ [apps ((f.at B c.name).shift (X + K) 0) (vars K 0)]
      rhs := B.motiveFirst <| lams Θ <| apps (var (K + (M - 1 - q))) (vars K 0 ++ ihs) }

def projections : List Projection :=
  B.own.flatMap fun f => if !f.hasProj then [] else
    f.ctors.flatMap fun c => (B.types c).mapIdx fun i A =>
      let σ v := if v < i then proj f.name (i - 1 - v) (var 0) else var (v - i + 1)
      ⟨f.name, i, B.univs, lams (B.params ++ [f.at B f.name]) (A.subst σ)⟩

/-- The levels of field `i` and of the fields before it that a later field mentions. -/
def proofLevels (c : Ctor) (i : Nat) : List Level :=
  c.fields.zipIdx.filterMap fun (a, p) =>
    if p = i ∨ p < i ∧ (c.fields.zipIdx.any fun (b, q) => p < q && b.type.hasVar (q - 1 - p)) then
      some a.level else none

/-- For each type with one constructor and no indices that has no projections otherwise. -/
def proofProjections : List ProofProjection :=
  B.own.flatMap fun f => if f.hasProj || f.indices != [] || f.ctors.length != 1 then [] else
    f.ctors.flatMap fun c => (B.types c).mapIdx fun i A =>
      let Θ := B.params ++ [f.at B f.name]
      let σ v := if v < i then proj f.name (i - 1 - v) (var 0) else var (v - i + 1)
      ⟨f.name, i, B.univs, lams Θ (A.subst σ), pis Θ (sort .zero), proofLevels c i⟩

def projEqns : List Eqn :=
  B.own.flatMap fun f => if !f.hasProj then [] else
    f.ctors.flatMap fun c =>
      let K := c.fields.length
      let mk := apps ((f.at B c.name).shift K 0) (vars K 0)
      (List.range K).map fun i =>
        ⟨B.univs, lams (B.params ++ B.types c) (proj f.name i mk),
          lams (B.params ++ B.types c) (var (K - 1 - i))⟩

def etaEqns : List Eqn :=
  B.own.flatMap fun f => if !f.hasEta then [] else
    f.ctors.map fun c =>
      let Θ := B.params ++ [f.at B f.name]
      let fs := (List.range c.fields.length).map fun i => proj f.name i (var 0)
      ⟨B.univs, lams Θ (var 0), lams Θ (apps ((f.at B c.name).shift 1 0) fs)⟩

def HasField (P : Field → Prop) : Prop :=
  ∃ f ∈ B.fams, ∃ c ∈ f.ctors, ∃ a ∈ c.fields, P a

def Impredicative : Prop := B.level.AlwaysProp ∧ B.HasField fun a => ¬ a.level.AlwaysProp

def Recursive : Prop :=
  ∃ f ∈ B.fams, ∃ c ∈ f.ctors, ∃ A ∈ B.types c, A.Mentions B.names

def CanProj (f : Family) : Prop := f.ctors.length = 1 ∧ f.indices = [] ∧ ¬ B.Impredicative

def CanEta (f : Family) : Prop := f.hasProj ∧ ¬ B.Recursive

def KLike (f : Family) : Prop := B.level.AlwaysProp ∧ ∃ c, f.ctors = [c] ∧ c.fields = []

def CanLargeElim : Prop :=
  B.level.NeverProp ∨ ∃ f, B.own = [f] ∧ (f.ctors = [] ∨ f.hasEta ∨ B.KLike f)

/-- At most one constructor, and each field is a proof or stands as an index of the result. -/
def DataInIndices (f : Family) : Prop :=
  f.ctors.length ≤ 1 ∧ ∀ c ∈ f.ctors, ∀ p a, c.fields[p]? = some a →
    a.level.AlwaysProp ∨ var (c.fields.length - 1 - p) ∈ c.indices

/-- What Lean 4.26 to 4.37 allow besides `CanLargeElim`, for `Acc` for example. -/
def OlderLargeElim : Prop := ∃ f, B.own = [f] ∧ B.nested = [] ∧ DataInIndices f

end Block

inductive Decl where
  | axiom (name : Name) (univs : Nat) (type : Term)
  | def (name : Name) (univs : Nat) (type value : Term)
  | opaque (name : Name) (univs : Nat) (type value : Term)
  | theorem (name : Name) (univs : Nat) (type value : Term)
  | quot (older : Bool)
  | induct (B : Block)
  | proofProjs (B : Block)
  deriving DecidableEq, Repr

abbrev Env := List Decl

/-- `inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a` -/
def eqBlock : Block where
  univs := 1
  params := [sort (.param 0), var 0]
  level := .zero
  own := [{ name := `Eq, indices := [var 1], ctors := [⟨`Eq.refl, [], [var 0]⟩] }]
  largeElim := true

namespace Quot

def rel (α : Term) : Term := pi α (pi (α.shift 1 0) (sort .zero))

def eq (l : Level) (α a b : Term) : Term := apps (const `Eq [l]) [α, a, b]

/-- `∀ a b : α, r a b → f a = f b` in the context `α, r, β, f`. -/
def respects : Term :=
  pis [var 3, var 4, apps (var 4) [var 1, var 0]]
    (eq (.param 1) (var 4) (app (var 3) (var 2)) (app (var 3) (var 1)))

def liftArgs : Tele := [sort (.param 0), rel (var 0), sort (.param 1), pi (var 2) (var 1), respects]

/-- With the older rules, `Quot` of a proposition is a proposition. -/
def consts (older : Bool) : List Const :=
  let u : Level := .param 0
  let quot (r α : Term) : Term := apps (const `Quot [u]) [α, r]
  let mk (α r a : Term) : Term := apps (const `Quot.mk [u]) [α, r, a]
  [⟨`Quot, 1, pis [sort u, rel (var 0)]
      (sort (if older then u else .max (.succ .zero) u))⟩,
   ⟨`Quot.mk, 1, pis [sort u, rel (var 0), var 1] (quot (var 1) (var 2))⟩,
   ⟨`Quot.lift, 2, pis (liftArgs ++ [quot (var 3) (var 4)]) (var 3)⟩,
   ⟨`Quot.ind, 1, pis [sort u, rel (var 0), pi (quot (var 0) (var 1)) (sort .zero),
      pi (var 2) (app (var 1) (mk (var 3) (var 2) (var 0))), quot (var 2) (var 3)]
      (app (var 2) (var 0))⟩]

def eqn : Eqn where
  univs := 2
  lhs := lams (liftArgs ++ [var 4]) <| apps (const `Quot.lift [.param 0, .param 1]) <|
    vars 5 1 ++ [apps (const `Quot.mk [.param 0]) [var 5, var 4, var 0]]
  rhs := lams (liftArgs ++ [var 4]) (app (var 2) (var 0))

end Quot

namespace Decl

def consts : Decl → List Const
  | .axiom c n A | .def c n A _ | .opaque c n A _ | .theorem c n A _ => [⟨c, n, A⟩]
  | .quot older => Quot.consts older
  | .induct B => B.typeConsts ++ B.ctorConsts ++ B.recConsts
  | .proofProjs _ => []

def eqns : Decl → List Eqn
  | .axiom .. | .opaque .. | .theorem .. | .proofProjs _ => []
  | .def c n _ e => [⟨n, const c (Level.params n), e⟩]
  | .quot _ => [Quot.eqn]
  | .induct B => B.iotaEqns ++ B.projEqns ++ B.etaEqns

def projections : Decl → List Projection
  | .induct B => B.projections
  | _ => []

def proofProjections : Decl → List ProofProjection
  | .proofProjs B => B.proofProjections
  | _ => []

end Decl

def Env.consts (E : Env) : List Const := E.flatMap Decl.consts

def Env.eqns (E : Env) : List Eqn := E.flatMap Decl.eqns

def Env.projections (E : Env) : List Projection := E.flatMap Decl.projections

def Env.proofProjections (E : Env) : List ProofProjection := E.flatMap Decl.proofProjections

mutual

inductive HasType (E : Env) (n : Nat) : Ctx → Term → Term → Prop
  | var {Γ i A} : Γ[i]? = some A → HasType E n Γ (.var i) (A.shift (i + 1) 0)
  | sort {Γ l} : l.Scoped n → HasType E n Γ (.sort l) (.sort (.succ l))
  | const {Γ c ls} : c ∈ E.consts → ls.length = c.univs → (∀ l ∈ ls, l.Scoped n) →
      HasType E n Γ (.const c.name ls) (c.type.instL ls)
  | app {Γ f a A B} : HasType E n Γ f (.pi A B) → HasType E n Γ a A →
      HasType E n Γ (.app f a) (B.inst a)
  | lam {Γ A b B l} : HasType E n Γ A (.sort l) → HasType E n (A :: Γ) b B →
      HasType E n Γ (.lam A b) (.pi A B)
  | pi {Γ A B l l'} : HasType E n Γ A (.sort l) → HasType E n (A :: Γ) B (.sort l') →
      HasType E n Γ (.pi A B) (.sort (.imax l l'))
  | letE {Γ A e b B l} : HasType E n Γ A (.sort l) → HasType E n Γ e A →
      HasType E n Γ (b.inst e) B → HasType E n Γ (.letE A e b) B
  | proj {Γ p s ls Ps} : p ∈ E.projections →
      HasType E n Γ s (apps (.const p.typeName ls) Ps) →
      HasType E n Γ (.proj p.typeName p.index s) (apps (p.type.instL ls) (Ps ++ [s]))
  | proofProj {Γ p s ls Ps} : p ∈ E.proofProjections → (∀ l ∈ p.proofs, (l.inst ls).AlwaysProp) →
      HasType E n [] (p.type.instL ls) (p.family.instL ls) →
      HasType E n Γ s (apps (.const p.typeName ls) Ps) →
      HasType E n Γ (.proj p.typeName p.index s) (apps (p.type.instL ls) (Ps ++ [s]))
  | lit {Γ l A} : HasType E n Γ l.expand A → HasType E n Γ (.lit l) A
  | conv {Γ e A B} : HasType E n Γ e A → DefEq E n Γ A B → HasType E n Γ e B

inductive DefEq (E : Env) (n : Nat) : Ctx → Term → Term → Prop
  | refl {Γ e A} : HasType E n Γ e A → DefEq E n Γ e e
  | symm {Γ e e'} : DefEq E n Γ e e' → DefEq E n Γ e' e
  | trans {Γ e e' e''} : DefEq E n Γ e e' → DefEq E n Γ e' e'' → DefEq E n Γ e e''
  | sort {Γ l l'} : l.Scoped n → l'.Scoped n → LevelsEquiv [l] [l'] →
      DefEq E n Γ (.sort l) (.sort l')
  | const {Γ c ls ls' A A'} : HasType E n Γ (.const c ls) A → HasType E n Γ (.const c ls') A' →
      LevelsEquiv ls ls' → DefEq E n Γ (.const c ls) (.const c ls')
  | app {Γ f f' a a' A B} : HasType E n Γ f (.pi A B) → HasType E n Γ f' (.pi A B) →
      DefEq E n Γ f f' → HasType E n Γ a A → HasType E n Γ a' A → DefEq E n Γ a a' →
      DefEq E n Γ (.app f a) (.app f' a')
  | lam {Γ A A' b b' l} : HasType E n Γ A (.sort l) → DefEq E n Γ A A' →
      DefEq E n (A :: Γ) b b' → DefEq E n Γ (.lam A b) (.lam A' b')
  | pi {Γ A A' B B' l l'} : HasType E n Γ A (.sort l) → DefEq E n Γ A A' →
      HasType E n (A :: Γ) B (.sort l') → DefEq E n (A :: Γ) B B' →
      DefEq E n Γ (.pi A B) (.pi A' B')
  | proj {Γ T i s s' A A'} : HasType E n Γ (.proj T i s) A → HasType E n Γ (.proj T i s') A' →
      DefEq E n Γ s s' → DefEq E n Γ (.proj T i s) (.proj T i s')
  | beta {Γ A b B a} : HasType E n (A :: Γ) b B → HasType E n Γ a A →
      DefEq E n Γ (.app (.lam A b) a) (b.inst a)
  | eta {Γ e A B} : HasType E n Γ e (.pi A B) →
      DefEq E n Γ (.lam A (.app (e.shift 1 0) (.var 0))) e
  | proofIrrel {Γ p h h'} : HasType E n Γ p (.sort .zero) → HasType E n Γ h p →
      HasType E n Γ h' p → DefEq E n Γ h h'
  | zeta {Γ A e b B l} : HasType E n Γ A (.sort l) → HasType E n Γ e A →
      HasType E n Γ (b.inst e) B → DefEq E n Γ (.letE A e b) (b.inst e)
  | lit {Γ l A} : HasType E n Γ l.expand A → DefEq E n Γ (.lit l) l.expand
  | eqn {Γ q ls} : q ∈ E.eqns → ls.length = q.univs → (∀ l ∈ ls, l.Scoped n) →
      DefEq E n Γ (q.lhs.instL ls) (q.rhs.instL ls)

end

def IsType (E : Env) (n : Nat) (Γ : Ctx) (A : Term) : Prop := ∃ l, HasType E n Γ A (.sort l)

def IsTele (E : Env) (n : Nat) : Ctx → Tele → Prop
  | _, [] => True
  | Γ, A :: Δ => IsType E n Γ A ∧ IsTele E n (A :: Γ) Δ

namespace Block

/-- Parameters, one variable per family, and the first `p` fields of `c`. -/
def ctorCtx (B : Block) (c : Ctor) (p : Nat) : Ctx :=
  (B.params ++ B.fams.mapIdx (fun j f => (B.famType f).shift j 0) ++
    (c.fields.take p).map (·.type)).reverse

/-- `∀ γ, Fⱼ is` below `p` fields. -/
def occurrence (B : Block) (p : Nat) (γ : Tele) (j : Nat) (is : List Term) : Term :=
  let n := B.fams.length
  pis (Tele.shift γ n p) <|
    apps (var (γ.length + p + (n - 1 - j))) (is.map (·.shift n (p + γ.length)))

def containers (E : Env) : List (Name × Nat) := E.flatMap fun
  | .induct B => B.own.map fun f => (f.name, B.params.length)
  | _ => []

def occursIn (B : Block) (j : Nat) (f : Family) : Bool :=
  f.ctors.any fun c => c.fields.zipIdx.any fun (a, p) => a.type.hasVar (p + (B.fams.length - 1 - j))

/-- Whether family `j` is, or is declared together with, one that occurs in a family before `j`. -/
def reached (B B₀ : Block) (j : Nat) (f : Family) : Bool :=
  B.fams.zipIdx.any fun (f', k) => f'.outer == f.outer && B₀.names.contains f'.name &&
    (B.fams.take j).any (B.occursIn k)

/-- Whether every type of the container's block comes with `f`, at the same arguments. -/
def together (B B₀ : Block) (f : Family) : Bool :=
  B₀.own.all fun g => B.nested.any fun f' => f'.name == g.name && f'.outer == f.outer

structure FieldOK (E : Env) (B : Block) (Γ : Ctx) (p : Nat) (a : Field) : Prop where
  typed : HasType E B.univs Γ a.type (.sort a.level)
  replaced : a.type.replaced (containers E) B.fams.length B.nested.length p
  univ : B.level.AlwaysProp ∨ a.level.LE B.level
  positive : match a.recur with
    | none => ∃ A : Term, DefEq E B.univs Γ a.type (A.shift B.fams.length p)
    | some (γ, j, is) => j < B.fams.length ∧ DefEq E B.univs Γ a.type (B.occurrence p γ j is)

structure CtorOK (E : Env) (B : Block) (j : Nat) (c : Ctor) : Prop where
  fields : ∀ p a, c.fields[p]? = some a → FieldOK E B (B.ctorCtx c p) p a
  target : HasType E B.univs (B.ctorCtx c c.fields.length)
    (B.occurrence c.fields.length [] j c.indices) (.sort B.level)

def typesEnv (E : Env) (B : Block) : Env :=
  B.typeConsts.map (fun c => .axiom c.name c.univs c.type) ++ E

/-- `f` is the family `g` of `B₀` at the levels `ls` and the parameters `Ds`. -/
structure Instance (B B₀ : Block) (ls : List Level) (Ds : List Term) (f g : Family) : Prop where
  type : (f.at B f.name).EqUpToLevels (((g.at B₀ g.name).instL ls).instMany Ds)
  indices : (pis f.indices (.sort .zero)).EqUpToLevels
    (((pis g.indices (.sort .zero)).instL ls).instMany Ds)
  ctors : f.ctors.map (·.name) = g.ctors.map (·.name) ∧
    ∀ (i : Nat) c c', f.ctors[i]? = some c → g.ctors[i]? = some c' →
      (B.ctorType f c).EqUpToLevels (((B₀.ctorType g c').instL ls).instMany Ds)

/-- Whether `t` contains a type of `B₀` at the levels `ls` and the parameters `Ds`. -/
def HasOwn (B₀ : Block) (ls : List Level) (Ds : List Term) (t : Term) : Prop :=
  ∃ g ∈ B₀.own, ∃ s : Term, s.hasVar 0 ∧ t.EqUpToLevels (s.inst (apps (const g.name ls) Ds))

/-- Recursion inside a container is inherited from the container. If a field of `B₀` at `ls` and `Ds`
leads to a nested family that contains a type of `B₀` at `ls` and `Ds`, then the field is recursive in
`B₀`, leads to that family there, and has the form `∀ γ₀, F is₀` recorded there. -/
def Follows (E : Env) (B B₀ : Block) (ls : List Level) (Ds : List Term) : Prop :=
  ∀ f ∈ B.nested, ∀ g ∈ B₀.fams, B.Instance B₀ ls Ds f g →
    ∀ (i : Nat) c c₀, f.ctors[i]? = some c → g.ctors[i]? = some c₀ →
      ∀ (p : Nat) a a₀, c.fields[p]? = some a → c₀.fields[p]? = some a₀ →
        ∀ γ j is h, a.recur = some (γ, j, is) → B.fams[j]? = some h →
          HasOwn B₀ ls Ds (h.at B h.name) →
          ∃ γ₀ j₀ is₀ h₀, a₀.recur = some (γ₀, j₀, is₀) ∧ B₀.fams[j₀]? = some h₀ ∧
            B.Instance B₀ ls Ds h h₀ ∧
            DefEq (typesEnv E B) B.univs (B.ctorCtx c p) a.type (B.occurrence p
              (γ₀.mapIdx fun i => instAt ls Ds (p + i)) j (is₀.map (instAt ls Ds (p + γ₀.length))))

/-- The `j`-th family `f` is the nested occurrence `g.{ls} Ds` of a type `g` declared in `B₀`. -/
structure NestedOK (E : Env) (B : Block) (j : Nat) (f : Family) (ls : List Level) (Ds : List Term)
    (B₀ : Block) (g : Family) : Prop where
  outer : .induct B₀ ∈ E ∧ g ∈ B₀.own
  inst : B.Instance B₀ ls Ds f g
  mentions : ∃ D ∈ Ds, D.Mentions B.names
  uniform : ∃ Ds' : List Term, (∀ D ∈ Ds', ¬ D.Mentions B.names ∧ ¬ D.LitMentions B.names) ∧
    Ds = Ds'.map (·.instMany B.ownTypes)
  reached : B.reached B₀ j f
  together : B.together B₀ f
  follows : B.Follows E B₀ ls Ds
  typed : HasType (typesEnv E B) B.univs B.params.reverse (f.at B f.name) (B.famType f)

structure OK (older : Bool) (E : Env) (B : Block) : Prop where
  level : B.level.Scoped B.univs
  params : IsTele E B.univs [] B.params
  nonempty : B.own ≠ []
  indices : ∀ f ∈ B.fams, IsTele E B.univs B.params.reverse f.indices
  ctors : ∀ j f, B.fams[j]? = some f → ∀ c ∈ f.ctors, CtorOK E B j c
  own : ∀ f ∈ B.own, f.outer = none
  nested : ∀ i f, B.nested[i]? = some f → ∃ ls Ds B₀ g, f.outer = some (ls, Ds) ∧
    NestedOK E B (B.own.length + i) f ls Ds B₀ g
  proj : ∀ f ∈ B.own, f.hasProj → B.CanProj f
  eta : ∀ f ∈ B.own, f.hasEta → B.CanEta f
  largeElim : B.largeElim → B.CanLargeElim ∨ older ∧ B.OlderLargeElim

end Block

/-- `older` selects the rules of Lean 4.26 to 4.37; one value holds for a whole environment. -/
def Decl.OK (older : Bool) (E : Env) : Decl → Prop
  | .axiom _ n A => IsType E n [] A
  | .def _ n A e | .opaque _ n A e => IsType E n [] A ∧ HasType E n [] e A
  | .theorem _ n A e => HasType E n [] A (.sort .zero) ∧ HasType E n [] e A
  | .quot o => o = older ∧ .induct eqBlock ∈ E
  | .induct B => Block.OK older E B
  | .proofProjs B => older ∧ B.level.AlwaysProp ∧ .induct B ∈ E

inductive Env.WF (older : Bool) : Env → Prop
  | nil : Env.WF older []
  | cons {E d} : Env.WF older E → d.OK older E → ((Env.consts (d :: E)).map (·.name)).Nodup →
      Env.WF older (d :: E)

end LeanRules

end

section

set_option autoImplicit false

/-- The literal of the rules. -/
def Soulgem.Literal.term : Literal → LeanRules.Literal
  | .nat n => .nat n
  | .str s => .str s
  | .bytes b => .bytes b

end

/-! The terms of a file as terms of the rules. -/

section

set_option autoImplicit false

namespace Port

open Lean (Name)

open LeanRules LeanRules.Term Laws

open Soulgem (RawLevel Tree RawBlock)

def lv (ps : List Name) : RawLevel → Level
  | .zero => .zero
  | .succ a => .succ (lv ps a)
  | .max a b => .max (lv ps a) (lv ps b)
  | .imax a b => .imax (lv ps a) (lv ps b)
  | .param u => .param (ps.idxOf u)

/-- The term of the rules that `t` stands for; `ps` are the level parameters in scope. -/
def tm (ps : List Name) : Tree → Term
  | .atom .. => .sort .zero
  | .bvar i => .var i
  | .sort l => .sort (lv ps l)
  | .const c ls => .const c (ls.map (lv ps))
  | .app f a => .app (tm ps f) (tm ps a)
  | .lam A b => .lam (tm ps A) (tm ps b)
  | .pi A b => .pi (tm ps A) (tm ps b)
  | .letE A v b => .letE (tm ps A) (tm ps v) (tm ps b)
  | .proj S i e => .proj S i (tm ps e)
  | .lit l => .lit l.term

/-- The lists have one length, and their entries are related place by place. -/
def _root_.LeanRules.Each {α β : Type} (P : α → β → Prop) (as : List α) (bs : List β) : Prop :=
  as.length = bs.length ∧ ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → P a b

end Port

end

/-! What it means that the declarations of a file are typed by the rules. `tm ps t` is the raw term `t` in the terms of the rules, its level
names being those of `ps`. -/

section

set_option autoImplicit false

namespace LeanRules

open Term

/-- The two are types, and equal. -/
def SameType (E : Env) (n : Nat) (Γ : Ctx) (A B : Term) : Prop :=
  ∃ l, HasType E n Γ A (.sort l) ∧ HasType E n Γ B (.sort l) ∧ DefEq E n Γ A B

/-- The two have one type, and are equal. -/
def SameTerm (E : Env) (n : Nat) (Γ : Ctx) (a b : Term) : Prop :=
  ∃ A, HasType E n Γ a A ∧ HasType E n Γ b A ∧ DefEq E n Γ a b

/-- A step at the head. -/
inductive HeadStep (E : Env) : Term → Term → Prop
  | app {f g a : Term} : HeadStep E f g → HeadStep E (.app f a) (.app g a)
  | beta {A b a : Term} : HeadStep E (.app (.lam A b) a) (b.inst a)
  | zeta {A e b : Term} : HeadStep E (.letE A e b) (b.inst e)
  | delta {c : Lean.Name} {n : Nat} {T v u : Term} {us : List Level} : .def c n T v ∈ E → us.length = n → (v.instL us).EqUpToLevels u → HeadStep E (.const c us) u

def underOne (N : Nat → Prop) : Nat → Prop
  | 0 => False
  | i + 1 => N i

def Term.Free (N : Nat → Prop) (t : Term) : Prop := ∀ i, t.hasVar i → ¬ N i

/-- By steps at its head, `t` is binders whose domains read no variable of `N`, and then a variable of `N` at arguments that read none, or it reads none. -/
inductive Shown (E : Env) : (Nat → Prop) → Term → Prop
  | free {N : Nat → Prop} {t : Term} : t.Free N → Shown E N t
  | pi {N : Nat → Prop} {A b : Term} : A.Free N → Shown E (underOne N) b → Shown E N (.pi A b)
  | type {N : Nat → Prop} {i : Nat} {as : List Term} : N i → (∀ a ∈ as, a.Free N) → Shown E N (apps (.var i) as)
  | step {N : Nat → Prop} {t u : Term} : HeadStep E t u → Shown E N u → Shown E N t

inductive ShownCtor (E : Env) : (Nat → Prop) → Term → Prop
  | field {N : Nat → Prop} {A b : Term} : Shown E N A → ShownCtor E (underOne N) b → ShownCtor E N (.pi A b)
  | result {N : Nat → Prop} {i : Nat} {as : List Term} : N i → (∀ a ∈ as, a.Free N) → ShownCtor E N (apps (.var i) as)

namespace Block

/-- The block with every nested family as a type of its own; `names` are the names of its types. -/
def flat (B : Block) (names : List Lean.Name) : Block where
  univs := B.univs
  params := B.params
  level := B.level
  own := B.fams.mapIdx fun j f => { f with name := names.getD j .anonymous, outer := none }
  largeElim := false

def AllFields (B : Block) (P : Field → Prop) : Prop := ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ a ∈ c.fields, P a

/-- The type of constructor `c` of family `j`, below the parameters and one variable for each family. -/
def openCtor (B : Block) (j : Nat) (c : Ctor) : Term := pis (c.fields.map (·.type)) (B.occurrence c.fields.length ([]) j c.indices)

/-- What stands before the indices in the type of a recursor. -/
def recCtx (B : Block) : Ctx := (B.recPrefix.map B.motiveFirst).reverse

end LeanRules.Block

namespace Soulgem.Own

open Lean (Name)

open LeanRules hiding Ctor

open LeanRules.Term

open Port (tm lv)

section

variable (E : LeanRules.Env) (b : RawBlock) (B : Block)

/-- What the family `f` may do: `i` impredicative, `k` recursors that compute on every proof, `p` projections, `e` eta, `l` recursors into
every sort. The record of a type in format 3.1.0 has none of these. There `p` is what the rules allow, `e` is `p` of a type that is not
recursive, and `l` holds if a recursor has one level parameter more than the types. -/
def FlagsOK (t : IndType) (f : Family) : Prop :=
  match t.flags with
  | .v320 i k p e l => f.hasEta = e ∧ f.hasProj = p ∧ B.largeElim = l ∧
    (e = true → p = true ∧ t.isRec = false) ∧
    (p = true → f.ctors.length = 1 ∧ f.indices = [] ∧ ∀ c ∈ f.ctors, ∀ a ∈ c.fields, a.level.LE B.level) ∧
    (k = true → B.KLike f) ∧
    (l = true → B.level.NeverProp ∨ B.own.length = 1 ∧ B.nested = [] ∧ (f.ctors = [] ∨ f.ctors.length = 1 ∧ (e || k) = true)) ∧
    if i then B.level.AlwaysProp ∧ p = false ∧ l = false else B.level.AlwaysProp → B.AllFields (·.level.AlwaysProp)
  | .v310 _ => (f.hasProj = true ↔ B.CanProj f) ∧ (f.hasEta = true ↔ f.hasProj = true ∧ t.isRec = false) ∧
    (B.largeElim = true ↔ ∃ R ∈ b.recs, R.params.length = b.params.length + 1)

/-- The type `t` of the record is the family `f`. -/
structure ReadsType (t : IndType) (f : Family) : Prop where
  nindices : t.nindices = f.indices.length
  flags : FlagsOK b B t f
  type : LeanRules.SameType E B.univs B.params.reverse (tm t.params (b.rest t.type)) (B.famType f)
  spelled : ∀ g l, ((t.type.cut b.nparams).bind fun x => x.2.cut t.nindices) = some (g, .sort l) →
    (B.famType f).EqUpToLevels (tm t.params (b.rest t.type))

/-- The constructor `k` of the type `t` is `c`. -/
structure ReadsCtor (t : IndType) (f : Family) (k : Soulgem.Ctor) (c : LeanRules.Ctor) : Prop where
  nfields : k.nfields = c.fields.length
  result : ∃ g as, k.type.cut (b.nparams + k.nfields) = some (g, Tree.apps (.const t.name (k.params.map .param)) as)
  type : (B.ctorType f c).EqUpToLevels (tm k.params (b.rest k.type))

/-- `cs` are the constructors of `b` after each container of `L` is replaced by a type of its own: those of `B`, of which no container has a
recursor that computes on every proof. -/
structure Splits (L : List Nest) (cs : List (List Tree)) : Prop where
  nests : B.nested.map (fun f => f.at B f.name) = (L.flatMap fun K => (List.range K.block.types.length).map K.type).map (tm b.params)
  types : ∀ (j : Nat) f, B.fams[j]? = some f → ∃ t, (b.unnestedTypes L)[j]? = some t ∧
    LeanRules.SameType E B.univs B.params.reverse (tm b.params t.2) (B.famType f)
  ctors : let B' := B.flat ((b.unnestedTypes L).map (·.1)); B'.own.map (fun f => f.ctors.map (B'.ctorType f)) = cs.map (·.map (tm b.params))
  shown : ∀ (j : Nat) f, B.fams[j]? = some f → ∀ c ∈ f.ctors, ShownCtor E (· < B.fams.length) (B.openCtor j c)
  noK : ∀ K ∈ L, K.block.isK ≠ some true

/-- `find` gives the record of a type. Containers that differ in names or kinds of binders or in annotations may count as different. The
records leave these out, so `b` may have marks in their place (`b'`). -/
def Unnested (find : Name → Option RawBlock) : Prop :=
  ∃ (b' : RawBlock) (L : List Nest) (cs : List (List Tree)), b'.unmark b.mark = b ∧ b'.Unnests find L cs ∧
    Splits E b B (L.map (·.unmark b.mark)) (cs.map (·.map (·.unmark b.mark)))

/-- The type of the major premise is spelled as a constant at parameters and indices. These parameters read no index, and they are those of the
family `f`. -/
def ReadsMajor (f : Family) (R : Recursor) : Prop :=
  ∃ g us as js C ls ps, R.type.cut (R.nparams + R.nmotives + R.nminors + R.nindices) = some (g, .pi (Tree.apps (.const f.name us) (as ++ js)) C) ∧
    js.length = R.nindices ∧ B.motiveFirst ((f.at B f.name).shift (B.fams.length + B.minors.length) 0) = apps (.const f.name ls) ps ∧
    LevelsEquiv (us.map (lv R.params)) ls ∧
    Each (fun a p => ∃ t, tm R.params a = t.shift R.nindices 0 ∧ SameTerm E B.recUnivs B.recCtx t p) as ps

/-- `R` is the recursor of the family `f`, which has the place `j`. `E` has the block. -/
structure ReadsRec (j : Nat) (f : Family) (R : Recursor) : Prop where
  name : R.name = B.recName j
  nparams : R.nparams = B.params.length
  nmotives : R.nmotives = B.motives.length
  nminors : R.nminors = B.minors.length
  nindices : R.nindices = f.indices.length
  levels : R.params.length = B.recUnivs
  major : ReadsMajor E B f R
  isK : R.k = true → B.fams.length = 1 ∧ B.KLike f
  count : R.rules.length = f.ctors.length ∨ R.rules = ([]) ∧ R.params.length = B.univs
  rules : ∀ (i : Nat) r, R.rules[i]? = some r → ∃ (q : Nat) (c : LeanRules.Ctor) (e : Eqn), f.ctors[i]? = some c ∧ B.allCtors[q]? = some (j, f, c) ∧ B.iotaEqns[q]? = some e ∧
    r.ctor = c.name ∧ r.nfields = c.fields.length ∧ SameTerm E e.univs ([]) (tm R.params r.rhs) e.rhs

end

/-- The record `b` states the block `B` over `E`. -/
structure ReadsBlock (find : Name → Option RawBlock) (E : LeanRules.Env) (b : RawBlock) (B : Block) : Prop where
  names : (LeanRules.Decl.induct B).consts.map (·.name) = b.names
  univs : b.params.length = B.univs
  nparams : b.nparams = B.params.length
  ntypes : b.types.length = B.own.length
  nested : b.types.length + b.nnested = B.fams.length
  isRec : ∀ t ∈ b.types, (t.isRec = true ↔ b.recursive)
  params : ∀ t, b.types[0]? = some t → ∃ T, tm t.params t.type = pis B.params T
  types : ∀ (s : Nat) t f, b.types[s]? = some t → B.own[s]? = some f → ReadsType E b B t f ∧ (b.ctorsOf t.name).length = f.ctors.length ∧
    ∀ (i : Nat) k c, (b.ctorsOf t.name)[i]? = some k → f.ctors[i]? = some c → ReadsCtor b B t f k c
  unnested : Unnested E b B find
  typed : ∀ m ∈ b.members, ∃ k ∈ (LeanRules.Decl.induct B).consts, k.name = m.name ∧ k.univs = m.params.length ∧
    LeanRules.SameType (.induct B :: E) k.univs ([]) (tm m.params m.type) k.type
  recs : ∀ R ∈ b.recs, ∃ j f, B.fams[j]? = some f ∧ ReadsRec (.induct B :: E) B j f R
  /-- In a block of one type the name `Eq` is that of the type. -/
  eqName : `Eq ∈ b.names → b.types.length = 1 → b.types.head?.map (·.name) = some `Eq
  /-- The fields of the block `leanIff` are stated as not recursive. -/
  iff : (∃ v, b = Short.leanIff v) → ∀ f ∈ B.fams, ∀ c ∈ f.ctors, ∀ a ∈ c.fields, a.recur = none

/-- The declaration of the file is `d`, the next one after `E`. -/
inductive States (find : Name → Option RawBlock) (E : LeanRules.Env) : Decl → LeanRules.Decl → Prop
  | axiom {c u} : c.params.Nodup → States find E (.axiom c u) (.axiom c.name c.params.length (tm c.params c.type))
  | def {c x h s l} : c.params.Nodup → States find E (.def c x h s l) (.def c.name c.params.length (tm c.params c.type) (tm c.params x))
  | opaque {c x u l} : c.params.Nodup → States find E (.opaque c x u l) (.opaque c.name c.params.length (tm c.params c.type) (tm c.params x))
  | thm {c x l} : c.params.Nodup → States find E (.thm c x l) (.theorem c.name c.params.length (tm c.params c.type) (tm c.params x))
  | quot {c k o} : States find E (.quot c k) (.quot o)
  | block {ts cs rs B} : ReadsBlock find E ⟨ts, cs, rs⟩ B → States find E (.inductive ts cs rs) (.induct B)

/-- The record of the type `a`, if it is declared in `us`. -/
def recordIn (us : List Decl) (a : Name) : Option RawBlock := us.findSome? fun
  | .inductive ts cs rs => if a ∈ ts.map (·.name) then some ⟨ts, cs, rs⟩ else none
  | _ => none

/-- `E` states the declarations `us`, each over those before it. The projections to proofs, which the rules of format 3.1.0 have, stand in no record. -/
inductive Built : LeanRules.Env → List Decl → Prop
  | nil : Built ([]) ([])
  | cons {E us u d} : Built E us → u ∉ us → States (recordIn us) E u d → Built (d :: E) (u :: us)
  | proofs {E us B} : Built E us → Built (.proofProjs B :: E) us

/-- The safe declarations use only safe declarations, and those of each closed set make up an environment that the rules of the format accept, in some
order, each theorem and opaque constant with its proof. The order may differ from that of the file. -/
def Typed (f : File) : Prop :=
  ∃ v us, Short.Units f v us ∧ Short.Closed us ∧ ∀ S ⊆ us, Short.Closed S → ∃ (E : LeanRules.Env) (ds : List Decl), E.WF v.legacy ∧ Built E ds ∧ ∀ u, u ∈ ds ↔ u ∈ S

end Soulgem.Own

end

/-! ## Soulgem.C.Fin.image_claim: the assumptions and the statement, 5 lines more -/

namespace Soulgem.C.Fin

/-- The same, and the safe declarations of an accepted file are well formed by the rules. A theorem counts as proved only if no
`UNPROVED` line names it. -/
theorem image_claim : Claim (Cpu.Performs image) Own.Typed := proof_omitted

end Soulgem.C.Fin

/-! ## Soulgem.C.Fin.image_ends: the definitions and the statement, 18 lines more -/

namespace Soulgem.Cpu

open X86 (Elf elf?)

/-- Process `i` may have to wait for another one of the run: for bytes in the pipe, for room in it (it takes 4096 bytes at least), or for a child. -/
def Waits (img : Bytes) (e : Elf) (k : Kernel) (i : Nat) (p : Proc) : Prop :=
  fetch img e p.cpu.pc = some .syscall ∧ match p.cpu.rax.toNat with
    | 0 => ∃ q, k.ends p.cpu.rdi.toNat = some q ∧ q.left = 0
    | 1 => ∃ q, k.ends p.cpu.rdi.toNat = some q ∧ 4096 < q.given.length + p.cpu.rdx.toNat
    | 61 => ∃ j p', j ≠ i ∧ k.Runs j p'
    | _ => False

/-- Nothing undescribed happens, and every run comes to a moment when none of its processes runs any more. This is said of the runs `r` that stand still
only while each process that is left may have to wait for another one. So Linux has to let the others go on. It does not while the program is
stopped, while nobody takes its output, while the file system of its input does not answer, or while `wait4` waits for a child from before the start. -/
def Ends (img : Bytes) : Prop :=
  ¬ Leads img .wild ∧ ∀ e (r : Nat → Kernel), elf? img = some e → Leads img (.live (r 0)) →
    (∀ n, Moves img e (r n) (.live (r (n + 1))) ∨ r (n + 1) = r n ∧ ∀ i p, (r n).Runs i p → Waits img e (r n) i p) → ∃ n, ∀ i p, ¬ (r n).Runs i p

end Soulgem.Cpu

namespace Soulgem.C.Fin

/-- Every run ends, whatever Linux answers, as long as it lets the program go on. -/
theorem image_ends : Cpu.Ends image := proof_omitted

end Soulgem.C.Fin

/-! ## Soulgem.File.Sound.no_false: the assumptions and the statement, 8 lines more -/

namespace Soulgem

open File

variable {f : File}

def absurdTree : Tree := .pi (.sort .zero) (.bvar 0)

/-- In a sound file, a proof of `∀ p : Prop, p` is unproved. -/
theorem File.Sound.no_false (h : f.Sound) {d : Decl} (hd : d ∈ f.decls) {t : Name}
    (hp : d.Proves t absurdTree) : f.Unproved t := proof_omitted

end Soulgem
