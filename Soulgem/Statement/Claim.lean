module

public import Soulgem.Statement.Usual
public import Soulgem.Statement.TrueLine
public import Soulgem.Statement.Run
public import Soulgem.Statement.DenotesDef

@[expose] public section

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
