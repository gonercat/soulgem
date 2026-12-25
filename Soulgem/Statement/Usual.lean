module

public import Soulgem.Statement.Format

@[expose] public section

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

end File

end Soulgem
