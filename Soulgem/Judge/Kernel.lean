module

public import Soulgem.Judge.Facts
public import Soulgem.Judge.Cert
public import Soulgem.Theory.Gate.Fixed

/-! What the proof of the program takes from a theory for one file: a judgement with its laws and the facts of the file, and
for each kind of declaration a rule that accepts it. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

def ext (Φ : Table) (c : Name) (p : Option Tree) : Set Name :=
  match Φ.decl c with
  | none => ∅
  | some (.block b) => (RawDecl.block b).consts Φ \ {c}
  | some d => d.consts Φ ∪ (match p with | none => ∅ | some t => t.consts Φ)

def StandardAxioms : Set Name := {`propext, `Classical.choice, `Quot.sound}

def StatementReaches (Φ : Table) : Name → Name → Prop :=
  Reach fun x y => ∃ d, Φ.decl x = some d ∧ y ∈ d.consts Φ

/-- A standard axiom is one of the three names with its whole closure equal to our copies. -/
def IsStandard (Φ : Table) (c : Name) : Prop :=
  c ∈ StandardAxioms ∧ ∀ a, StatementReaches Φ c a → Φ.decl a = Φ.fixed a

def ExtraAxiom (Φ : Table) (c : Name) : Prop :=
  (∃ ps A, Φ.decl c = some (.axiom ps A)) ∧ ¬ IsStandard Φ c

structure Mark (Φ : Table) (Ok : Name → Option Tree → Prop) (rank : Name → Nat) (out : Name → Bool) (c : Name)
    (p : Option Tree) : Prop where
  checked : Ok c p
  down : ∀ a ∈ ext Φ c p, a ∈ Φ.safe ∧ rank a < rank c
  outside : out c = true ↔ ExtraAxiom Φ c ∨ ∃ a ∈ ext Φ c p, out a = true

/-- Levels that are pairwise different parameters. -/
structure Params (ps : List Name) (us : List RawLevel) : Prop where
  length : us.length = ps.length
  nodup : ps.Nodup
  each : ∃ pn : Nat → Name, Function.Injective pn ∧ ∀ j (h : j < us.length), LevelEq us[j] (.param (pn j))

structure RecPlain (ps : List Name) (t : Tree) : Prop where
  atoms : t.atoms = ∅
  levels : t.levelsIn ps = true

/-- Every use of a constant and every sort in the term is one that the budget is made for. -/
def Tree.Uses (use : Name → List RawLevel → Prop) (sort : RawLevel → Prop) : Tree → Prop
  | .bvar _ | .lit _ | .atom _ _ => True
  | .sort l => sort l
  | .const c ls => use c ls
  | .app f a => f.Uses use sort ∧ a.Uses use sort
  | .lam A b | .pi A b => A.Uses use sort ∧ b.Uses use sort
  | .letE A v b => A.Uses use sort ∧ v.Uses use sort ∧ b.Uses use sort
  | .proj _ _ e => e.Uses use sort

/-- `t` at the levels `us` fits in every world of `At`. -/
def FitsFact {B : Judge Φ} (At : World B → Prop) (ps : List Name) (us : List RawLevel) (t : Tree) : Prop :=
  ∀ w : World B, At w → w.Sat (t.instL ps us) → w.Fits (t.instL ps us)

/-- What a run shows of the type of a declaration: `Z` holds of its level. -/
structure TypeShown {B : Judge Φ} (At : World B → Prop) (ps : List Name) (us : List RawLevel) (Z : RawLevel → Prop) (A : Tree) : Prop where
  params : Params ps us
  plain : RecPlain ps A
  typed : TypeFact B ps us Z A
  fits : FitsFact At ps us A

structure ValueShown {B : Judge Φ} (At : World B → Prop) (ps : List Name) (us : List RawLevel) (A p : Tree) : Prop where
  plain : RecPlain ps p
  typed : ValueFact B ps us A p
  fits : FitsFact At ps us p

structure Kernel (Φ : Table) where
  B : Judge Φ
  law : B.Lawful
  facts : B.Facts
  rank : Name → Nat
  use : Name → List RawLevel → Prop
  sort : RawLevel → Prop
  /-- The worlds with room for the declaration. -/
  At : Name → World B → Prop
  typed : ∀ c ps A ls, Φ.typeOf c = some (ps, A) → ls.length = ps.length → (∀ l ∈ ls, LevelEq l .zero) →
    Always B (.const c ls) (A.instL ps ls)
  fits : ∀ c ps us (t : Tree), Params ps us → t.Uses use sort → (∀ l ∈ t.lits, LitTyped B l) →
    (∀ a ∈ t.consts Φ, rank a < rank c) → FitsFact (At c) ps us t
  /-- A term without level parameters has room wherever its constants are declared. -/
  fitsClosed : ∀ t : Tree, t.levelsIn ([]) = true → t.Uses use sort → (∀ l ∈ t.lits, LitTyped B l) → ∀ w : World B, w.Sat t → w.Fits t
  Ok : Name → Option Tree → Prop
  okAxiom : ∀ {c ps A us Z}, Φ.decl c = some (.axiom ps A) → TypeShown (At c) ps us Z A → Ok c none
  okDef : ∀ {c ps A p us Z}, Φ.decl c = some (.def ps A p) → TypeShown (At c) ps us Z A → ValueShown (At c) ps us A p → Ok c none
  okOpaque : ∀ {c ps A p us Z}, Φ.decl c = some (.opaque ps A) → TypeShown (At c) ps us Z A → ValueShown (At c) ps us A p → Ok c (some p)
  okThm : ∀ {c ps A p us Z}, Φ.decl c = some (.thm ps A) → (∀ l, Z l → LevelEq l .zero) → TypeShown (At c) ps us Z A →
    ValueShown (At c) ps us A p → Ok c (some p)
  okQuot : ∀ {q}, Φ.decl q = some .quot → Φ.decl `Eq = Φ.fixed `Eq → Ok q none

instance (K : Kernel Φ) : K.B.Lawful := K.law

theorem Kernel.const (K : Kernel Φ) : ConstLaw K.B := K.facts.const
theorem Kernel.lit (K : Kernel Φ) : LitExpand K.B := K.facts.lit

end Soulgem
