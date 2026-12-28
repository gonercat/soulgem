module

public import Soulgem.Theory.Blocks.RecOf
public import Soulgem.Theory.Blocks.Transfer
public import Soulgem.Theory.Blocks.Reads
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate
public import Soulgem.Theory.Typing.Basics
public import Soulgem.Theory.Blocks.RawTerms

/-! A record reads at the entry of its block, from the skeleton and raw conditions. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table} {pl : Place}

def IndType.predicative (t : IndType) : Bool :=
  match t.flags with
  | .v320 i _ _ _ _ => !i
  | _ => false

namespace Skel

variable (S : Skel)

def Below (l : RawLevel) : Prop := LeIn S.lps l S.level

def Small (s : Nat) : Prop :=
  ∃ T C, S.types[s]? = some T ∧ T.ctors = [C] ∧ T.indices = [] ∧ ∀ y ∈ C.fields, S.Below y.2

/-- The recursors may go into every sort: `CanLargeElim` or `OlderLargeElim` of the rules. -/
def Large : Prop :=
  LeIn S.lps (.succ .zero) S.level ∨ S.insts = [] ∧ S.types.length = 1 ∧
    ∀ T ∈ S.types, T.ctors.length ≤ 1 ∧ ∀ C ∈ T.ctors, (C.fields.map Prod.fst).Nodup ∧
      ∀ y ∈ C.fields, ZeroIn S.lps y.2 ∨ Tree.atom y.1.1 y.1.2 ∈ C.targets ∨ S.eta.getD 0 false = true ∧ S.Below y.2

/-- Lean 4.38 lets the recursors into every sort; `e`: the eta flag or `isK`. -/
def DataElim (e : Bool) : Prop :=
  LeIn S.lps (.succ .zero) S.level ∨ S.insts = [] ∧ S.types.length = 1 ∧
    ∀ T ∈ S.types, T.ctors = [] ∨ ∃ C, T.ctors = [C] ∧ e = true

def Proofs : Prop :=
  ZeroIn S.lps S.level → ∀ T ∈ S.types, ∀ C ∈ T.ctors, ∀ y ∈ C.fields,
    ZeroIn S.lps y.2

def ProofsIn (Φ : Table) : Prop :=
  S.Proofs ∧ (ZeroIn S.lps S.level → ∀ J ∈ S.insts, ∀ b', Φ.decl J.head = some (.block b') →
    ∃ t ∈ b'.types, t.predicative = true)

variable {S}

end Skel

def FlagsSyn (S : Skel) (Φ : Table) (b : RawBlock) (s : Nat) (t : IndType) (nf : Prop) : Prop :=
  match t.flags with
  | .v310 _ => S.eta.getD s false = true ↔ t.isRec = false ∧ S.Small s
  | .v320 i k p e l => S.eta.getD s false = e ∧ (e = true → p = true ∧ b.types.length = 1 ∧ t.isRec = false) ∧ (p = true → S.Small s) ∧
      (k = true → nf) ∧ (l = true → S.DataElim (e || k)) ∧
      (if i then ZeroIn S.lps S.level ∧ p = false ∧ l = false else S.ProofsIn Φ)

structure _root_.Soulgem.RawBlock.LargeOK (b : RawBlock) : Prop where
  types : ∀ t ∈ b.types, b.isLarge = match t.flags with | .v310 _ => none | .v320 _ _ _ _ l => some l
  recs : ∀ R ∈ b.recs, R.params.length = b.params.length + 1 → b.isLarge ≠ some false

variable {S : Skel} {b : RawBlock} {A : Name → Nat → Prop}

end Soulgem
