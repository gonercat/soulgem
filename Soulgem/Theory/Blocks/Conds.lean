module

public import Soulgem.Theory.Blocks.Arrow
public import Soulgem.Theory.Blocks.At

/-! With these facts on a skeleton and a record, the record reads at the entry of its block. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

def DSkel.typeRest (S : DSkel) (Φ : Table) (b : RawBlock) (k : Nat × Nat) (t : IndType) : Tree :=
  if k.1 = 0 then S.own.getD k.2 (.sort .zero) else (S.record Φ b k.1).rest t.type

structure RecordsOK (S : DSkel) (Φ : Table) (b : RawBlock) : Prop extends S.InstsOK Φ b where
  record : ∀ g, RecordOK (S.record Φ b g)
  nparams : b.nparams = S.np
  ownReads : ∀ A ∈ S.own, A.atoms = ∅ ∧ ∀ i, A.reads i → i < S.np
  indices : ∀ k ∈ S.classes Φ b, ∀ t, (S.record Φ b k.1).types[k.2]? = some t → ∃ x, (S.typeRest Φ b k t).cut t.nindices = some x
  inst : ∀ (g : Nat) J, S.insts[g]? = some J → J.params.length = (recordOf Φ b J.head).nparams ∧ J.levels.length = (recordOf Φ b J.head).params.length

def DForm.LevelsIn (ps : List Name) : DForm → Prop
  | .const => True
  | .pi A φ => A.levelsIn ps ∧ φ.LevelsIn ps
  | .recur _ is => ∀ t ∈ is, t.levelsIn ps

def DSkel.ntypes (S : DSkel) (Φ : Table) (b : RawBlock) (g : Nat) : Nat := (S.record Φ b g).types.length + if g = 0 then 0 else b.types.length

def DSkel.ctorIn (S : DSkel) (k : Nat × Nat) (c : Nat) : Option DCtor := match k.1 with
  | 0 => DGroup.ctor ⟨S.own, S.ctors⟩ k.2 c
  | g + 1 => (S.insts[g]?).bind fun J => J.group.ctor k.2 c

structure FormsOK (S : DSkel) (Φ : Table) (b : RawBlock) : Prop where
  ctor : ∀ k ∈ S.classes Φ b, ∀ c q, (S.ctorsAt Φ b k)[c]? = some q → ∃ C, S.ctorIn k c = some C ∧ C.fields.length = q.nfields ∧
    (S.formsAt k c).length = q.nfields ∧
    ∀ (f : Nat) φ, (S.formsAt k c)[f]? = some φ → (φ = .const ∨ φ.Rec) ∧ φ.ReadsIn (FormReads S (S.ntypes Φ b k.1) f) 0 ∧ φ.LevelsIn b.params ∧
      φ.ClassIn (· ∈ S.classes Φ b)

def DSkel.KFits (S : DSkel) (Φ : Table) (b : RawBlock) (k : Nat × Nat) : Prop :=
  ZeroIn b.params (S.open_ (b := b)).level ∧ (S.classes Φ b).length = 1 ∧
    ∃ q, S.ctorsAt Φ b k = [q] ∧ q.nfields = 0

def RecCond (S : DSkel) (Φ : Table) (b : RawBlock) (A : Name → Nat → Prop) (rn : Nat × Nat → Name) (R : Recursor) : Prop :=
  ∃ k ls u, k ∈ S.classes Φ b ∧ R.name = rn k ∧ recRaw b.params.length R.params = some (ls, u) ∧
    (R.params.length = b.params.length + 1 → (S.open_ (b := b)).Large) ∧
    (R.nparams = S.np ∧ R.nmotives = (S.classes Φ b).length ∧ R.nminors = (S.minors Φ b).length ∧ R.nindices = (S.typeAt Φ b k).nindices) ∧
    (∀ m, ¬ A (S.typeAt Φ b k).name m) ∧ Sim A (S.recType Φ b ls u k) R.type ∧
    (R.k = true → S.KFits Φ b k) ∧ (R.rules.length = (S.ctorsAt Φ b k).length ∨ R.rules = [] ∧ R.params.length = b.params.length) ∧
    ∀ (c : Nat) r, R.rules[c]? = some r → ∃ q, (S.ctorsAt Φ b k)[c]? = some q ∧ r.ctor = q.name ∧ r.nfields = q.nfields ∧ r.rhs.levelsIn R.params ∧
      Sim A (S.ruleTerm Φ b ls u rn (R.params.map .param) k c) r.rhs

def DSkel.recNameAt (S : DSkel) (Φ : Table) (b : RawBlock) (k : Nat × Nat) : Name :=
  (recNames (b.types.map (·.name)) b.nnested).getD ((S.classes Φ b).idxOf k) .anonymous

structure RecsOK (S : DSkel) (Φ : Table) (b : RawBlock) (A : Name → Nat → Prop) : Prop where
  conds : ∀ R ∈ b.recs, RecCond S Φ b A (S.recNameAt Φ b) R
  all : ∀ k ∈ S.classes Φ b, ∃ R ∈ b.recs, R.name = S.recNameAt Φ b k
  params : ∀ R ∈ b.recs, ∀ R' ∈ b.recs, R.params.length = R'.params.length
  large : b.LargeOK

end Soulgem
