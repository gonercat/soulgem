module

public import Soulgem.Theory.Gate.Records
public import Soulgem.Statement.Usual

@[expose] public section

namespace Soulgem

deriving instance DecidableEq for QuotKind

def quotKind (c : Name) : QuotKind :=
  if c = `Quot then .type else if c = `Quot.mk then .ctor else if c = `Quot.lift then .lift else .ind

def fixedQuot (v : Version) (q : Const × QuotKind) : Prop :=
  quotType v q.1.name = some (q.1.params, q.1.type) ∧ q.2 = quotKind q.1.name

instance (v q) : Decidable (fixedQuot v q) := by unfold fixedQuot; infer_instance

open File (standardAxioms)

deriving instance DecidableEq for File.Stated

def Decl.usual (d : Decl) : Bool :=
  let v := ((d.consts.head?.bind (·.params.head?)).getD `u)
  match File.stated d with
  | some s => s ∈ File.usual v (.param v) ++ File.usual v (.max (.succ .zero) (.param v))
  | none => false

def IndType.given (t : IndType) : IndType := { t with nindices := 0, nnested := 0, isRec := false }

def Decl.copies (v : Version) : Decl → Bool
  | d@(.inductive ts cs rs) => match (d.consts.head?).bind (fixedRecord v ·.name) with
    | some (.block b) => d.infos.all (·.1) ∧ ts.map (·.given) = b.types.map (·.given) ∧
        cs.map (·.toConst) = b.ctors.map (·.toConst) ∧ rs.map (·.name) = b.recs.map (·.name)
    | _ => false
  | _ => false

def Decl.whole : Decl → Prop
  | .inductive ts cs rs => ∀ t ∈ ts, ts.head?.map (·.name) = t.all.head? ∧ (∀ n ∈ t.all, n ∈ ts.map (·.name)) ∧
      (∀ u ∈ ts, u.name ∈ t.all) ∧ (∀ n ∈ t.ctors, n ∈ cs.map (·.name)) ∧
      (t.all.head? = some t.name → ∀ n ∈ recNames t.all t.nnested, n ∈ rs.map (·.name))
  | _ => True

instance (d) : Decidable (Decl.whole d) := by unfold Decl.whole; split <;> infer_instance

/-- `d` is checked as a whole or not at all. -/
def Decl.pure (d : Decl) : Prop := (∀ x ∈ d.infos, x.1 = true) ∨ ∀ x ∈ d.infos, x.1 = false

instance (d) : Decidable (Decl.pure d) := by unfold Decl.pure; infer_instance

def File.usualAxiom (f : File) : Decl → Prop
  | .axiom c false => c.name ∈ standardAxioms → (Decl.axiom c false).usual ∧
      ∀ d ∈ f.decls, (∃ x ∈ d.consts, x.name ∈ c.name :: c.type.uses) → d.usual
  | _ => True

instance (f : File) : DecidablePred f.usualAxiom := fun d => by
  unfold File.usualAxiom
  split
  · next c => exact if h : (Decl.axiom c false).usual then decidable_of_iff (c.name ∈ standardAxioms →
        ∀ d ∈ f.decls, (∃ x ∈ d.consts, x.name ∈ c.name :: c.type.uses) → d.usual) (by simp [h])
      else decidable_of_iff (c.name ∉ standardAxioms) (by simp [h])
  · infer_instance

def Table.keeps (Φ : Table) (d : Decl) : Prop :=
  ∀ x ∈ d.consts, Φ.decl (Φ.home x.name) = Φ.fixed (Φ.home x.name)

instance (Φ : Table) (d) : Decidable (Φ.keeps d) := by unfold Table.keeps; infer_instance

instance (priority := high) (l : List Info) (m : List Name) : Decidable (∀ i ∈ l, i.name ∈ m) :=
  decidable_of_iff ((let s := Std.HashSet.ofList m; l.all fun i => s.contains i.name) = true)
    (by simp)

def RawDecl.filled : RawDecl → Prop | .block b => b.filled = b | _ => True

instance (d : RawDecl) : Decidable d.filled := by unfold RawDecl.filled; split <;> infer_instance

def File.nested (f : File) : Nat :=
  (((f.infos.filterMap (·.2.type?)).filter fun t => t.all.head? = some t.name).map (·.nnested)).sum

inductive Refusal
  | version
  | tooLarge
  | twice
  | member
  | generated
  | stray
  | quot
  | otherEq
  | split
  | altered
  | renamed
  | standardAxiom
  | repeated
deriving DecidableEq

def need (p : Prop) [Decidable p] (r : Refusal) : Except Refusal (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error r

def gate (f : File) : Except Refusal Table := do
  let types := f.infos.filterMap (·.2.type?)
  let some v := f.version | .error .version
  let _ ← need (∀ t ∈ types, t.flags.version = v) .version
  let _ ← need (f.infos.map (·.2.name)).Nodup .twice
  let _ ← need (f.nested ≤ f.infos.length) .tooLarge
  let some lines := f.lines | .error .member
  let ⟨h⟩ ← need (lines.flatMap fun x => x.2.declares x.1).Nodup .generated
  let Φ : Table := ⟨v, lines, h⟩
  let _ ← need (∀ i ∈ f.safe.filter Info.inBlock, i.name ∈ blockNames lines) .stray
  let _ ← need (∀ q ∈ f.quots, fixedQuot v q) .quot
  let _ ← need (∀ d ∈ f.decls, d.usual → Φ.keeps d)
    (if ∀ d ∈ f.decls, d.copies v → Φ.keeps d then .renamed else .altered)
  let _ ← need (f.quots ≠ [] → Φ.decl `Eq = Φ.fixed `Eq) .otherEq
  let _ ← need (∀ d ∈ f.decls, d.whole ∧ d.pure) .split
  let _ ← need (f.quots ≠ [] → ∀ x ∈ f.infos, x.2.name ∈ quotNames → x.2.quot?.isSome) .split
  let _ ← need (∀ d ∈ f.decls, f.usualAxiom d) .standardAxiom
  let _ ← need (∀ x ∈ lines, x.2.filled) .repeated
  return Φ

end Soulgem
