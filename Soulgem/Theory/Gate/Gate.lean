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

def Decl.whole : Decl → Prop
  | .inductive ts cs rs => ∀ t ∈ ts, ts.head?.map (·.name) = t.all.head? ∧ (∀ n ∈ t.all, n ∈ ts.map (·.name)) ∧
      (∀ u ∈ ts, u.name ∈ t.all) ∧ (∀ n ∈ t.ctors, n ∈ cs.map (·.name)) ∧
      (t.all.head? = some t.name → ∀ n ∈ recNames t.all t.nnested, n ∈ rs.map (·.name))
  | _ => True

instance (d) : Decidable (Decl.whole d) := by unfold Decl.whole; split <;> infer_instance

/-- `d` is checked as a whole or not at all. -/
def Decl.pure (d : Decl) : Prop := (∀ x ∈ d.infos, x.1 = true) ∨ ∀ x ∈ d.infos, x.1 = false

instance (d) : Decidable (Decl.pure d) := by unfold Decl.pure; infer_instance

def Table.keeps (Φ : Table) (d : Decl) : Prop :=
  ∀ x ∈ d.consts, Φ.decl (Φ.home x.name) = Φ.fixed (Φ.home x.name)

instance (Φ : Table) (d) : Decidable (Φ.keeps d) := by unfold Table.keeps; infer_instance

instance (priority := high) (l : List Info) (m : List Name) : Decidable (∀ i ∈ l, i.name ∈ m) :=
  decidable_of_iff ((let s := Std.HashSet.ofList m; l.all fun i => s.contains i.name) = true)
    (by simp)

end Soulgem
