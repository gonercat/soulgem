module

public import Soulgem.Spec.Cert
public import Soulgem.Spec.Lit
public import Soulgem.Spec.Eta
public import Soulgem.Spec.CoreBlock
public import Soulgem.Base
public import Lean4Lean.Theory.Quot
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # The specification's environments -/

namespace Soulgem.Spec
open Lean4Lean

section
variable (kp : KProfile) (tr : Translated) (b : SBlock) (nuser : Nat)

/-- Admissibility of a nested declaration `u` translated to `tr`, over the earlier blocks `rec`. -/
def NestedWF (rec : List RBlock) (env : VEnv) (u : UDecl) (fams : List Fam) : Prop :=
  b.Certifies u.uvars u.nparams tr.types ∧ b.WF env ∧ RestoreSafe kp tr b nuser = true ∧
  AuxFresh b nuser env ∧ AuxMembers tr b nuser = true ∧ RecNames b nuser = true ∧
  ∃ envT, b.add kp env = some envT ∧
    FamsOK kp (certTr tr rec fams) b nuser rec env envT fams ∧ CertsOK tr b nuser rec fams envT

end

def RBlock.plain (b : SBlock) : RBlock := { b, nuser := b.ntypes, tr := ⟨[], []⟩ }

/-! ## Hidden projections of a record (G2, G15; Spec/Eta.lean `smallCtor?`) -/

def RBlock.restoreP (r : RBlock) (e : VExpr) : VExpr :=
  if r.tr.aux.isEmpty then e else r.tr.restore (auxRecTable r.b r.nuser) r.b.nparams e

def RBlock.restoredNames (r : RBlock) : List Name :=
  auxNames r.tr r.b r.nuser ++ (List.range (r.b.ntypes - r.nuser)).map fun i => r.b.recName (r.nuser + i)

def RBlock.piConsts (r : RBlock) (nm : Nat → Name) (j : Nat) (c : SCtor) : List (Name × VConstant) :=
  (List.range c.fields.length).map fun i => (nm i, ⟨r.b.uvars, r.restoreP (r.b.projTyPM nm j c i)⟩)

def RBlock.piIota (r : RBlock) (nm : Nat → Name) (c : SCtor) (i : Nat) : VDefEq :=
  let d := r.b.projIotaPM nm c i
  { d with lhs := r.restoreP d.lhs, rhs := r.restoreP d.rhs, type := r.restoreP d.type }

def RBlock.addPiProj (r : RBlock) (nm : Nat → Name) (j : Nat) (c : SCtor) (env : VEnv) : Option VEnv := do
  let env ← (r.piConsts nm j c).foldlM (fun e p => e.addConst p.1 p.2) env
  return (List.range c.fields.length).foldl (fun e i => e.addDefEq (r.piIota nm c i)) env

def quotTyMax1 : VExpr → VExpr
  | .forallE A (.forallE B (.sort l)) => .forallE A (.forallE B (.sort (.max (.succ .zero) l)))
  | e => e

def quotConstK (kp : KProfile) : VConstant := bif kp.quotMax1 then { quotConst with type := quotTyMax1 quotConst.type } else quotConst

theorem quotConstK_k436 : quotConstK .k436 = quotConst := rfl

def addQuotK (kp : KProfile) (env : VEnv) : Option VEnv := do
  let env ← env.addConst ``Quot (quotConstK kp)
  let env ← env.addConst ``Quot.mk quotMkConst
  let env ← env.addConst ``Quot.lift quotLiftConst
  let env ← env.addConst ``Quot.ind quotIndConst
  env.addDefEq quotDefEq

theorem addQuotK_k436 (env : VEnv) : addQuotK .k436 env = env.addQuot := rfl

inductive Admits (kp : KProfile) (base : VEnv) : VEnv → List RBlock → Prop where
  | base : Admits kp base base []
  | «def» {env env' : VEnv} {rec : List RBlock} {ci : VDefVal} : Admits kp base env rec →
    DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → IsLitNameG ci.name = false →
    Admits kp base (env'.addDefEq ci.toDefEq) rec
  | «opaque» {env env' : VEnv} {rec : List RBlock} {ci : VDefVal} : Admits kp base env rec →
    DefWF env ci → env.addConst ci.name ci.toVConstant = some env' →
    (IsLitNameG ci.name = true → (∃ s, ci = litVal s) ∨ ∃ s, ci = litValQ s) → Admits kp base env' rec
  | plain {env env' : VEnv} {rec : List RBlock} {b : SBlock} : Admits kp base env rec →
    b.WF env → b.add kp env = some env' → NewNotLit env (b.addEta kp env') →
    Admits kp base (b.addEta kp env') (rec ++ [RBlock.plain b])
  | plainNoEta {env env' : VEnv} {rec : List RBlock} {b : SBlock} : Admits kp base env rec →
    b.WF env → b.add kp env = some env' → NewNotLit env env' → Admits kp base env' (rec ++ [RBlock.plain b])
  | etaProj {env : VEnv} {rec : List RBlock} {b : SBlock} {c : SCtor} {nm : List Name} :
    Admits kp base env rec → RBlock.plain b ∈ rec → b.etaCtor? kp = some c → nm.length = c.fields.length →
    (∀ i < nm.length, env.constants (nm.getD i .anonymous) =
      some ⟨b.uvars, b.projTyP kp (nm.getD · .anonymous) c i⟩) →
    (∀ i < nm.length, (c.fields[i]!).sort.isAlwaysZero = false →
      env.defeqs (b.projDefVal kp (nm.getD i .anonymous) (nm.getD · .anonymous) c i).toDefEq) →
    Admits kp base (env.addDefEq (b.etaRuleP (nm.getD · .anonymous) c)) rec
  | smallProj {env env' : VEnv} {rec : List RBlock} {r : RBlock} {j : Nat} {c : SCtor} {nm : Nat → Name} :
    Admits kp base env rec → r ∈ rec → j < r.nuser → r.b.smallCtor? kp j = some c →
    (∀ i < c.fields.length, IsLitNameG (nm i) = false) → (∀ i < c.fields.length, nm i ∉ r.restoredNames) →
    r.addPiProj nm j c env = some env' → Admits kp base env' rec
  | smallEta {env : VEnv} {rec : List RBlock} {r : RBlock} {j : Nat} {c : SCtor} {nm : Nat → Name} :
    Admits kp base env rec → r ∈ rec → j < r.nuser → r.b.smallCtor? kp j = some c → r.b.nonRec = true →
    (r.b.types[j]!).indices = [] → (∀ i < c.fields.length, nm i ∉ r.restoredNames) →
    (∀ i < c.fields.length, env.constants (nm i) = some ⟨r.b.uvars, r.restoreP (r.b.projTyPM nm j c i)⟩) →
    (∀ i < c.fields.length, env.defeqs (r.piIota nm c i)) →
    Admits kp base (env.addDefEq (r.b.etaRulePM nm j c)) rec
  | coreRecord {env : VEnv} {rec : List RBlock} : Admits kp base env rec → Core.NonemptyIn kp base →
    (∀ r ∈ rec, ∀ t ∈ r.b.types.take r.nuser, t.name ≠ `Nonempty) →
    Admits kp base env (rec ++ [RBlock.plain Core.nonemptyBlock])
  | nested {env env' : VEnv} {rec : List RBlock} {u : UDecl} {b : SBlock} {tr : Translated}
      {fams : List Fam} :
    Admits kp base env rec → TrExtends u tr →
    NestedWF kp tr b u.types.length rec env u fams → addNested kp tr b u.types.length env = some env' →
    NewNotLit env (addCertified kp tr b u.types.length rec fams env') →
    Admits kp base (addCertified kp tr b u.types.length rec fams env')
      (rec ++ [{ b, nuser := u.types.length, tr }])
  | litEq {env : VEnv} {rec : List RBlock} {s : String} : Admits kp base env rec →
    env.constants (litName s) = some ⟨0, strTy⟩ → env.IsDefEq 0 [] (strC s) (templ s) strTy →
    Admits kp base (env.addDefEq (litRule s)) rec
  | litEqQ {env : VEnv} {rec : List RBlock} {s : String} : Admits kp base env rec →
    env.constants (litNameQ s) = some ⟨0, strTy⟩ → env.IsDefEq 0 [] (strCQ s) (templQ s) strTy →
    Admits kp base (env.addDefEq (litRuleQ s)) rec
  | quot {env env' : VEnv} {rec : List RBlock} : Admits kp base env rec → env.QuotReady → addQuotK kp env = some env' →
    Admits kp base env' rec

end Soulgem.Spec
