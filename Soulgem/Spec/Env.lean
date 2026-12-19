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
variable (tr : Translated) (b : SBlock) (nuser : Nat)

/-- Admissibility of a nested declaration `u` translated to `tr`, over the earlier blocks `rec`. -/
def NestedWF (rec : List RBlock) (env : VEnv) (u : UDecl) (fams : List Fam) : Prop :=
  b.Certifies u.uvars u.nparams tr.types ∧ b.WF env ∧ RestoreSafe tr b nuser = true ∧
  AuxFresh b nuser env ∧ AuxMembers tr b nuser = true ∧ RecNames b nuser = true ∧
  ∃ envT, b.add env = some envT ∧
    FamsOK (certTr tr rec fams) b nuser rec env envT fams ∧ CertsOK tr b nuser rec fams envT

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

inductive Admits (base : VEnv) : VEnv → List RBlock → Prop where
  | base : Admits base base []
  | «def» {env env' : VEnv} {rec : List RBlock} {ci : VDefVal} : Admits base env rec →
    DefWF env ci → env.addConst ci.name ci.toVConstant = some env' → IsLitNameG ci.name = false →
    Admits base (env'.addDefEq ci.toDefEq) rec
  | «opaque» {env env' : VEnv} {rec : List RBlock} {ci : VDefVal} : Admits base env rec →
    DefWF env ci → env.addConst ci.name ci.toVConstant = some env' →
    (IsLitNameG ci.name = true → (∃ s, ci = litVal s) ∨ ∃ s, ci = litValQ s) → Admits base env' rec
  | plain {env env' : VEnv} {rec : List RBlock} {b : SBlock} : Admits base env rec →
    b.WF env → b.add env = some env' → NewNotLit env (b.addEta env') →
    Admits base (b.addEta env') (rec ++ [RBlock.plain b])
  -- inductive.cpp:28-33 is_non_rec_structure
  | plainNoEta {env env' : VEnv} {rec : List RBlock} {b : SBlock} : Admits base env rec →
    b.WF env → b.add env = some env' → NewNotLit env env' → Admits base env' (rec ++ [RBlock.plain b])
  | etaProj {env : VEnv} {rec : List RBlock} {b : SBlock} {c : SCtor} {nm : List Name} :
    Admits base env rec → RBlock.plain b ∈ rec → b.etaCtor? = some c → nm.length = c.fields.length →
    (∀ i < nm.length, env.constants (nm.getD i .anonymous) =
      some ⟨b.uvars, b.projTyP (nm.getD · .anonymous) c i⟩) →
    (∀ i < nm.length, (c.fields[i]!).sort.isAlwaysZero = false →
      env.defeqs (b.projDefVal (nm.getD i .anonymous) (nm.getD · .anonymous) c i).toDefEq) →
    Admits base (env.addDefEq (b.etaRuleP (nm.getD · .anonymous) c)) rec
  -- type_checker.cpp:247-292 infer_proj
  | smallProj {env env' : VEnv} {rec : List RBlock} {r : RBlock} {j : Nat} {c : SCtor} {nm : Nat → Name} :
    Admits base env rec → r ∈ rec → j < r.nuser → r.b.smallCtor? j = some c →
    (∀ i < c.fields.length, IsLitNameG (nm i) = false) → (∀ i < c.fields.length, nm i ∉ r.restoredNames) →
    r.addPiProj nm j c env = some env' → Admits base env' rec
  -- type_checker.cpp:851 try_eta_struct_core
  | smallEta {env : VEnv} {rec : List RBlock} {r : RBlock} {j : Nat} {c : SCtor} {nm : Nat → Name} :
    Admits base env rec → r ∈ rec → j < r.nuser → r.b.smallCtor? j = some c → r.b.nonRec = true →
    (r.b.types[j]!).indices = [] → (∀ i < c.fields.length, nm i ∉ r.restoredNames) →
    (∀ i < c.fields.length, env.constants (nm i) = some ⟨r.b.uvars, r.restoreP (r.b.projTyPM nm j c i)⟩) →
    (∀ i < c.fields.length, env.defeqs (r.piIota nm c i)) →
    Admits base (env.addDefEq (r.b.etaRulePM nm j c)) rec
  -- inductive.cpp:369-388 is_valid_ind_app, 424-442 check_positivity
  | coreRecord {env : VEnv} {rec : List RBlock} : Admits base env rec → Core.NonemptyIn base →
    (∀ r ∈ rec, ∀ t ∈ r.b.types.take r.nuser, t.name ≠ `Nonempty) →
    Admits base env (rec ++ [RBlock.plain Core.nonemptyBlock])
  | nested {env env' : VEnv} {rec : List RBlock} {u : UDecl} {b : SBlock} {tr : Translated}
      {fams : List Fam} :
    Admits base env rec → TrExtends u tr →
    NestedWF tr b u.types.length rec env u fams → addNested tr b u.types.length env = some env' →
    NewNotLit env (addCertified tr b u.types.length rec fams env') →
    Admits base (addCertified tr b u.types.length rec fams env')
      (rec ++ [{ b, nuser := u.types.length, tr }])
  -- inductive.h:92-95; type_checker.cpp:417-418, 1102-1112
  | litEq {env : VEnv} {rec : List RBlock} {s : String} : Admits base env rec →
    env.constants (litName s) = some ⟨0, strTy⟩ → env.IsDefEq 0 [] (strC s) (templ s) strTy →
    Admits base (env.addDefEq (litRule s)) rec
  | litEqQ {env : VEnv} {rec : List RBlock} {s : String} : Admits base env rec →
    env.constants (litNameQ s) = some ⟨0, strTy⟩ → env.IsDefEq 0 [] (strCQ s) (templQ s) strTy →
    Admits base (env.addDefEq (litRuleQ s)) rec
  -- quot.cpp:47-56 add_quot, 19-45 check_eq_type
  | quot {env env' : VEnv} {rec : List RBlock} : Admits base env rec → env.QuotReady → env.addQuot = some env' →
    Admits base env' rec

end Soulgem.Spec
