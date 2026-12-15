import Soulgem.Spec.Cert
import Soulgem.Spec.Lit
import Soulgem.Spec.Eta
import Soulgem.Spec.CoreBlock
import Soulgem.Base
import Lean4Lean.Theory.Quot

/-!
# The specification's environments

`Admits base env rec`: `env` extends `base` by definitions, opaque constants, plain and nested
blocks, structure eta through projection functions, string literals' equations and the quotient; `rec` records the
inductive blocks. A constant with a reserved name (`IsLitNameG`) is a string literal constant at its template value
(`litVal`, or `litValQ` when the template's proofs are slot constants), introduced by the `opaque` step alone; no other step adds one.

A nested step takes its translation `tr` as data: `TrExtends` ties its first types to the user declaration, and
`NestedWF`'s families read each auxiliary type's container from `rec`. A block enters `rec` through its own declaration
step, or, for `Nonempty`, through `coreRecord`, which records Core's literal block, whose constants are already in
`base`; so the record always describes what the environment contains. `Eq` and `Iff` are not recorded, so nothing
nests through them, as the kernel's source refuses every such block (`is_valid_ind_app`,
inductive.cpp 369-388, whose index test is lines 383-386; `check_positivity`, 424-442, whose binding-domain test is
lines 429-431).
-/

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

/-- The record entry of a plain block. -/
def RBlock.plain (b : SBlock) : RBlock := { b, nuser := b.ntypes, tr := ⟨[], []⟩ }

/-! ## Hidden projections of a record (Spec/Eta.lean `smallCtor?`) -/

/-- A closed term over a record's block, its first `nparams` binders the parameters, restored to the environment's
constants: a nested record's auxiliary types become their keys (`Translated.restore`, as `nestedRecs` restores
recursor types); the identity on a record with no auxiliary type. -/
def RBlock.restoreP (r : RBlock) (e : VExpr) : VExpr :=
  if r.tr.aux.isEmpty then e else r.tr.restore (auxRecTable r.b r.nuser) r.b.nparams e

/-- The names `restoreP` rewrites whatever their arguments (`restoreNode`): the record's auxiliary types, their
constructors and their recursors (`RestoreSafe`'s `ms`). A hidden projection may not take one of them, or its type and
iota rule would be restored into another constant's (K1). Empty on a plain record. -/
def RBlock.restoredNames (r : RBlock) : List Name :=
  auxNames r.tr r.b r.nuser ++ (List.range (r.b.ntypes - r.nuser)).map fun i => r.b.recName (r.nuser + i)

/-- The hidden projection constants of member `j` (constructor `c`), named by `nm`, at their restored types. -/
def RBlock.piConsts (r : RBlock) (nm : Nat → Name) (j : Nat) (c : SCtor) : List (Name × VConstant) :=
  (List.range c.fields.length).map fun i => (nm i, ⟨r.b.uvars, r.restoreP (r.b.projTyPM nm j c i)⟩)

/-- Field `i`'s projection-iota rule, restored. -/
def RBlock.piIota (r : RBlock) (nm : Nat → Name) (c : SCtor) (i : Nat) : VDefEq :=
  let d := r.b.projIotaPM nm c i
  { d with lhs := r.restoreP d.lhs, rhs := r.restoreP d.rhs, type := r.restoreP d.type }

/-- The environment with member `j`'s hidden projections and their iota rules; `none` when a name is taken. -/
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
  /-- A plain block without its eta rules: the kernel gives structure and unit-like eta only to a block whose declaration
  is not recursive (`is_non_rec_structure`, inductive.cpp 28-33), which Spec's `nonRec` reads on the image's fields
  only. A smaller environment than `plain`'s. -/
  | plainNoEta {env env' : VEnv} {rec : List RBlock} {b : SBlock} : Admits base env rec →
    b.WF env → b.add env = some env' → NewNotLit env env' → Admits base env' (rec ++ [RBlock.plain b])
  /-- Structure eta through named projection functions: a constant per field of a plain block. -/
  | etaProj {env : VEnv} {rec : List RBlock} {b : SBlock} {c : SCtor} {nm : List Name} :
    Admits base env rec → RBlock.plain b ∈ rec → b.etaCtor? = some c → nm.length = c.fields.length →
    (∀ i < nm.length, env.constants (nm.getD i .anonymous) =
      some ⟨b.uvars, b.projTyP (nm.getD · .anonymous) c i⟩) →
    (∀ i < nm.length, (c.fields[i]!).sort.isAlwaysZero = false →
      env.defeqs (b.projDefVal (nm.getD i .anonymous) (nm.getD · .anonymous) c i).toDefEq) →
    Admits base (env.addDefEq (b.etaRuleP (nm.getD · .anonymous) c)) rec
  /-- Hidden projections of a small member: a valueless constant per field of user member `j` of a recorded
  block, typed as the kernel's `infer_proj` types the projection, with its iota rule. The constants are fresh
  (`addConst`) and are not literal names. No typing premise: `smallCtor?` and the block's own `WF` decide (the
  model reads each constant as the decoder `dec`, Model/SmallProj.lean). -/
  | smallProj {env env' : VEnv} {rec : List RBlock} {r : RBlock} {j : Nat} {c : SCtor} {nm : Nat → Name} :
    Admits base env rec → r ∈ rec → j < r.nuser → r.b.smallCtor? j = some c →
    (∀ i < c.fields.length, IsLitNameG (nm i) = false) → (∀ i < c.fields.length, nm i ∉ r.restoredNames) →
    r.addPiProj nm j c env = some env' → Admits base env' rec
  /-- Structure eta through a small member's hidden projections, on a structure-like member (`nonRec`, no
  index: the kernel's `is_structure_like`), once the projections and their iota rules are in the environment. -/
  | smallEta {env : VEnv} {rec : List RBlock} {r : RBlock} {j : Nat} {c : SCtor} {nm : Nat → Name} :
    Admits base env rec → r ∈ rec → j < r.nuser → r.b.smallCtor? j = some c → r.b.nonRec = true →
    (r.b.types[j]!).indices = [] → (∀ i < c.fields.length, nm i ∉ r.restoredNames) →
    (∀ i < c.fields.length, env.constants (nm i) = some ⟨r.b.uvars, r.restoreP (r.b.projTyPM nm j c i)⟩) →
    (∀ i < c.fields.length, env.defeqs (r.piIota nm c i)) →
    Admits base (env.addDefEq (r.b.etaRulePM nm j c)) rec
  /-- Core's `Nonempty` as a record, so that a later block can nest through it as the kernel allows. `base` holds the block as its declaration would add it (`Core.NonemptyIn`), and no earlier record
  declares a type named `Nonempty`. The environment is unchanged. -/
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
  /-- The kernel's literal expansion (inductive.h 92-95, type_checker.cpp 417-418, 1102-1112): once `strC s` types
  and equals the literal's template, the literal constant equals `strC s`. -/
  | litEq {env : VEnv} {rec : List RBlock} {s : String} : Admits base env rec →
    env.constants (litName s) = some ⟨0, strTy⟩ → env.IsDefEq 0 [] (strC s) (templ s) strTy →
    Admits base (env.addDefEq (litRule s)) rec
  /-- The same expansion at a literal whose template's proofs are the slot constants. -/
  | litEqQ {env : VEnv} {rec : List RBlock} {s : String} : Admits base env rec →
    env.constants (litNameQ s) = some ⟨0, strTy⟩ → env.IsDefEq 0 [] (strCQ s) (templQ s) strTy →
    Admits base (env.addDefEq (litRuleQ s)) rec
  /-- The quotient over the environment's own `Eq`: the kernel's `add_quot` checks the log's `Eq` against the
  expected shape and the four names for freshness (quot.cpp 47-56, `check_eq_type` 19-45), here `QuotReady` and
  `addQuot`. Over `Core.coreEnv` the step never applies, since the base holds the four names. Spec has no axiom
  step, so no environment holds `Quot.sound` over a quotient this step added (the identity model of
  Model/QuotId.lean depends on that). -/
  | quot {env env' : VEnv} {rec : List RBlock} : Admits base env rec → env.QuotReady → env.addQuot = some env' →
    Admits base env' rec

end Soulgem.Spec
