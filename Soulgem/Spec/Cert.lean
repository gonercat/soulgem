module

public import Soulgem.Spec.WF
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Certificates -/

namespace Soulgem.Spec
open Lean Lean4Lean

variable (kp : KProfile) (tr : Translated) (b : SBlock) (nuser : Nat)

/-- Slot `σ` of `r` whose key at the kernel's arguments `Ks` is auxiliary `g`'s key, up to level equivalence. -/
def CertSlot (F : Fam) (Ks : List VExpr) (r : RBlock) (g σ : Nat) : Prop :=
  σ < r.b.ntypes ∧ KeyRel tr F.lv Ks r g σ

def certKey (rec : List RBlock) (fams : List Fam) (g : Nat) : Option VExpr :=
  fams.findSome? fun F => match F.kernelDs, rec[F.ri]?, F.certSlots.find? (·.1 == g) with
    | some _, some r, some p => (r.slotKey p.2).map (atKey F.lv F.Ds 0)
    | _, _, _ => none

def certTr (rec : List RBlock) (fams : List Fam) : Translated :=
  { tr with aux := tr.aux.mapIdx fun g a => { a with key := (certKey rec fams g).getD a.key } }

def etaParams (x : Name) : VExpr :=
  lamTel b.params (appN (.const x (ownLevels b.uvars)) (vars b.nparams 0 b.nparams))

def certEnv (rec : List RBlock) (fams : List Fam) (envT : VEnv) : Option VEnv := do
  let e ← (auxRecTable b nuser).foldlM (fun e p => do
      let ci ← envT.constants p.1
      let e ← e.addConst p.2 ci
      let lv := ownLevels ci.uvars
      pure (e.addDefEq { uvars := ci.uvars, lhs := .const p.2 lv, rhs := .const p.1 lv,
                         type := ci.type })) envT
  (auxNames tr b nuser).foldlM (fun e x => do
      let ci ← envT.constants x
      pure (e.addDefEq { uvars := b.uvars, lhs := etaParams b x,
                         rhs := (certTr tr rec fams).restore [] b.nparams (etaParams b x),
                         type := ci.type })) e

def CertOK (E : VEnv) (F : Fam) (Ks : List VExpr) (r : RBlock) : Prop :=
  let Ps := r.b.params.map (·.instL F.lv)
  Ks.length = Ps.length ∧
  (∀ K ∈ Ks, mentions (auxNames tr b nuser ++ (auxRecTable b nuser).map (·.1)) K = false) ∧
  (∀ i (h : i < Ks.length) (h' : i < F.Ds.length) (h'' : i < Ps.length),
    E.IsDefEq b.uvars b.params.reverse Ks[i] F.Ds[i] (subst (argSubst (Ks.take i)) Ps[i] 0))

def CertsOK (rec : List RBlock) (fams : List Fam) (envT : VEnv) : Prop :=
  ∀ j (h : j < fams.length) Ks, fams[j].kernelDs = some Ks →
    ∃ E r, certEnv tr b nuser rec fams envT = some E ∧ rec[fams[j].ri]? = some r ∧
      CertOK tr b nuser E fams[j] Ks r ∧ ∀ p ∈ fams[j].certSlots, CertSlot tr fams[j] Ks r p.1 p.2

def certTypings (rec : List RBlock) (fams : List Fam) : List VDefEq :=
  if fams.all (·.kernelDs.isNone) then [] else
  let trC := certTr tr rec fams
  let refl (U : Nat) (x : Name) (τ : VExpr) : VDefEq :=
    { uvars := U, lhs := .const x (ownLevels U), rhs := .const x (ownLevels U), type := τ }
  ((b.types.take nuser).flatMap (·.ctors)).map (fun c =>
      refl b.uvars c.name (trC.restore [] b.nparams c.type)) ++
    (nestedRecs kp trC b nuser).map (fun r => refl (b.recUvars kp) r.name r.type) ++
    (nestedRecs kp trC b nuser).flatMap (·.iota)

def addCertified (rec : List RBlock) (fams : List Fam) (env' : VEnv) : VEnv :=
  (certTypings kp tr b nuser rec fams).foldl VEnv.addDefEq env'

end Soulgem.Spec
