module

public import Reach.LinkTN
public import Soulgem.SpecK.NatOps.Bridge.ILOrd
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! # What the seven well-founded links share -/
namespace Soulgem.SpecK.NatOps.Bridge.WF
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer

theorem eqCore_le {E : List KDecl} {envP env : VEnv} {rec : List RBlock}
    (hA : AdmitsK km Core.coreEnv E envP rec) (hle : envP ≤ env) : Core.coreEnvOf [.eq] ≤ env :=
  (Core.coreEnvOf_le _).trans ((AdmitsK.steps hbase_coreEnv hA).inv.le.trans hle)

def coreMatchesB (kp : Soulgem.Spec.KProfile) (E : List KDecl) (kv : RecView) (env : VEnv) (rec : List RBlock) (base : VEnv) (d : Declaration) :
    Bool :=
  !(declConsts d).isEmpty &&
  (declConsts d).all (fun c => match base.constants c.1 with
    | some ci => ci.uvars == c.2.1.length && decide (trClosed kp linkFuel E kv env rec c.2.1 c.2.2 = some ci.type)
    | none => false) &&
  match d with
  | .inductDecl _ nps [t] u => !u && coreShape.contains (t.name, nps, t.ctors.map (·.name))
  | .axiomDecl v => !v.isUnsafe
  | _ => false

def coreRun (km : Soulgem.SpecK.KMode) (base : VEnv) (zI : NT Unit) :
    LT → List KDecl → List (Option Name × Bool × Bool × Bool)
  | _, [] => []
  | t, k :: ks =>
    let here := if coreLikeB base k.decl then
        let kv := recViewG km (coreAt base) t.s.E t.s.rs
        [((declConsts k.decl).head?.map (·.1), coreLogK t.s.E k,
          coreRecPinB km (trClosed km.prof linkFuel t.s.E kv t.s.env t.s.rs) base k.decl k.recs,
          coreMatchesB km.prof t.s.E kv t.s.env t.s.rs base k.decl)]
      else []
    if !(ks.any fun j => coreLikeB base j.decl) then here else
    match stepBT km base zI t k with
    | some t' => here ++ coreRun km base zI t' ks
    | none => here ++ [(none, false, false, false)]

/-- `coreRun` from the empty log over `Core.coreEnv`, as `linkT` starts. -/
noncomputable def coreRunAt (km : Soulgem.SpecK.KMode) (cs : List Name) (l : List KDecl) :
    List (Option Name × Bool × Bool × Bool) :=
  coreRun km Core.coreEnv (mkZ cs) ⟨⟨[], Core.coreEnv, [], []⟩, Ix.empty⟩ l

end Soulgem.SpecK.NatOps.Bridge.WF
