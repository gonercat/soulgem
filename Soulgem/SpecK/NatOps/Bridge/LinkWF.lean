import Soulgem.SpecK.NatOps.Bridge.LinkTN
import Soulgem.SpecK.NatOps.Bridge.ILOrd
/-!
# What the seven well-founded links share

`eqCore_le` gives the WF steps' `hG` (`Core.coreEnvOf [.eq] ≤ env`) from the same admitted log the link reads, so
KNTable's `n3_<op>` for a well-founded operation takes the structural cells' hypotheses (`hA hle hsub hN`) and is
`Op.<op>_step ∘ <op>_core_bridge` (one form).

`coreRunAt` reads the Bool premises of `AdmitsK.core` at each core entry of a closure (`Eq`, `Iff`, `propext`), in
GenItem's order, with the state the bridge's own run (`stepBT`, as `linkT`) reaches before it. `linkT`
decides the premises of the other entries; a core entry passes through `fineB`'s core conjunct instead, so the
`<Op>LinkX` modules decide these at each link: a regeneration whose core entries `AdmitsK` would refuse fails the
build. The `CoreMatches` part is its decidable part, the image of each stated type by `trClosed` at `linkFuel`
(`trF_trK_eq`: any `TrK` image equals `trF`'s).
-/
namespace Soulgem.SpecK.NatOps.Bridge.WF
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer

/-- An admitted log over `Core.coreEnv` holds `[.eq]`'s core environment, and so does every environment above it. -/
theorem eqCore_le {E : List KDecl} {envP env : VEnv} {rec : List RBlock}
    (hA : AdmitsK Core.coreEnv E envP rec) (hle : envP ≤ env) : Core.coreEnvOf [.eq] ≤ env :=
  (Core.coreEnvOf_le _).trans ((AdmitsK.steps hbase_coreEnv hA).inv.le.trans hle)

/-- `CoreMatches`'s decidable part at a core entry: each stated constant is `base`'s, at its universe count and with
its type's image. -/
def coreMatchesB (E : List KDecl) (kv : RecView) (env : VEnv) (rec : List RBlock) (base : VEnv) (d : Declaration) :
    Bool :=
  !(declConsts d).isEmpty &&
  (declConsts d).all (fun c => match base.constants c.1 with
    | some ci => ci.uvars == c.2.1.length && decide (trClosed linkFuel E kv env rec c.2.1 c.2.2 = some ci.type)
    | none => false) &&
  match d with
  | .inductDecl _ nps [t] u => !u && coreShape.contains (t.name, nps, t.ctors.map (·.name))
  | .axiomDecl v => !v.isUnsafe
  | _ => false

/-- At each core entry of the log, its first constant's name, `coreLogK`, `coreRecPinB` and `coreMatchesB`, with the
state `stepBT` reaches before it; the run stops after the last core entry (`none` if `stepBT` fails before it). -/
def coreRun (base : VEnv) (zI : NT Unit) :
    LT → List KDecl → List (Option Name × Bool × Bool × Bool)
  | _, [] => []
  | t, k :: ks =>
    let here := if coreLikeB base k.decl then
        let kv := recViewG (coreAt base) t.s.E t.s.rs
        [((declConsts k.decl).head?.map (·.1), coreLogK t.s.E k,
          coreRecPinB (trClosed linkFuel t.s.E kv t.s.env t.s.rs) base k.decl k.recs,
          coreMatchesB t.s.E kv t.s.env t.s.rs base k.decl)]
      else []
    if !(ks.any fun j => coreLikeB base j.decl) then here else
    match stepBT base zI t k with
    | some t' => here ++ coreRun base zI t' ks
    | none => here ++ [(none, false, false, false)]

/-- `coreRun` from the empty log over `Core.coreEnv`, as `linkT` starts. -/
noncomputable def coreRunAt (cs : List Name) (l : List KDecl) :
    List (Option Name × Bool × Bool × Bool) :=
  coreRun Core.coreEnv (mkZ cs) ⟨⟨[], Core.coreEnv, [], []⟩, Ix.empty⟩ l

end Soulgem.SpecK.NatOps.Bridge.WF
