module

public import Sgcheck.U.SweepRows
public import Sgcheck.U.Outcome
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.FindPos
import all Init.Data.String.Iterate
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.System.IO
import all Init.System.ST
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # `sgcheck usweep`: the untyped checker over a whole export, returning a typed `Outcome` -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

namespace Sgcheck.U.Sweep

def droppedAt (d : Dec) : Array (Nat × KDecl × Array Nat) := Id.run do
  let mut acc := #[]
  let mut c := 0
  for (e, eid) in d.out.toList.zip d.eids.toList do
    if keptEntry e then c := c + 1 else acc := acc.push (c, e, eid)
  return acc

/-- A dropped axiom's type is a type in the kept prefix before it (`tyRun`); `none` when it is. -/
def droppedAxiomFault (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Option DeclineReason :=
  match e.decl, eid[0]? with
  | .axiomDecl v, some tyS =>
    match (tyRun cfg.km.prof (st.tcxV cfg v.levelParams) tyS st.ts).1 with
    | .ok _ => none
    | .error m => some (.kernelClause s!"axiom {v.name}: type not shown a type ({m})")
  | _, _ => some (.kernelClause s!"dropped entry {declNamesK e} is not an axiom with a type id")

end Sgcheck.U.Sweep
