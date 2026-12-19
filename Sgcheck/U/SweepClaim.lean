module

public import Sgcheck.U.SweepInit
public import Sgcheck.U.WalkOwed
import all Init.Control.State
import all Init.Data.Array.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Format.Basic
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
import all Init.Data.String.Iterate
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Basic
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.Json.Basic
import all Lean.Data.Json.FromToJson.Basic
import all Lean.Data.Json.Parser
import all Lean.Data.Json.Printer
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
import all Std.Internal.Parsec.Basic
import all Std.Internal.Parsec.String

@[expose] public section

/-! # The claim with no hypothesis -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker

theorem usweep_sound_final {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hacc : (foldRows cfg (claimLog d) st0).1 = true) :
    ∃ env rec, AdmitsK cfg.base ((claimLog d).map Prod.fst) env rec :=
  let ⟨env, rec, h⟩ := usweep_sound_lines hd (Walk.piInjK_of_walk Walk.owed) hinit hacc
  ⟨env, rec, (initSt_axs hinit ▸ h).toAdmitsK⟩

#print axioms usweep_sound_final

end Sgcheck.U.Sweep
