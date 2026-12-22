module

public import Sgcheck.U.SweepPlainEntry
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
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Extra
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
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

/-! # The core entry -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

theorem entryRow_core (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) (hcore : coreLikeB cfg.base e.decl = true) :
    (entryRow cfg st e eid).1 = ((templRow (preRow st e) e eid).1 && (coreRow cfg (templRow (preRow st e) e eid).2.1 e st.sp).1) ∧
    (entryRow cfg st e eid).2.1 = (coreRow cfg (templRow (preRow st e) e eid).2.1 e st.sp).2.1 := by
  unfold entryRow
  simp only [hcore, ite_true]
  constructor <;> first | trivial | rfl

theorem litsPre_refl (E : List KDecl) (env : VEnv) : LitsPre E .quotDecl env env := by
  refine ⟨env, ?_, ?_⟩
  · have : declLits .quotDecl = [] := by simp [declLits, declTerms]
    rw [this]; exact LitsIntro.nil
  · have : litsNew E .quotDecl env env = [] := by
      unfold litsNew
      simp [List.filter_eq_nil_iff]
    rw [this]; exact LitsEq.nil

theorem IxInvR.addCore {base : VEnv} {ix : Ix} {E : List KDecl} {rec : List RBlock} (h : IxInvR km base ix E rec) (k : KDecl) :
    IxInvR km base (ix.addCore k) (E ++ [k]) (coreRecK k.decl rec) := by
  have h1 := IxInv.addCore h k
  have e : ({ ix.addCore k with dq := .nil } : Ix) = ({ ix with dq := .nil } : Ix).addCore k := by
    unfold Ix.addCore Ix.addE Ix.addEWith Ix.addR; split <;> (try split) <;> rfl
  unfold IxInvR
  rw [e, Ix.addCore_con]
  exact h1

theorem NatRec.core {rec : List RBlock} (h : NatRec rec) (d : Declaration) : NatRec (coreRecK d rec) := by
  rw [coreRecK_split]; exact List.mem_append_left _ h

theorem FormerOf.core {rec : List RBlock} {S : Name} (h : FormerOf rec S) (d : Declaration) : FormerOf (coreRecK d rec) S := by
  obtain ⟨b, hm, ht, hne⟩ := h
  rw [coreRecK_split]; exact ⟨b, List.mem_append_left _ hm, ht, hne⟩

theorem coreRow_fields (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) :
    ∃ tsB, (coreRow cfg st e spP).2.1 = { coreStA cfg st e with ts := tsB } := by
  unfold coreRow
  rcases hf : trFold cfg.km.prof cfg.srcBase "core-typed" "CORETYPED" (coreItems cfg st e) (coreStA cfg st e).ts with ⟨a, b, c⟩
  simp only [hf]
  exact ⟨b, rfl⟩

theorem core_entry {cfg : Cfg} {d : Dec} {kL : Nat} (hP : PiInjK cfg.km) (hbase : cfg.base = Core.coreEnvK cfg.km.prof) :
    EntryLemmaP cfg d kL (CoreP cfg) := by
  intro E rec st env e eid hcore hrecs hR hA hF hon hk0 hk1 hEid hrow
  have hBU : (baseU cfg.km.prof) = cfg.base := by rw [hbase]; exact Core.coreEnvOfK_all _
  have hc : coreAt cfg.base = fun _ => true := by rw [hbase]; exact coreAt_coreEnvK _
  have hbe : cfg.base ≤ env := by
    have hs := AdmitsKT.steps (hbase ▸ hbase_coreEnvK _) hA
    exact hs.inv.le
  obtain ⟨hv1, hv2⟩ := entryRow_core cfg st e eid hcore
  have hmem : ∀ y, y ∈ declLitsS st.ts.src e.decl eid ↔ y ∈ declLits e.decl :=
    declLitsS_mem hR.inv.src (fun a b ty' val' h0 h1 hv' => hEid a b ty' val' h0 h1 hv')
  have hon' : (templRow (preRow st e) e eid).2.1.litOn = true ↔ kL < E.length + 1 := lit_on_iff hon hk0 hk1 hmem
  have hTy : TypingEnvKR cfg.km env rec := ⟨_, E, env, .quotDecl, by rw [hBU]; exact hA, litsPre_refl E env⟩
  have hCE : CheckEnvKR cfg.km env rec := Or.inl hTy
  have hM : MetaK env := hP.1 env ⟨rec, hCE⟩
  generalize st2eq : (templRow (preRow st e) e eid).2.1 = st2 at *
  have hinv2 : SwInv cfg st2 env := by
    rw [← st2eq]
    exact hR.inv.bookkeep (st.kenv.addDecl e) ((Search.recShapes e).foldl (fun m p => m.insert p.1 p.2) st.shapes) (st.sp.add e) (st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty)) st.Erev
  rw [hv2]
  obtain ⟨tsB, hSd⟩ := coreRow_fields cfg st2 e st.sp
  rw [hSd]
  have hlit2 : SwLit cfg st2 env := by
    rw [← st2eq]
    exact hR.lit.bookkeep (st.kenv.addDecl e) ((Search.recShapes e).foldl (fun m p => m.insert p.1 p.2) st.shapes) (st.sp.add e) (st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty)) st.Erev
  have f : st2 = { st with kenv := st.kenv.addDecl e, shapes := (Search.recShapes e).foldl (fun m p => m.insert p.1 p.2) st.shapes, sp := st.sp.add e, litOn := st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty) } := by
    rw [← st2eq]; rfl
  subst f
  have hrowC := hrow
  rw [hv1] at hrowC
  simp only [Bool.and_eq_true] at hrowC
  obtain ⟨hcpT, hcpS, hcpI, hcpP, hcpX⟩ := coreRow_pass (E := E) (rec := rec) (ds := []) (spP := st.sp) (e := e) hinv2 hM
    (fun {r u fns} h => hP.2 env rec hCE r.getPrefix (hR.projF r u fns h)) hR.ix hc hR.rs hR.nat
    (by show cfg.srcBase ≤ st.ts.src.size; rw [hR.src.2.1]; exact Nat.le_refl _) hbe hrowC.2

  rw [hSd] at hcpI hcpP hcpX
  have hNE : Core.NonemptyIn cfg.km.prof cfg.base := by rw [hbase]; exact Core.nonemptyIn_coreEnvK _
  obtain ⟨h1, h2, h3, h4⟩ := coreSpecB_sound_env (s := ⟨E, reix cfg.base st.ix.con cfg.base, rec, []⟩) hR.ix env hR.sp hc hNE hcpT hcpS
  refine ⟨env, coreRecK e.decl rec, ⟨hcpI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun hTk => ?_⟩
  · exact ⟨hlit2.mirror, hlit2.ty, hlit2.eq, hlit2.pend, ⟨Nat.lt_of_lt_of_le hlit2.strTP.1 hcpP.size, by rw [hcpP.tm _ hlit2.strTP.1]; exact hlit2.strTP.2⟩, hlit2.lzNone, hlit2.dfsLit, hlit2.chr.pre hcpP⟩
  · exact IxInvR.addCore hR.ix e
  · exact hR.sp.add e
  · show ((coreRecK e.decl []).reverse ++ st.rsRev).reverse = _
    rw [List.reverse_append, List.reverse_reverse]
    show st.rs ++ coreRecK e.decl [] = _; rw [← coreRecK_eq, hR.rs]
  · exact fun h => NatRec.core (hR.nat h) _
  · show (if isInductK e then e :: st.Erev else st.Erev).reverse = (E ++ [e]).filter isInductK
    rw [List.filter_append]
    cases hi : isInductK e <;> simp [hi, List.reverse_cons, hR.erev]
  · obtain ⟨e1, e2⟩ := hcpX hR.src.2.1
    exact ⟨hR.src.1.trans e1, e2, hR.src.2.2⟩
  · exact fun r u fns h => FormerOf.core (hR.projF r u fns h) _
  · exact hbe
  · rw [List.length_append]; exact hon'
  · exact core_step hA hF h1 h2 h3 h4 hk0 hTk

end Sgcheck.U.Sweep
