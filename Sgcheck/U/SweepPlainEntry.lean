module

public import Sgcheck.U.SweepUsweep
public import Sgcheck.U.SweepPlainRow
public import Sgcheck.U.SweepFreeze
import all Init.Control.State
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

/-! # The plain-block entry -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

theorem runTM_freeze (ts : TSt) : runTM ts (TM.u M.freeze) = (.ok (), { ts with u := freezeSt ts.u }) := rfl

theorem IxInvR.addR {base : VEnv} {ix : Ix} {E : List KDecl} {rec : List RBlock} (h : IxInvR km base ix E rec) (r : RBlock) :
    IxInvR km base (ix.addR r) E (rec ++ [r]) := IxInv.addR h r

theorem IxInvR.addQ {base : VEnv} {ix : Ix} {E : List KDecl} {rec : List RBlock} (h : IxInvR km base ix E rec)
    (qs : List VDefEq) : IxInvR km base (ix.addQ qs) E rec := h

theorem projPhase_projs_get {cfg : Cfg} {st : SwSt} {ts : TSt} {b : SBlock} {env₁ : VEnv} {r : Name}
    {v : Nat × Array (Option Nat)} (h : (projPhase cfg st ts b env₁).2.1[r]? = some v) :
    st.projs[r]? = some v ∨ (r = b.recName 0 ∧ (b.types[0]!).name ≠ `Nonempty) := by
  unfold projPhase at h
  split at h
  · split at h
    · rename_i hnn
      split at h
      · dsimp only at h
        split at h
        · rw [Std.HashMap.getElem?_insert] at h
          by_cases hr : (b.recName 0 == r) = true
          · right; exact ⟨(beq_iff_eq.1 hr).symm, bne_iff_ne.1 hnn⟩
          · left; rw [ite_eq_right hr] at h; exact h
        · exact Or.inl h
      · exact Or.inl h
    · exact Or.inl h
  · exact Or.inl h

theorem NatRec.snoc {rec : List RBlock} (h : NatRec rec) (r : RBlock) : NatRec (rec ++ [r]) :=
  List.mem_append_left _ h


theorem freezeTs_ix (st : SwSt) : (freezeTs st).ix = st.ix := rfl

theorem freezeTs_ts (st : SwSt) : (freezeTs st).ts = { st.ts with u := freezeSt st.ts.u } := rfl

theorem entryRow_plain (cfg : Cfg) (st0 : SwSt) (e : KDecl) (eid : Array Nat) {lps : List Name} {nps : Nat}
    {tys : List InductiveType} (hcore : coreLikeB cfg.base e.decl = false) (hvp : valParts e eid = none)
    (hd : e.decl = .inductDecl lps nps tys false) (hnn : notNestedP st0.ix.np nps tys = true)
    (hix3 : (pre3 st0 e eid).ix = st0.ix) :
    (entryRow cfg st0 e eid).1 = ((templRow (preRow st0 e) e eid).1 && ((litRow cfg (pre3 st0 e eid) e eid).1 &&
      (plainRow cfg (freezeTs (litRow cfg (pre3 st0 e eid) e eid).2.1) e st0.sp lps nps tys).1)) ∧
    (entryRow cfg st0 e eid).2.1 = (plainRow cfg (freezeTs (litRow cfg (pre3 st0 e eid) e eid).2.1) e st0.sp lps nps tys).2.1 := by
  obtain ⟨⟨con4, hix4⟩, -⟩ := litRow_same cfg (pre3 st0 e eid) e eid
  have hnp : ((litRow cfg (pre3 st0 e eid) e eid).2.1).ix.np = st0.ix.np := by
    rw [hix4, hix3]; rfl
  obtain ⟨dl, recs⟩ := e
  dsimp only at hd
  subst hd
  have hnp' : (freezeTs (litRow cfg (natRow (templRow (preRow st0 ⟨.inductDecl lps nps tys false, recs⟩) ⟨.inductDecl lps nps tys false, recs⟩ eid).2.1).1
      ⟨.inductDecl lps nps tys false, recs⟩ eid).2.1).ix.np = st0.ix.np := by rw [freezeTs_ix]; exact hnp
  unfold entryRow
  simp only [hcore, hvp, Bool.false_eq_true, ite_false, hnp', hnn, Bool.not_true]
  exact ⟨rfl, rfl⟩


theorem plainBlock_fields {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {b : SBlock}
    (hrow : (plainBlock cfg st e spP lps nps tys b).1 = true) :
    (plainBlock cfg st e spP lps nps tys b).2.1.litIn = st.litIn ∧ (plainBlock cfg st e spP lps nps tys b).2.1.litPend = st.litPend ∧
    (plainBlock cfg st e spP lps nps tys b).2.1.lz = st.lz ∧ (plainBlock cfg st e spP lps nps tys b).2.1.dfsV = st.dfsV ∧
    (plainBlock cfg st e spP lps nps tys b).2.1.natIn = st.natIn ∧ (plainBlock cfg st e spP lps nps tys b).2.1.sp = st.sp ∧
    (plainBlock cfg st e spP lps nps tys b).2.1.litOn = st.litOn ∧
    (plainBlock cfg st e spP lps nps tys b).2.1.chr = st.chr ∧
    (plainBlock cfg st e spP lps nps tys b).2.1.rs = st.rs ++ [RBlock.plain b] ∧
    (plainBlock cfg st e spP lps nps tys b).2.1.Erev = e :: st.Erev ∧
    (∀ r v, (plainBlock cfg st e spP lps nps tys b).2.1.projs[r]? = some v → st.projs[r]? = some v ∨
      (r = b.recName 0 ∧ (b.types[0]!).name ≠ `Nonempty)) ∧
    ∃ c, (plainBlock cfg st e spP lps nps tys b).2.1.ix = { ((st.ix.addE e).addR (RBlock.plain b)) with con := c } := by
  unfold plainBlock at hrow ⊢
  rcases hadd : b.add cfg.km.prof { st with ts := (letPhase cfg st lps tys b).2.1 }.env with _ | senv₁
  · simp only [hadd] at hrow; exact absurd hrow (by simp)
  simp only [hadd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact List.reverse_cons
  · rfl
  · exact fun r v h => projPhase_projs_get (cfg := cfg) (st := plainSt2 cfg { st with ts := (letPhase cfg st lps tys b).2.1 } e senv₁ tys b)
      (ts := (plainSt2 cfg { st with ts := (letPhase cfg st lps tys b).2.1 } e senv₁ tys b).ts) (b := b) (env₁ := senv₁) h
  · exact ⟨conAdd ((st.ix.addE e).addR (RBlock.plain b)).con (plainEnvK cfg.km.prof tys b senv₁) (plainNames b), rfl⟩


theorem SwLit.freeze {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwLit cfg st env) : SwLit cfg (freezeTs st) env :=
  { h with
    chr := fun n i hi => ⟨by
      show i < (st.ts.u.s.freeze).size
      rw [Store.freeze_size]; exact (h.chr n i hi).1, by
      show (st.ts.u.s.freeze).tm i = _
      rw [Store.freeze_tm]; exact (h.chr n i hi).2⟩
    strTP := ⟨by
      show cfg.strTP < (st.ts.u.s.freeze).size
      rw [Store.freeze_size]; exact h.strTP.1, by
      show (st.ts.u.s.freeze).tm cfg.strTP = _
      rw [Store.freeze_tm]; exact h.strTP.2⟩ }

theorem SwInv.freeze {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) : SwInv cfg (freezeTs st) env :=
  h.of_ts (ts' := (freezeTs st).ts) (freezeSt_sok h.su) h.src (freezeSt_pre _)


theorem FormerOf.snoc {rec : List RBlock} {S : Name} (h : FormerOf rec S) (r : RBlock) : FormerOf (rec ++ [r]) S := by
  obtain ⟨b, hm, ht, hne⟩ := h
  exact ⟨b, List.mem_append_left _ hm, ht, hne⟩

theorem plain_entry {cfg : Cfg} {d : Dec} {kL : Nat} (hP : PiInjK cfg.km) (hbase : cfg.base = Core.coreEnvK cfg.km.prof) :
    EntryLemmaP cfg d kL (PlainP cfg) := by
  intro E rec st env e eid hpk hrecs hR hA hF hon hk0 hk1 hEid hrow
  obtain ⟨hcore, hvp, lps, nps, tys, hd, hnn⟩ := hpk
  obtain ⟨dl, recs⟩ := e
  dsimp only at hd
  subst hd
  have hBU : (baseU cfg.km.prof) = cfg.base := by rw [hbase]; exact Core.coreEnvOfK_all _
  have hc : coreAt cfg.base = fun _ => true := by rw [hbase]; exact coreAt_coreEnvK _
  have hbe : cfg.base ≤ env := by
    have hs := AdmitsKT.steps (hbase ▸ hbase_coreEnvK _) hA
    exact hs.inv.le
  obtain ⟨i3, l3, x_ix, x_ts, x_rs, x_pr, x_er, x_sp, x_li, x_on, x_nat⟩ :=
    pre3_facts hR.inv hR.lit (fun h => natLitFacts (AdmitsKT.natIn hA (hR.rs ▸ h))) ⟨.inductDecl lps nps tys false, recs⟩ eid
  have hsrc3 : (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid).ts.src = st.ts.src := by rw [x_ts]
  have hmem : ∀ y, y ∈ declLitsS st.ts.src (.inductDecl lps nps tys false) eid ↔ y ∈ declLits (.inductDecl lps nps tys false) :=
    declLitsS_mem hR.inv.src (fun a b ty' val' h0 h1 hv' => hEid a b ty' val' h0 h1 hv')
  have hc' : E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨ kL ≤ E.length := by
    by_cases hl : E.length < kL
    · exact Or.inl ⟨hl, hk0 hl⟩
    · exact Or.inr (Nat.le_of_not_lt hl)
  obtain ⟨envL, hL⟩ := litPhase_exists (.inductDecl lps nps tys false) hF hc'
  have hn : NewLits (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid) env envL
      ((declLitsS (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid).ts.src (.inductDecl lps nps tys false) eid).filter
        (!(pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid).litIn.contains ·)) := by
    have h := newLits_of (st := pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid) l3 hL (fun y => by rw [hsrc3]; exact hmem y)
    rw [hsrc3, x_li] at h ⊢
    exact h
  obtain ⟨i4, l4⟩ := litRow_sound (cfg := cfg) (st := pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid)
    (e := ⟨.inductDecl lps nps tys false, recs⟩) (eid := eid) i3 l3 hL.2.1 hn
  obtain ⟨⟨con4, hix4⟩, hrs4, hnat4, hsp4, hproj4, hEr4, hon4, hsrc4⟩ :=
    litRow_same cfg (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid) ⟨.inductDecl lps nps tys false, recs⟩ eid
  obtain ⟨hv1, hv2⟩ := entryRow_plain cfg st ⟨.inductDecl lps nps tys false, recs⟩ eid hcore hvp rfl hnn x_ix
  generalize st4eq : (litRow cfg (pre3 st ⟨.inductDecl lps nps tys false, recs⟩ eid) ⟨.inductDecl lps nps tys false, recs⟩ eid).2.1 = st4 at *
  have hCE : CheckEnvKR cfg.km envL rec := Or.inl ⟨_, E, env, .inductDecl lps nps tys false, by rw [hBU]; exact hA, hL.1⟩
  have hsrc4' : st4.ts.src =
      st.ts.src := by rw [hsrc4, hsrc3]
  have hpc : ∀ r, ((freezeTs st4).cx cfg).projs r =
      (st.cx cfg).projs r := fun r => by
    show st4.projs[r]? = st.projs[r]?
    rw [hproj4, x_pr]
  have hix' : (freezeTs st4).ix =
      { st.ix with con := con4 } := by rw [freezeTs_ix, hix4, x_ix]
  have RE : RowEnv cfg (freezeTs st4)
      env envL E rec [] (.inductDecl lps nps tys false) :=
    { inv := i4.freeze
      P := hP
      PI := fun envX hX {r u fns} h => hP.2 envX rec hX r.getPrefix (hR.projF r u fns (by rw [← hpc r]; exact h))
      A := ⟨⟨_, by rw [hBU]; exact hA⟩, hL.1⟩
      bU := hBU.symm
      Ix := by
        have : IxInvR cfg.km cfg.base { st.ix with con := con4 } E rec := hR.ix.setCon con4
        show IxInvR cfg.km cfg.base (freezeTs _).ix E rec
        rw [hix']; exact this
      c := hc
      rs := by
        show st4.rs = rec
        rw [hrs4, x_rs]; exact hR.rs
      N := by
        show st4.natIn = true → NatRec rec
        rw [hnat4]; intro h; rcases x_nat h with h | h
        · exact hR.nat h
        · rw [hR.rs] at h; exact h
      sb := by
        show cfg.srcBase ≤ st4.ts.src.size
        rw [hsrc4']; exact Nat.le_of_eq hR.src.2.1.symm
      base := hbe.trans hL.2.1 }
  have hrow2 := hrow
  rw [hv1] at hrow2
  simp only [Bool.and_eq_true] at hrow2
  obtain ⟨hT, -, hrowP⟩ := hrow2
  unfold plainRow at hrowP
  rcases hbk : buildK cfg.km.prof linkFuel (freezeTs st4).ix.look ((freezeTs st4).ix.kv cfg.km) (typeOfEnvV ((freezeTs st4).ix.kv cfg.km).small (freezeTs st4).env)
      (freezeTs st4).rs lps nps tys with _ | b
  · simp only [hbk] at hrowP; exact absurd hrowP (by simp)
  simp only [hbk] at hrowP
  have hS : (entryRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ eid).2.1 =
      (plainBlock cfg (freezeTs st4) ⟨.inductDecl lps nps tys false, recs⟩ st.sp lps nps tys b).2.1 := by
    rw [hv2]; unfold plainRow; simp only [hbk]
  obtain ⟨env', envπ, env₁, env₂, -, hPrem, hRef, hw1, hw2, hTy, hinvπ, hV, hFl, hleπ, hfrN, hlitN, hpreS, hsrcx⟩ :=
    plainBlock_pass RE hR.sp hbk hrowP
  obtain ⟨fl_litIn, fl_pend, fl_lz, fl_dfs, fl_nat, fl_sp, fl_on, fl_chr, fl_rs, fl_er, fl_pj, c, fl_ix⟩ := plainBlock_fields hrowP
  have hl4 : SwLit cfg (freezeTs st4) envL := l4.freeze
  have hon' : (freezeTs st4).litOn = true ↔ kL < E.length + 1 := by
    show st4.litOn = true ↔ _
    rw [hon4, x_on]; exact lit_on_iff hon hk0 hk1 hmem
  rw [hS]
  generalize (plainBlock cfg (freezeTs st4) ⟨.inductDecl lps nps tys false, recs⟩ st.sp lps nps tys b).2.1 = S at *
  have hnb : b.types ≠ [] := by
    obtain ⟨-, -, hwf, -⟩ := hPrem
    exact hwf.syn.nonempty
  have hlit : E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨
      kL ≤ E.length ∧ (blockCs cfg.km.prof b).all (fun x => templFreeB x.1) = true := by
    by_cases hl : E.length < kL
    · exact Or.inl ⟨hl, hk0 hl⟩
    · exact Or.inr ⟨by omega, hFl (hon'.2 (by omega))⟩
  have hspS : S.sp = st.sp.add ⟨.inductDecl lps nps tys false, recs⟩ := by
    rw [fl_sp]; show st4.sp = _; rw [hsp4, x_sp]
  refine ⟨envπ, rec ++ [RBlock.plain b], ⟨hinvπ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun hTk => ?_⟩
  ·
    refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_, fun s => ?_, fun s => ?_, ?_⟩
    · rw [fl_litIn, hfrN _ (hlitN s).1, ← hl4.mirror s]
    · rw [fl_litIn] at hs; rw [hfrN _ (hlitN s).1]; exact hl4.ty s hs
    · rw [fl_litIn] at hs; exact hleπ.2 (hl4.eq s hs)
    · rw [fl_pend] at hs; rw [fl_litIn]; exact hl4.pend s hs
    · exact ⟨Nat.lt_of_lt_of_le hl4.strTP.1 hpreS.size, by rw [hpreS.tm _ hl4.strTP.1]; exact hl4.strTP.2⟩
    · rw [fl_lz]; exact hl4.lzNone s
    · rw [fl_dfs]; exact hl4.dfsLit s
    · rw [fl_chr]; exact hl4.chr.pre hpreS
  ·
    have h0 : IxInvR cfg.km cfg.base { st.ix with con := con4 } E rec := hR.ix.setCon con4
    rw [fl_ix, hix']
    exact ((h0.addE _).addR _).setCon c
  · rw [hspS]; exact hR.sp.add _
  · rw [fl_rs]; show st4.rs ++ _ = _; rw [hrs4, x_rs, hR.rs]
  · rw [fl_nat]; show st4.natIn = true → _
    rw [hnat4]; intro h; rcases x_nat h with h | h
    · exact NatRec.snoc (hR.nat h) _
    · rw [hR.rs] at h; exact NatRec.snoc h _
  · rw [fl_er]; show (_ :: st4.Erev).reverse = _; rw [hEr4, x_er, List.reverse_cons, hR.erev, List.filter_append]; rfl
  · have hsz : (freezeTs st4).ts.src.size = cfg.srcBase := by
      show st4.ts.src.size = _; rw [hsrc4']; exact hR.src.2.1
    obtain ⟨e1, e2⟩ := hsrcx hsz
    refine ⟨hR.src.1.trans (by rw [← hsrc4']; exact e1), e2, hR.src.2.2⟩
  · intro r u fns h
    have h' : S.projs[r]? = some (u, fns) := h
    rcases fl_pj r _ h' with h1 | ⟨hr, hne⟩
    · exact FormerOf.snoc (hR.projF r u fns (by rw [← hpc r]; exact h1)) _
    · subst hr
      refine ⟨b, List.mem_append_right _ (List.mem_singleton_self _), ⟨b.types[0]!, ?_, rfl⟩, hne⟩
      cases hbt : b.types with
      | nil => exact absurd hbt hnb
      | cons t ts => simp
  · exact hbe.trans (hL.2.1.trans hleπ)
  · rw [fl_on, List.length_append]; simpa using hon'
  · have hAU : AdmitsKT cfg.km cfg.axs (baseU cfg.km.prof) E env rec := by rw [hBU]; exact hA
    obtain ⟨hAd, hFr⟩ := plain_step (base := (baseU cfg.km.prof)) (kL := kL) hAU hF hL hPrem hRef ⟨env₁, env₂, hw1, hw2, hTy⟩ hV hlit hTk
    rw [hBU] at hAd
    exact ⟨hAd, hFr⟩

end Sgcheck.U.Sweep
