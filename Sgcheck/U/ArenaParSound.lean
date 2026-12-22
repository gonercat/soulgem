module

public import Sgcheck.U.ArenaParSpec
public import Sgcheck.U.SweepClaim
public import Sgcheck.U.ArenaAxSound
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

/-! # `entryRowV`'s fold is sound -/

open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps Soulgem.BlockSem ConLeche Sgcheck

namespace Sgcheck.U.Sweep

universe u

/-! ## Rows -/


theorem entryRowWith_templ {vr : ValueRowFn} {cfg : Cfg} {st : SwSt} {e : KDecl} {eid : Array Nat}
    (h : (entryRowWith vr cfg st e eid).1 = true) : (templRow (preRow st e) e eid).1 = true := by
  revert h
  unfold entryRowWith
  intro h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-! ## The value run's cap -/

theorem _root_.Sgcheck.U.TCh.withCap {kp : Soulgem.Spec.KProfile} {tcx tcx' : TCx} (hcx : TrKt kp tcx' = TrKt kp tcx) {tc : Array (Nat × Nat × Nat)} {src : SStore}
    {t c : Nat} {Γk : List Expr} {Γ : List VExpr} (h : TCh kp tcx tc src t c Γk Γ) : TCh kp tcx' tc src t c Γk Γ := by
  induction h with
  | zero => exact .zero
  | succ h1 h2 h3 h4 _ hTr ih => exact .succ h1 h2 h3 h4 ih (hcx ▸ hTr)

theorem _root_.Sgcheck.U.TrP.withCap {kp : Soulgem.Spec.KProfile} {tcx : TCx} {c : Nat} {e : Expr} {img : VExpr} (h : TrP kp tcx e img) : TrP kp (tcx.withCap c) e img := by
  induction h with
  | bvar => exact .bvar
  | leaf h => exact .leaf h
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2

theorem _root_.Sgcheck.U.TOK.withCap {kp : Soulgem.Spec.KProfile} {env : VEnv} {tcx : TCx} {ts : TSt} (c : Nat) (h : TOK kp env tcx ts) : TOK kp env (tcx.withCap c) ts where
  hu := h.hu
  hx := { cty := h.hx.cty, ds := h.hx.ds, iota := h.hx.iota, projs := h.hx.projs, fams := h.hx.fams,
          zero := h.hx.zero, succ := h.hx.succ, btrue := h.hx.btrue, dbl := h.hx.dbl }
  hs := h.hs
  hlen := h.hlen
  t0 := h.t0
  ids := h.ids
  tcSid := h.tcSid
  tcAll t ht := let ⟨c', Γk, Γ, hc⟩ := h.tcAll t ht; ⟨c', Γk, Γ, TCh.withCap (tcx := tcx) (tcx' := tcx.withCap c) rfl hc⟩
  tcG hc := h.tcG (TCh.withCap (tcx := tcx.withCap c) (tcx' := tcx) rfl hc)
  ctx hc := h.ctx (TCh.withCap (tcx := tcx.withCap c) (tcx' := tcx) rfl hc)
  memoT := h.memoT
  memo hm := fun hc => h.memo hm (TCh.withCap (tcx := tcx.withCap c) (tcx' := tcx) rfl hc)
  fns hk := h.fns hk
  pm hp := let ⟨a, b, l, img, hP, hT, hW⟩ := h.pm hp; ⟨a, b, l, img, TrP.withCap hP, hT, hW⟩
  hle := h.hle
  low := h.low
  cl := h.cl

theorem valueRowOkV_pass_cases {cfg : Cfg} {capV : Nat} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name}
    {lps : List Name} {tyS valS : Nat} (h : (valueRowOkV cfg capV st e spP nm lps tyS valS).1 = true) :
    ∃ tyI vi ts1 ts2, valSpecS st.ts.src spP e.decl nm tyS valS = true ∧ namesAbsentB st.ix cfg.base [nm] = true ∧
      tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS st.ts = (.ok tyI, ts1) ∧
      valRun cfg.km.prof ((st.tcxV cfg lps).withCap capV) valS tyI ts1 = (.ok vi, ts2) := by
  revert h
  unfold valueRowOkV
  simp only []
  rcases htyK : tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS st.ts with ⟨tyR, ts1⟩
  cases tyR with
  | error m => simp
  | ok tyI =>
    simp only []
    rcases hv : valRun cfg.km.prof ((st.tcxV cfg lps).withCap capV) valS tyI ts1 with ⟨valR, ts2⟩
    cases valR with
    | error m => simp only []; split <;> simp
    | ok vi =>
      simp only []
      split
      · simp
      · intro h
        simp only [Bool.and_eq_true] at h
        exact ⟨tyI, vi, ts1, ts2, h.1.1, h.1.2, rfl, hv⟩

/-! ## A passing theorem row -/

theorem thmRowS_pass_cases {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (h : (thmRowS cfg st e spP nm lps tyS valS).1 = true) :
    ∃ tyI ts1 rs' ts3,
      tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS st.ts = (.ok tyI, ts1) ∧
      dropScratch cfg ts1 st.ts.u.s.size #[tyI] = some (rs', ts3) ∧
      (thmRowS cfg st e spP nm lps tyS valS).2.1 = valueCommitT cfg st e nm lps ts3 rs'[0]! (thmThunk st.ts.src.nodes valS) := by
  revert h
  unfold thmRowS tyRunWithMark
  simp only []
  rcases tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS st.ts with ⟨tyR, ts1⟩
  cases tyR with
  | error m => simp only []; split <;> simp
  | ok tyI =>
    simp only []
    split
    · simp
    · rename_i rs' ts3 hdr
      intro _
      exact ⟨tyI, ts1, rs', ts3, rfl, hdr, by simp [valueCommitT_ts]⟩

theorem thmRow_pass {cfg : Cfg} {capV : Nat} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {nm : Name} {lps : List Name} {tyS valS : Nat} {ty val : Expr} {tv : TheoremVal} (hthm : e.decl = .thmDecl tv)
    (h : RowHyp cfg st env E rec e spP tyS valS ty val)
    (hrow : (valueRowOkV cfg capV st e spP nm lps tyS valS).1 = true)
    (hrowS : (thmRowS cfg st e spP nm lps tyS valS).1 = true) :
    valSpecS st.ts.src spP e.decl nm tyS valS = true ∧
      RowImg cfg st env E rec e nm lps ty val (thmRowS cfg st e spP nm lps tyS valS).2.1 := by
  obtain ⟨hinv, hM, hI, hlook, hkv, hrs, hN, hsp, hv, hsrc, hts, hvs, hbs, hLk⟩ := h
  have hsb := Nat.le_of_eq hbs.symm
  obtain ⟨tyI, vi, ts1, ts2, hS, hA, htyV, hval⟩ := valueRowOkV_pass_cases hrow
  obtain ⟨tyI', ts1', rs', ts3, htyK, hdr, hcm⟩ := thmRowS_pass_cases hrowS
  have hget : (thmThunk st.ts.src.nodes valS).get = kValE e := by
    obtain ⟨e', he', hv'⟩ := NTab.exprOf_spec hinv.src.tabOK hvs
    show ((if st.ts.src.nodes.top.size = 0 then (⟨st.ts.src.nodes.base, #[]⟩ : NTab) else st.ts.src.nodes).exprOf
      valS).getD default = kValE e
    rw [thmThunk_tab, he', Option.getD_some, ← SStore.tm_of_v hv', hsrc.2]
    rw [hthm] at hv; simp only [kValE, hthm]; simp [valTV] at hv; exact hv.2.symm
  rw [valueCommitT_eq hget] at hcm
  rw [htyV] at htyK
  obtain ⟨rfl, rfl⟩ : tyI = tyI' ∧ ts1 = ts1' := by cases htyK; exact ⟨rfl, rfl⟩
  have hty := tyRunK_ok htyV
  have hd := valTerms_of_valTV hv
  have hT : TOK cfg.km.prof env { st.tcxV cfg lps with genv := env } (fresh st.ts) :=
    tok_fresh hinv.cx hinv.su hinv.src hinv.le fun hcl => by
      simp only [SwSt.tcxV, Bool.and_eq_true, decide_eq_true_eq] at hcl
      obtain ⟨h, hP⟩ := hcl
      exact ⟨by show LookClosed st.ix.look; rw [hlook]; exact hLk,
        by show IotaClosed (st.ix.kv cfg.km); rw [hkv]; exact iotaClosed_of_recs fun r hr => hP ▸ st.rclOK_rs h r (hrs ▸ hr),
        siteClosed_of_recs (hP ▸ st.rclOK_rs h)⟩
  have hN' : ({ st.tcxV cfg lps with genv := env } : TCx).natRec = true → NatRec ({ st.tcxV cfg lps with genv := env } : TCx).recs := by
    intro h; show NatRec st.rs; rw [hrs]; exact hN h
  have hty' : tyRun cfg.km.prof { st.tcxV cfg lps with genv := env } tyS st.ts = (.ok tyI, ts1) := by rw [tyRun_genv]; exact hty
  have hval' : valRun cfg.km.prof (TCx.withCap { st.tcxV cfg lps with genv := env } capV) valS tyI ts1 = (.ok vi, ts2) :=
    (valRun_genv cfg.km.prof ((st.tcxV cfg lps).withCap capV) env valS tyI ts1).trans hval
  obtain ⟨hT1, hE, imgT, hTrT, hjT, hwT, huT⟩ := tyRun_sound hM hI rfl hN' hT hts hty'
  have hvs1 : valS < ts1.src.size := Nat.lt_of_lt_of_le hvs hE.src.size
  obtain ⟨-, -, imgV, hTrV0, -, hwV, hHT⟩ :=
    valRun_sound (tcx := TCx.withCap { st.tcxV cfg lps with genv := env } capV) hM (fun h => hI h) rfl hN' (hT1.withCap capV) hvs1 hjT hwT huT hval'
  have hTrV : TrKt cfg.km.prof { st.tcxV cfg lps with genv := env } [] [] (st.ts.src.tm valS) imgV := by
    have e1 : ts1.src.tm valS = st.ts.src.tm valS := hE.src.tm hvs
    rwa [e1] at hTrV0
  have hTrT' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] ty imgT := by rw [← hsrc.1]; exact hTrT
  have hTrV' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] val imgV := by rw [← hsrc.2]; exact hTrV
  obtain ⟨hstg, hnG, hnV⟩ := valSpecS_sound hinv.src hsp (d := e.decl) (n := nm) (tyId := tyS) (valId := valS)
    (fun tv htv => by rw [hv] at htv; cases htv; exact hsrc) hS
  have hfresh : env.constants nm = none := absent_of_check hinv.dom (by simpa using hA) nm (by simp)
  let ci : VDefVal := { name := nm, uvars := lps.length, type := imgT, value := imgV }
  obtain ⟨env', hadd⟩ := addConst_exists (n := nm) ci.toVConstant hfresh
  refine ⟨hS, ci, ⟨rfl, rfl, ?_, ?_⟩, .inl hHT, hstg, hnG, hnV, env', hadd, ts3, rs', ?_, by rw [hthm]; exact hcm⟩
  · rw [hlook, hkv, hrs] at hTrT'; exact hTrT'
  · rw [hlook, hkv, hrs] at hTrV'; exact hTrV'
  · have hSinv : ts1.u.s.Inv := hT1.hu.store
    have hconst : ∀ {j : Nat} {v : VExpr}, ImgAt ts1.u.s [] j v → ts1.u.s.tm j = fun _ _ => v :=
      fun {j v} h => funext fun L => funext fun k => by
        have hl0 : ts1.u.s.lvl j = 0 := by have := h.2.2.1.1; simp only [List.map_nil, List.length_nil] at this; omega
        rw [Store.tm_lvl0 hSinv _ L k 0 0 hl0]; exact h.2.2.2
    have hmT := hconst hjT
    have hm : st.ts.u.s.size ≤ ts1.u.s.size := hE.u.store.size
    have hpre' : ∀ i, i < st.ts.u.s.size → ts1.u.s.tm i = st.ts.u.s.tm i := fun i hi => hE.u.store.tm i hi
    have hsz : cfg.srcBase ≤ ts1.src.size := Nat.le_trans hsb hE.src.size
    have hTrT'' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] ty imgT := by rw [← hsrc.1]; exact hTrT
    have hTrV'' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] val imgV := by rw [← hsrc.2]; exact hTrV
    have htyT : ∀ t, (lazyTy cfg.km st lps (valTerms e.decl).1).get = some t → t = ci.type := fun t ht => by
      have ht' : trF cfg.km.prof st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small st.env) st.rs lps linkFuel [] ty = some t := by
        have h2 : (lazyTy cfg.km st lps ty).get = some t := by rw [hd] at ht; exact ht
        exact h2
      exact trF_sweep_eq hinv.le hTrT'' ht'
    have hvalT : ∀ x, trF cfg.km.prof st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small st.env) st.rs lps linkFuel []
        (valTerms e.decl).2 = some x → x = ci.value := fun x hx => by
      rw [hd] at hx
      exact trF_sweep_eq hinv.le hTrV'' hx
    have hlit : ∀ s, nm ≠ litName s ∧ nm ≠ litNameQ s ∧ nm ≠ litNameV s := fun s => by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp_all [IsLitNameG, isLitVB, litName, litNameQ, litNameV]
    simp only [hthm]
    obtain ⟨hcpt, hsrc3⟩ := dropScratch_spec hdr
    obtain ⟨hS3, hP3, hrsz, hroot⟩ := compactTo_pre (env := env') (U := lps.length) hSinv hm hpre' hE.u.zero hE.u.succ
      hE.u.btrue hE.u.dbl hcpt
    have hsrc3' : ts3.src.Inv := by rw [hsrc3]; exact (SStore.truncate_inv hT1.hs hsz).1
    have hr1 : rs'.size = 1 := by simpa using hrsz
    have e0 : rs'[0]! = rs'[0]'(by omega) := getElem!_pos rs' 0 (by omega)
    obtain ⟨h0a, h0b⟩ := hroot 0 (by simp) (by omega)
    refine ⟨valueTables_inv hinv hP3 hS3 hsrc3' ⟨by rw [e0]; exact h0a, by rw [e0]; exact h0b.trans (show ts1.u.s.tm tyI = _ from hmT)⟩ ?_ rfl rfl hadd htyT hvalT hlit, (valueTables_pre hP3 hS3).1, (valueTables_pre hP3 hS3).2, ts1.src, hE.src, by rw [hsrc3]; exact (SStore.truncate_inv hT1.hs hsz).2.2, by rw [hsrc3]; exact (SStore.truncate_inv hT1.hs hsz).2.1⟩
    intro v hv'
    cases hv'

/-! ## A row translated by `imgRun` -/

theorem _root_.Sgcheck.U.TM.trP_genv (kp : Soulgem.Spec.KProfile) (cx : TCx) (g : VEnv) :
    ∀ n e, TM.trP kp { cx with genv := g } n e = TM.trP kp cx n e := by
  intro n
  induction n with
  | zero => intro e; rfl
  | succ n ih =>
    have ih' : TM.trP kp { cx with genv := g } n = TM.trP kp cx n := funext ih
    intro e; simp only [TM.trP, TM.trPNode, ih']; rfl

theorem imgTM_genv (kp : Soulgem.Spec.KProfile) (tcx : TCx) (g : VEnv) (d : Declaration) (tyS valS : Nat) :
    imgTM kp { tcx with genv := g } d tyS valS = imgTM kp tcx d tyS valS := by
  unfold imgTM
  simp only [TM.trP_genv]

theorem imgTM_ok {kp : Soulgem.Spec.KProfile} {env : VEnv} {tcx : TCx} (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {ts : TSt} (hT : TOK kp env tcx ts) (d : Declaration) {tyS valS : Nat}
    (hts : tyS < ts.src.size) (hvs : valS < ts.src.size) :
    TOk kp env tcx (imgTM kp tcx d tyS valS) ts fun o ts' => ∀ r, o = some r → r.1 < ts'.u.s.size ∧
      (∀ v, r.2 = some v → v < ts'.u.s.size) ∧ (r.2.isSome = true ↔ ∃ dv, d = .defnDecl dv) := by
  unfold imgTM
  refine tok_bind _ (tok_trP henv hN _ hT hts) fun o1 ts1 hT1 hE1 h1 => ?_
  cases o1 with
  | none => exact tok_pure _ hT1 fun _ h => by cases h
  | some ty =>
    obtain ⟨_, -, h1', -⟩ := h1 ty rfl
    cases d with
    | defnDecl dv =>
      refine tok_bind _ (tok_trP henv hN _ hT1 (hE1.srcLt hvs)) fun o2 ts2 hT2 hE2 h2 => ?_
      cases o2 with
      | none => exact tok_pure _ hT2 fun _ h => by cases h
      | some v =>
        obtain ⟨_, -, h2', -⟩ := h2 v rfl
        refine tok_pure _ hT2 fun r h => ?_
        cases h
        exact ⟨hE2.lt h1', fun w hw => by cases hw; exact h2', by simp⟩
    | _ =>
      refine tok_pure _ hT1 fun r h => ?_
      cases h
      exact ⟨h1', fun w hw => (by cases hw), by simp⟩

/-- The state after `imgRun` extends the row's, over the same source table. -/
def ImgExt (st : SwSt) (ts3 : TSt) : Prop := (∀ env U, StOK env U ts3.u) ∧ StPre st.ts.u ts3.u ∧ ts3.src = st.ts.src

theorem RowHyp.tok {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {tyS valS : Nat} {ty val : Expr} (h : RowHyp cfg st env E rec e spP tyS valS ty val) (lps : List Name) :
    TOK cfg.km.prof env { st.tcxV cfg lps with genv := env } (fresh st.ts) :=
  tok_fresh h.inv.cx h.inv.su h.inv.src h.inv.le fun hcl => by
    simp only [SwSt.tcxV, Bool.and_eq_true, decide_eq_true_eq] at hcl
    obtain ⟨hc, hP⟩ := hcl
    exact ⟨by show LookClosed st.ix.look; rw [h.look]; exact h.cl,
      by show IotaClosed (st.ix.kv cfg.km); rw [h.kv]; exact iotaClosed_of_recs fun r hr => hP ▸ st.rclOK_rs hc r (h.rs ▸ hr),
      siteClosed_of_recs (hP ▸ st.rclOK_rs hc)⟩

theorem RowHyp.withTs {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {tyS valS : Nat} {ty val : Expr} (h : RowHyp cfg st env E rec e spP tyS valS ty val) {ts3 : TSt} (hx : ImgExt st ts3) :
    RowHyp cfg { st with ts := ts3 } env E rec e spP tyS valS ty val :=
  let ⟨h1, h2, h3⟩ := hx
  { inv := ⟨h.inv.cx.pre h2, (h1 env 0).sok, h3 ▸ h.inv.src, h.inv.envEq, h.inv.le, h.inv.dom, h.inv.dfs, h.inv.rul,
      h.inv.eta, h.inv.dfsKeys, h.inv.famsOK, h.inv.etaKeys⟩
    hM := h.hM, proj := h.proj, look := h.look, kv := h.kv, rs := h.rs, nat := h.nat, sp := h.sp, tv := h.tv
    src := by show ts3.src.tm tyS = ty ∧ ts3.src.tm valS = val; rw [h3]; exact h.src
    tyLt := by show tyS < ts3.src.size; rw [h3]; exact h.tyLt
    valLt := by show valS < ts3.src.size; rw [h3]; exact h.valLt
    base := by show ts3.src.size = _; rw [h3]; exact h.base
    cl := h.cl }

theorem RowImg.ofTs {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {nm : Name}
    {lps : List Name} {ty val : Expr} {S : SwSt} {ts3 : TSt} (hx : ImgExt st ts3)
    (h : RowImg cfg { st with ts := ts3 } env E rec e nm lps ty val S) : RowImg cfg st env E rec e nm lps ty val S := by
  obtain ⟨ci, h1, h2, h3, h4, h5, env', h6, ts4, rs', ⟨h7, h8, h9, S2, h10, h11⟩, h12⟩ := h
  refine ⟨ci, h1, h2, h3, h4, h5, env', h6, ts4, rs', ⟨h7, ?_, h9, S2, ?_, h11⟩, h12⟩
  · exact ⟨Nat.le_trans hx.2.1.size h8.size, fun i hi => (h8.tm i (Nat.lt_of_lt_of_le hi hx.2.1.size)).trans (hx.2.1.tm i hi),
      h8.zero.trans hx.2.1.zero, h8.succ.trans hx.2.1.succ, h8.btrue.trans hx.2.1.btrue, h8.dbl.trans hx.2.1.dbl⟩
  · exact hx.2.2 ▸ h10

theorem imgRun_spec {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {tyS valS : Nat} {ty val : Expr} (h : RowHyp cfg st env E rec e spP tyS valS ty val) (lps : List Name) :
    match imgRun cfg (st.tcxV cfg lps) e.decl tyS valS st.ts with
    | .img r ts3 => ImgExt st ts3 ∧ r.1 < ts3.u.s.size ∧ (∀ v, r.2 = some v → v < ts3.u.s.size) ∧
        (r.2.isSome = true ↔ ∃ dv, e.decl = .defnDecl dv)
    | .slow ts3 => ImgExt st ts3
    | .bad _ => True := by
  have hN' : ({ st.tcxV cfg lps with genv := env } : TCx).natRec = true →
      NatRec ({ st.tcxV cfg lps with genv := env } : TCx).recs := by
    intro hn; show NatRec st.rs; rw [h.rs]; exact h.nat hn
  have hok := imgTM_ok rfl hN' (h.tok lps) e.decl (tyS := tyS) (valS := valS) h.tyLt h.valLt
  rw [imgTM_genv] at hok
  unfold imgRun imgTMWith
  dsimp only
  cases hr : imgTM cfg.km.prof (st.tcxV cfg lps) e.decl tyS valS (fresh st.ts) with
  | error m ts1 =>
    rw [show runTM (fresh st.ts) (imgTM cfg.km.prof (st.tcxV cfg lps) e.decl tyS valS) = (.error m, ts1) by
      simp only [runTM, EStateM.run, hr]]
    trivial
  | ok o ts1 =>
    obtain ⟨hT1, hE, hP⟩ := hok o ts1 hr
    have hpre : StPre st.ts.u ts1.u :=
      ⟨hE.u.store.size, fun i hi => hE.u.store.tm i hi, hE.u.zero, hE.u.succ, hE.u.btrue, hE.u.dbl⟩
    rw [show runTM (fresh st.ts) (imgTM cfg.km.prof (st.tcxV cfg lps) e.decl tyS valS) = (.ok o, ts1) by
      simp only [runTM, EStateM.run, hr]]
    cases o with
    | some r =>
      obtain ⟨h1, h2, h3⟩ := hP r rfl
      exact ⟨⟨fun env' U => hT1.hu.sok.fresh env' U, ⟨hpre.size, hpre.tm, hpre.zero, hpre.succ, hpre.btrue, hpre.dbl⟩, rfl⟩,
        h1, h2, h3⟩
    | none =>
      dsimp only
      rcases hc : runTM ts1 (TM.u (M.compactTo st.ts.u.s.size #[])) with ⟨_ | rs, ts2⟩
      · trivial
      · obtain ⟨hc', -⟩ := runTM_u hc
        exact ⟨fun env' U => (compactTo_pre hT1.hu.store hpre.size hpre.tm hpre.zero hpre.succ hpre.btrue hpre.dbl hc').1,
          (compactTo_pre (env := env) (U := 0) hT1.hu.store hpre.size hpre.tm hpre.zero hpre.succ hpre.btrue hpre.dbl hc').2.1,
          rfl⟩

theorem imgOk_pass_cases {cfg : Cfg} {capV : Nat} {st : SwSt} {ts3 : TSt} {r : Nat × Option Nat} {e : KDecl} {spP : SpS}
    {nm : Name} {lps : List Name} {tyS valS : Nat} (h : (imgOk cfg capV st ts3 r e spP nm lps tyS valS).1 = true) :
    valSpecS ts3.src spP e.decl nm tyS valS = true ∧ namesAbsentB st.ix cfg.base [nm] = true ∧
    ∃ ts1, tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS ts3 = (.ok r.1, ts1) ∧
      (axRowB cfg e nm tyS valS = true ∨ ∃ vi ts2,
        valRun cfg.km.prof ((st.tcxV cfg lps).withCap capV) valS r.1 ts1 = (.ok vi, ts2) ∧ ∀ v, r.2 = some v → vi = v) := by
  revert h
  unfold imgOk
  dsimp only
  rcases htyK : tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS ts3 with ⟨tyR, ts1⟩
  cases tyR with
  | error m => intro h; cases h
  | ok tyI =>
    dsimp only
    cases hax : axRowB cfg e nm tyS valS with
    | true =>
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
      subst h3
      exact ⟨h1, h2, ts1, rfl, .inl rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hv : valRun cfg.km.prof ((st.tcxV cfg lps).withCap capV) valS tyI ts1 with ⟨valR, ts2⟩
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      subst h3
      refine ⟨h1, h2, ts1, rfl, .inr ?_⟩
      cases valR with
      | error m => cases h4
      | ok vi =>
        refine ⟨vi, ts2, hv, fun v hv' => ?_⟩
        rw [hv'] at h4
        exact beq_iff_eq.1 h4

theorem imgCommit_eq {cfg : Cfg} {st : SwSt} {ts3 : TSt} {r : Nat × Option Nat} {e : KDecl} {nm : Name} {lps : List Name}
    {valS : Nat} {ty val : Expr} (hv : valTV e.decl = some (ty, val)) (hs : ts3.src.Inv) (hvs : valS < ts3.src.size)
    (hval : ts3.src.tm valS = val) (hr : r.2.isSome = true ↔ ∃ dv, e.decl = .defnDecl dv) (t : TSt) :
    imgCommit cfg { st with ts := t } e nm lps valS r ts3 = valueCommit cfg st e nm lps ts3 (#[r.1, r.2.getD 0] : Array Nat)[0]!
      (match e.decl with | .defnDecl _ => some (#[r.1, r.2.getD 0] : Array Nat)[1]! | _ => none) := by
  obtain ⟨r1, r2⟩ := r
  unfold imgCommit
  cases hd : e.decl with
  | thmDecl tv =>
    have hget : (thmThunk ts3.src.nodes valS).get = kValE e := by
      obtain ⟨e', he', hv'⟩ := NTab.exprOf_spec hs.tabOK hvs
      show ((if ts3.src.nodes.top.size = 0 then (⟨ts3.src.nodes.base, #[]⟩ : NTab) else ts3.src.nodes).exprOf
        valS).getD default = kValE e
      rw [thmThunk_tab, he', Option.getD_some, ← SStore.tm_of_v hv', hval]
      rw [hd] at hv; simp only [kValE, hd]; simp [valTV] at hv; exact hv.2.symm
    exact valueCommitT_eq (st := st) hget
  | defnDecl dv =>
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 (hr.2 ⟨dv, hd⟩)
    dsimp only at hv'
    subst hv'
    rfl
  | _ =>
    cases r2 with
    | none => rfl
    | some v => obtain ⟨dv, h⟩ := hr.1 rfl; rw [hd] at h; cases h

theorem img_pass {cfg : Cfg} {capV : Nat} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {nm : Name} {lps : List Name} {tyS valS : Nat} {ty val : Expr} {r : Nat × Option Nat} {ts3 : TSt}
    (h : RowHyp cfg st env E rec e spP tyS valS ty val) (hx : ImgExt st ts3) (hr1 : r.1 < ts3.u.s.size)
    (hr2 : ∀ v, r.2 = some v → v < ts3.u.s.size) (hr3 : r.2.isSome = true ↔ ∃ dv, e.decl = .defnDecl dv)
    (hok : (imgOk cfg capV { st with ts := TSt.blank } ts3 r e spP nm lps tyS valS).1 = true) :
    valSpecS st.ts.src spP e.decl nm tyS valS = true ∧ RowImg cfg st env E rec e nm lps ty val
      (valueCommit cfg st e nm lps ts3 (#[r.1, r.2.getD 0] : Array Nat)[0]!
        (match e.decl with | .defnDecl _ => some (#[r.1, r.2.getD 0] : Array Nat)[1]! | _ => none)) := by
  obtain ⟨hS, hA, ts1, htyK, hval⟩ := imgOk_pass_cases hok
  have h3 := h.withTs hx
  obtain ⟨hall, hpre, hsrcE⟩ := hx
  rw [hsrcE] at hS
  have hv := h.tv
  have hd := valTerms_of_valTV hv
  have hN' : ({ st.tcxV cfg lps with genv := env } : TCx).natRec = true →
      NatRec ({ st.tcxV cfg lps with genv := env } : TCx).recs := by
    intro hn; show NatRec st.rs; rw [h.rs]; exact h.nat hn
  have hty' : tyRun cfg.km.prof { st.tcxV cfg lps with genv := env } tyS ts3 = (.ok r.1, ts1) := by
    rw [tyRun_genv]; exact tyRunK_ok htyK
  have hts3 : tyS < ts3.src.size := h3.tyLt
  have hvs3 : valS < ts3.src.size := h3.valLt
  obtain ⟨hT1, hE, imgT, hTrT, hjT, hwT, huT⟩ := tyRun_sound h.hM h.proj rfl hN' (h3.tok lps) hts3 hty'
  have hTrT' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] ty imgT := by
    have := hTrT; rw [show ts3.src.tm tyS = ty from h3.src.1] at this; exact this
  have hconst : ∀ {ts2 : TSt} {j : Nat} {v : VExpr}, ts2.u.s.Inv → TExt (fresh ts3) ts2 → j < ts3.u.s.size →
      ImgAt ts2.u.s [] j v → ts3.u.s.tm j = fun _ _ => v := fun {ts2 j v} hSi hE2 hj hi => by
    rw [← show ts2.u.s.tm j = ts3.u.s.tm j from hE2.u.store.tm j hj]
    funext L k
    have hl0 : ts2.u.s.lvl j = 0 := by have := hi.2.2.1.1; simp only [List.map_nil, List.length_nil] at this; omega
    rw [Store.tm_lvl0 hSi _ L k 0 0 hl0]; exact hi.2.2.2
  have hmT := hconst hT1.hu.store hE hr1 hjT
  obtain ⟨imgV, hTrV, hwf, hmV⟩ : ∃ imgV, TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] val imgV ∧
      ValWF cfg.axs e.decl nm ty val env { name := nm, uvars := lps.length, type := imgT, value := imgV } ∧
      ∀ v, r.2 = some v → ts3.u.s.tm v = fun _ _ => normLvE imgV := by
    rcases hval with hax | ⟨vi, ts2, hval, hvi⟩
    · obtain ⟨⟨ov, hov⟩, hSV, hmem⟩ := axRowB_spec hax
      have hTV : ty = val := by rw [← h.src.1, ← h.src.2, hSV]
      obtain ⟨u, hu⟩ := huT
      refine ⟨imgT, hTV ▸ hTrT', .inr ⟨hmem, hTV, ⟨ov, hov⟩, u, hu.symm.trans hu⟩, fun v hv' => ?_⟩
      obtain ⟨dv, hdv⟩ := hr3.1 (by rw [hv']; rfl)
      rw [hov] at hdv; cases hdv
    · have hval' : valRun cfg.km.prof (TCx.withCap { st.tcxV cfg lps with genv := env } capV) valS r.1 ts1 = (.ok vi, ts2) :=
        (valRun_genv cfg.km.prof ((st.tcxV cfg lps).withCap capV) env valS r.1 ts1).trans hval
      have hvs1 : valS < ts1.src.size := Nat.lt_of_lt_of_le hvs3 hE.src.size
      obtain ⟨hT2, hE2, imgV, hTrV0, hjV, hwV, hHT⟩ :=
        valRun_sound (tcx := TCx.withCap { st.tcxV cfg lps with genv := env } capV) h.hM (fun hh => h.proj hh) rfl hN'
          (hT1.withCap capV) hvs1 hjT hwT huT hval'
      refine ⟨imgV, ?_, .inl hHT, fun v hv' => ?_⟩
      · have e1 : ts1.src.tm valS = val := (hE.src.tm hvs3).trans h3.src.2
        rw [e1] at hTrV0; exact hTrV0
      · cases hvi v hv'
        exact hconst hT2.hu.store (hE.trans hE2) (hr2 _ hv') hjV
  obtain ⟨hstg, hnG, hnV⟩ := valSpecS_sound h.inv.src h.sp (d := e.decl) (n := nm) (tyId := tyS) (valId := valS)
    (fun tv htv => by rw [hv] at htv; cases htv; exact h.src) hS
  have hfresh : env.constants nm = none := absent_of_check h.inv.dom (by simpa using hA) nm (by simp)
  let ci : VDefVal := { name := nm, uvars := lps.length, type := imgT, value := imgV }
  obtain ⟨env', hadd⟩ := addConst_exists (n := nm) ci.toVConstant hfresh
  have htyT : ∀ t, (lazyTy cfg.km st lps (valTerms e.decl).1).get = some t → t = ci.type := fun t ht => by
    have h2 : (lazyTy cfg.km st lps ty).get = some t := by rw [hd] at ht; exact ht
    exact trF_sweep_eq h.inv.le hTrT' h2
  have hvalT : ∀ x, trF cfg.km.prof st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small st.env) st.rs lps linkFuel []
      (valTerms e.decl).2 = some x → x = ci.value := fun x hx => by
    rw [hd] at hx
    exact trF_sweep_eq h.inv.le hTrV hx
  have hlit : ∀ s, nm ≠ litName s ∧ nm ≠ litNameQ s ∧ nm ≠ litNameV s := fun s => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp_all [IsLitNameG, isLitVB, litName, litNameQ, litNameV]
  have hs3 : ts3.src.Inv := hsrcE ▸ h.inv.src
  have hvalI : ∀ w, (match e.decl with | .defnDecl _ => some (#[r.1, r.2.getD 0] : Array Nat)[1]! | _ => none) = some w →
      w < ts3.u.s.size ∧ ts3.u.s.tm w = fun _ _ => normLvE ci.value := fun w hw => by
    cases hdl : e.decl <;> rw [hdl] at hw <;> try cases hw
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.1 (hr3.2 ⟨_, hdl⟩)
    show r.2.getD 0 < _ ∧ ts3.u.s.tm (r.2.getD 0) = _
    rw [hv']
    exact ⟨hr2 v hv', hmV v hv'⟩
  have hinv' := valueTables_inv h.inv hpre (hall env' lps.length) hs3 (ci := ci) (tyI' := (#[r.1, r.2.getD 0] : Array Nat)[0]!)
    ⟨hr1, hmT⟩ hvalI rfl rfl hadd htyT hvalT hlit
  refine ⟨hS, ci, ⟨rfl, rfl, ?_, ?_⟩, hwf, hstg, hnG, hnV, env', hadd, ts3, #[r.1, r.2.getD 0],
    ⟨?_, (valueTables_pre hpre (hall env' lps.length)).1, (valueTables_pre hpre (hall env' lps.length)).2, st.ts.src, .refl _,
      hsrcE ▸ .refl _, by rw [hsrcE]; exact h.base⟩, rfl⟩
  · have := hTrT'; rw [h.look, h.kv, h.rs] at this; exact this
  · have := hTrV; rw [h.look, h.kv, h.rs] at this; exact this
  · exact hinv'

theorem valueRowV_pass (capV : Nat) (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) : ValuePass cfg st e spP nm lps tyS valS (valueRowV capV cfg st e spP nm lps tyS valS) := by
  intro env E rec ty val h hrow
  have hspec := imgRun_spec h lps
  revert hrow
  unfold valueRowV
  dsimp only
  cases hr : imgRun cfg (st.tcxV cfg lps) e.decl tyS valS st.ts with
  | img r ts3 =>
    rw [hr] at hspec
    obtain ⟨hx, h1, h2, h3⟩ := hspec
    unfold okThen
    intro hrow
    have h4 := h.withTs hx
    have hc := imgCommit_eq (cfg := cfg) (st := st) (nm := nm) (lps := lps) h.tv h4.inv.src h4.valLt h4.src.2 h3 ts3
    obtain ⟨hS, hI⟩ := img_pass (capV := capV) (nm := nm) (lps := lps) h hx h1 h2 h3 hrow
    refine ⟨hS, ?_⟩
    show RowImg cfg st env E rec e nm lps ty val (imgCommit cfg { st with ts := ts3 } e nm lps valS r ts3)
    rw [hc]; exact hI
  | slow ts3 =>
    rw [hr] at hspec
    have h4 := h.withTs hspec
    dsimp only
    split
    · rename_i tv hthm
      intro hrow
      have hrow' := hrow
      rw [thmRowV_fst, Bool.and_eq_true] at hrow'
      obtain ⟨hS, hI⟩ := thmRow_pass hthm h4 hrow'.1 hrow'.2
      rw [thmRowV_snd]
      exact ⟨hspec.2.2 ▸ hS, hI.ofTs hspec⟩
    · intro hrow
      obtain ⟨hS, hI⟩ := valueRow_pass _ _ _ _ _ _ _ _ _ _ _ _ _ h4 hrow
      exact ⟨hspec.2.2 ▸ hS, hI.ofTs hspec⟩
  | bad ts3 => intro hrow; cases hrow

theorem entryRowWith_value (vr : ValueRowFn) (cfg : Cfg) (st0 : SwSt) (e : KDecl) (eid : Array Nat) {nm : Name}
    {lps : List Name} {tyS valS : Nat} (hcore : coreLikeB cfg.base e.decl = false)
    (hvp : valParts e eid = some (nm, lps, tyS, valS)) :
    (entryRowWith vr cfg st0 e eid).1 = ((templRow (preRow st0 e) e eid).1 && ((litRow cfg (pre3 st0 e eid) e eid).1 &&
      (vr cfg (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).1)) ∧
    (entryRowWith vr cfg st0 e eid).2.1 = (vr cfg (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).2.1 := by
  unfold entryRowWith
  simp only [hcore, hvp]
  exact ⟨rfl, rfl⟩

theorem entryRowWith_eq (vr : ValueRowFn) (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat)
    (h : coreLikeB cfg.base e.decl = true ∨ valParts e eid = none) :
    entryRowWith vr cfg st e eid = entryRow cfg st e eid := by
  unfold entryRowWith entryRow
  cases hc : coreLikeB cfg.base e.decl
  · rw [hc] at h
    simp only [h.resolve_left (by simp)]
    rfl
  · rfl

/-! ## The fold over a row function -/

theorem entry_templT {cfg : Cfg} {kL : Nat} {E : List KDecl} {st : SwSt} {env : VEnv} {e : KDecl} {eid : Array Nat}
    (hbase : cfg.base = Core.coreEnvK cfg.km.prof) (hinv : SwInv cfg st env) (hbe : cfg.base ≤ env)
    (hon : st.litOn = true ↔ kL < E.length) (hk1 : E.length = kL → declLits e.decl ≠ [])
    (hmem : ∀ y, y ∈ declLitsS st.ts.src e.decl eid ↔ y ∈ declLits e.decl)
    (hT : (templRow (preRow st e) e eid).1 = true) (hEk : E.length = kL) : TemplAny env := by
  have hoff : st.litOn = false := by
    cases hlo : st.litOn
    · rfl
    · exfalso; have := hon.1 hlo; omega
  exact templ_first hinv ((templBase_le_coreEnvK cfg.km.prof).trans (hbase ▸ hbe)) hT hoff ((litsEmpty_false_iff hmem).2 (hk1 hEk))


def EntryLemmaR (R : RowFn) (cfg : Cfg) (d : Dec) (kL : Nat) : Prop :=
  ∀ (E : List KDecl) (rec : List RBlock) (st : SwSt) (env : VEnv) (e : KDecl) (eid : Array Nat),
    ((valTV e.decl).isSome = true → e.recs = []) →
    Rr cfg d E st env rec → AdmitsKT cfg.km cfg.axs cfg.base E env rec → Frame kL E env →
    (st.litOn = true ↔ kL < E.length) → (E.length < kL → declLits e.decl = []) → (E.length = kL → declLits e.decl ≠ []) →
    (∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV e.decl = some (ty, val) →
      st.ts.src.tm a = ty ∧ st.ts.src.tm b = val ∧ a < st.ts.src.size ∧ b < st.ts.src.size) →
    (R cfg st e eid).1 = true →
    ∃ env' rec', Rr cfg d (E ++ [e]) (R cfg st e eid).2.1 env' rec' ∧
      ((R cfg st e eid).2.1.litOn = true ↔ kL < (E ++ [e]).length) ∧
      ((E.length + 1 = kL → TemplAny env') → AdmitsKT cfg.km cfg.axs cfg.base (E ++ [e]) env' rec' ∧ Frame kL (E ++ [e]) env')

theorem fold_admitsR (R : RowFn) {cfg : Cfg} {d : Dec} {kL : Nat} {log : List (KDecl × Array Nat)} {st0 : SwSt}
    (hbase : cfg.base = Core.coreEnvK cfg.km.prof) (hlit0 : LitInvK cfg.base)
    (h0 : Rr cfg d [] st0 cfg.base []) (hon0 : st0.litOn = true ↔ kL < 0)
    (hk0 : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → k < kL → declLits x.1.decl = [])
    (hk1 : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → k = kL → declLits x.1.decl ≠ [])
    (hEidS : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → ∀ S : SStore, SStore.Ext (srcOf d) S →
      ∀ a b ty val, x.2[0]? = some a → x.2[1]? = some b → valTV x.1.decl = some (ty, val) →
        S.tm a = ty ∧ S.tm b = val ∧ a < S.size ∧ b < S.size)
    (hlogQ : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → (valTV x.1.decl).isSome = true → x.1.recs = [])
    (hkn : log.length ≠ kL) (hok : ∀ st e eid, (R cfg st e eid).1 = true → (templRow (preRow st e) e eid).1 = true)
    (hentry : EntryLemmaR R cfg d kL) (hall : AllPassR R cfg log st0) :
    ∃ env rec, AdmitsKT cfg.km cfg.axs cfg.base (log.map Prod.fst) env rec := by
  have key : ∀ k, k ≤ log.length → ∃ env rec, Rr cfg d ((log.map Prod.fst).take k) (stAtR R cfg log st0 k) env rec ∧
      ((stAtR R cfg log st0 k).litOn = true ↔ kL < k) ∧
      ((k = kL → TemplAny env) → AdmitsKT cfg.km cfg.axs cfg.base ((log.map Prod.fst).take k) env rec ∧
        Frame kL ((log.map Prod.fst).take k) env) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨cfg.base, [], h0, hon0, fun hT => ⟨AdmitsKT.base, hlit0, fun _ => by simp, fun hk => hT (by simp at hk; omega)⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨env, rec, hR, hon, hQ⟩ := ih (by omega)
      obtain ⟨x, hx⟩ : ∃ x, log[k]? = some x := ⟨log[k], List.getElem?_eq_getElem (by omega)⟩
      have hrow := hall k x hx
      have hlen : ((log.map Prod.fst).take k).length = k := by simp; omega
      have hEid' : ∀ a b ty val, x.2[0]? = some a → x.2[1]? = some b → valTV x.1.decl = some (ty, val) →
          (stAtR R cfg log st0 k).ts.src.tm a = ty ∧ (stAtR R cfg log st0 k).ts.src.tm b = val ∧
            a < (stAtR R cfg log st0 k).ts.src.size ∧ b < (stAtR R cfg log st0 k).ts.src.size :=
        hEidS k x hx _ hR.src.1
      have hmem : ∀ y, y ∈ declLitsS (stAtR R cfg log st0 k).ts.src x.1.decl x.2 ↔ y ∈ declLits x.1.decl :=
        declLitsS_mem hR.inv.src (fun a b ty val h0 h1 hv => hEid' a b ty val h0 h1 hv)
      have hk1' : ((log.map Prod.fst).take k).length = kL → declLits x.1.decl ≠ [] := fun h => hk1 k x hx (by omega)
      have hk0' : ((log.map Prod.fst).take k).length < kL → declLits x.1.decl = [] := fun h => hk0 k x hx (by omega)
      have hQ' : AdmitsKT cfg.km cfg.axs cfg.base ((log.map Prod.fst).take k) env rec ∧ Frame kL ((log.map Prod.fst).take k) env :=
        hQ (fun hkk => entry_templT hbase hR.inv hR.base (by rw [hlen]; exact hon) (by rw [hlen] at hk1' ⊢; exact hk1' ) hmem
          (hok _ _ _ hrow) (by rw [hlen]; exact hkk.symm ▸ rfl))
      obtain ⟨env', rec', hR', hon', hstep⟩ :=
        hentry _ rec _ env x.1 x.2 (hlogQ k x hx) hR hQ'.1 hQ'.2 (by rw [hlen]; exact hon) hk0' hk1' hEid' hrow
      refine ⟨env', rec', ?_, ?_, ?_⟩
      · have := hR'; simpa only [stAtR, hx, take_succ_log log hx] using hR'
      · have := hon'; simpa only [stAtR, hx, take_succ_log log hx, List.length_append, List.length_singleton, hlen] using hon'
      · intro hT
        have := hstep (by rw [hlen]; exact hT)
        simpa only [take_succ_log log hx] using this
  obtain ⟨env, rec, -, -, hQ⟩ := key log.length (Nat.le_refl _)
  have := (hQ fun h => absurd h hkn).1
  rw [List.take_of_length_le (by simp)] at this
  exact ⟨env, rec, this⟩


theorem entryLemmaV (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {cfg : Cfg} {d : Dec} {kL : Nat} (hP : PiInjK cfg.km)
    (hbase : cfg.base = Core.coreEnvK cfg.km.prof) (hE : EntryLemma cfg d kL) : EntryLemmaR (entryRowV capOf) cfg d kL := by
  intro E rec st env e eid hrecs hR hA hF hon hk0 hk1 hEid hrow
  unfold entryRowV at hrow ⊢
  by_cases hb : coreLikeB cfg.base e.decl = true ∨ valParts e eid = none
  · rw [entryRowWith_eq _ cfg st e eid hb] at hrow ⊢
    exact hE E rec st env e eid trivial hrecs hR hA hF hon hk0 hk1 hEid hrow
  · obtain ⟨hc, hvp⟩ := not_or.1 hb
    obtain ⟨⟨nm, lps, tyS, valS⟩, hvp⟩ := Option.ne_none_iff_exists'.1 hvp
    obtain ⟨ty, val, hv, -, -⟩ := valParts_tv hvp
    obtain ⟨h1, h2⟩ := entryRowWith_value (valueRowV (capOf cfg st e eid)) cfg st e eid (by simpa using hc) hvp
    obtain ⟨-, env', h3⟩ := value_entry hP hbase hR hA hF hvp (hrecs (by rw [hv]; rfl)) hEid hon hk0 hk1 h1 h2
      (valueRowV_pass _ _ _ _ _ _ _ _ _) hrow
    exact ⟨env', rec, h3⟩

theorem usweep_sound_piV (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {d : Dec} {cap : Nat}
    {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hP : PiInjK cfg.km) {axs : List Name} (hinit : initSt d cap memoR zI axs = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : DecInv d)
    (hall : AllPassR (entryRowV capOf) cfg (claimLog d) st0) :
    ∃ env rec, AdmitsKT cfg.km cfg.axs cfg.base ((claimLog d).map Prod.fst) env rec := by
  have hbase := initSt_base hinit
  obtain ⟨hk0, hk1, hkn⟩ := kLg_spec (claimLog d)
  refine fold_admitsR (entryRowV capOf) (d := d) (kL := kLg ((claimLog d).map Prod.fst)) hbase ?_ (initSt_Rr hinit (srcOf_inv hI))
    (by simp [initSt_litOn hinit]) hk0 hk1 (fun k x hx S hS => eidFacts hE hI (claimLog_idx hx) S hS) (hrecs_of_eid hE)
    hkn (fun _ _ _ h => entryRowWith_templ h)
    (entryLemmaV capOf hP hbase (entryLemma_of_kinds hP hbase (core_entry hP hbase) (plain_entry hP hbase)
      (nested_entry hP hbase))) hall
  rw [hbase, ← Core.coreEnvOfK_all]; exact litInvK_coreEnvOfK _ _

theorem Rr_freeSrc {cfg : Cfg} {d : Dec} {E : List KDecl} {st : SwSt} {env : VEnv} {rec : List RBlock}
    (h : Rr cfg d E st env rec) (mask : ByteArray) : Rr cfg d E (st.freeSrc mask) env rec where
  inv := ⟨h.inv.cx, h.inv.su, SStore.free_inv h.inv.src 0 mask, h.inv.envEq, h.inv.le, h.inv.dom, h.inv.dfs, h.inv.rul,
    h.inv.eta, h.inv.dfsKeys, h.inv.famsOK, h.inv.etaKeys⟩
  lit := ⟨h.lit.mirror, h.lit.ty, h.lit.eq, h.lit.pend, h.lit.strTP, h.lit.lzNone, h.lit.dfsLit, h.lit.chr⟩
  ix := h.ix
  sp := h.sp
  rs := h.rs
  nat := h.nat
  erev := h.erev
  src := ⟨h.src.1.trans (SStore.free_ext _ 0 mask).1, (SStore.free_size _ 0 mask).trans h.src.2.1, h.src.2.2⟩
  projF := h.projF
  base := h.base

theorem usweep_sound_piF (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {d : Dec} {cap : Nat}
    {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hP : PiInjK cfg.km) {axs : List Name} (hinit : initSt d cap memoR zI axs = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : DecInv d)
    (mask : ByteArray) (hall : AllPassR (entryRowV capOf) cfg (claimLog d) (st0.freeSrc mask)) :
    ∃ env rec, AdmitsKT cfg.km cfg.axs cfg.base ((claimLog d).map Prod.fst) env rec := by
  have hbase := initSt_base hinit
  obtain ⟨hk0, hk1, hkn⟩ := kLg_spec (claimLog d)
  refine fold_admitsR (entryRowV capOf) (d := d) (kL := kLg ((claimLog d).map Prod.fst)) hbase ?_
    (Rr_freeSrc (initSt_Rr hinit (srcOf_inv hI)) mask)
    (by simp [SwSt.freeSrc, initSt_litOn hinit]) hk0 hk1 (fun k x hx S hS => eidFacts hE hI (claimLog_idx hx) S hS) (hrecs_of_eid hE)
    hkn (fun _ _ _ h => entryRowWith_templ h)
    (entryLemmaV capOf hP hbase (entryLemma_of_kinds hP hbase (core_entry hP hbase) (plain_entry hP hbase)
      (nested_entry hP hbase))) hall
  rw [hbase, ← Core.coreEnvOfK_all]; exact litInvK_coreEnvOfK _ _

theorem usweep_sound_piT {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hP : PiInjK cfg.km) {axs : List Name} (hinit : initSt d cap memoR zI axs = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : DecInv d)
    (hall : AllPassR entryRowT cfg (claimLog d) st0) :
    ∃ env rec, AdmitsKT cfg.km cfg.axs cfg.base ((claimLog d).map Prod.fst) env rec :=
  usweep_sound_piV _ hP hinit hE hI (entryRowT_eq_V ▸ hall)


theorem usweep_sound_finalT {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLineAny {} = .ok d)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hall : AllPassR entryRowT cfg (claimLog d) st0) :
    ∃ env rec, AdmitsK cfg.km cfg.base ((claimLog d).map Prod.fst) env rec :=
  let ⟨env, rec, h⟩ := usweep_sound_piT (Walk.piInjK_of_walk Walk.owed) hinit
    (Sgcheck.decodeLines_eid Sgcheck.EidInv.empty hd) (Sgcheck.decodeLines_inv Sgcheck.DecInv.empty hd) hall
  ⟨env, rec, (initSt_axs hinit ▸ h).toAdmitsK⟩

#print axioms usweep_sound_finalT
#print axioms chunkRows_spec
#print axioms spine_stAtR
#print axioms stAtR_V

theorem arena_outcome_consistentV (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLineAny {} = .ok d)
    {axs : List Name} (hinit : initSt (realizeAxioms d) cap memoR zI axs = .ok (cfg, st0))
    (haxs : axs = assumedNames (realizeAxioms d) (axCandidates d))
    (hcode : (mkSweepOutcome mode (realizeAxioms d).header (realizeAxioms d).out.size
      (runLog (realizeAxioms d)).length limit policyRc linkRc checkedCount
      (foldRowsR (entryRowV capOf) cfg (claimLog (realizeAxioms d)) st0).1 decline? reject?).code = 0) :
    d.header = true ∧ limit = none ∧ checkedCount = (claimLog (realizeAxioms d)).length ∧
    (realizeAxioms d).out.size = d.out.size ∧
    (∀ {n : Nat} {k k' : KDecl}, d.out[n]? = some k → (realizeAxioms d).out[n]? = some k' → RealizedOf k k') ∧
    (∀ x ∈ axs, ∃ (n : Nat) (k : KDecl) (v : AxiomVal),
      d.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.name = x ∧ v.isUnsafe = false) ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT cfg.km axs (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK cfg.km (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv cfg.km.prof M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false) := by
  obtain ⟨hh, hlim, hcnt, hacc, -⟩ := mkSweepOutcome_code_zero hcode
  rw [runLog_eq_claimLog] at hcnt
  have hR := realizeAxioms_inv (decodeLines_inv DecInv.empty hd) (decodeLines_eid EidInv.empty hd)
  obtain ⟨env, rec, hA⟩ := usweep_sound_piV capOf (Walk.piInjK_of_walk Walk.owed) hinit hR.eid hR.dec
    (foldRowsR_pass (entryRowV capOf) cfg _ st0 hacc)
  rw [claimLog_fst hR.eid.sz, initSt_base hinit, initSt_axs hinit] at hA
  refine ⟨hR.hdr ▸ hh, hlim, hcnt, hR.size, hR.rel, fun x hx => assumed_of_log hR (haxs ▸ hx), env, rec,
    hA,
    fun h0 => ?_⟩
  subst h0
  have hK := hA.toAdmitsK
  exact ⟨hK, fun V _ => ⟨specK_modelK V _ hK, fun U => specK_consistentK V _ hK U⟩⟩

#print axioms arena_outcome_consistentV

theorem arena_outcome_consistentT {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLineAny {} = .ok d)
    {axs : List Name} (hinit : initSt (realizeAxioms d) cap memoR zI axs = .ok (cfg, st0))
    (haxs : axs = assumedNames (realizeAxioms d) (axCandidates d))
    (hcode : (mkSweepOutcome mode (realizeAxioms d).header (realizeAxioms d).out.size
      (runLog (realizeAxioms d)).length limit policyRc linkRc checkedCount
      (foldRowsR entryRowT cfg (claimLog (realizeAxioms d)) st0).1 decline? reject?).code = 0) :
    d.header = true ∧ limit = none ∧ checkedCount = (claimLog (realizeAxioms d)).length ∧
    (realizeAxioms d).out.size = d.out.size ∧
    (∀ {n : Nat} {k k' : KDecl}, d.out[n]? = some k → (realizeAxioms d).out[n]? = some k' → RealizedOf k k') ∧
    (∀ x ∈ axs, ∃ (n : Nat) (k : KDecl) (v : AxiomVal),
      d.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.name = x ∧ v.isUnsafe = false) ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT cfg.km axs (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK cfg.km (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv cfg.km.prof M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false) :=
  arena_outcome_consistentV _ hd hinit haxs (entryRowT_eq_V ▸ hcode)

#print axioms arena_outcome_consistentT


theorem arena_outcome_consistentI (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {d : Dec}
    {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hI : DecInv d) (hE : EidInv d)
    {axs : List Name} (hinit : initSt (realizeAxioms d) cap memoR zI axs = .ok (cfg, st0))
    (haxs : axs = assumedNames (realizeAxioms d) (axCandidates d))
    (mask : ByteArray) (hall : AllPassR (entryRowV capOf) cfg (claimLog (realizeAxioms d)) (st0.freeSrc mask))
    (hcode : (mkSweepOutcome mode (realizeAxioms d).header (realizeAxioms d).out.size
      (runLog (realizeAxioms d)).length limit policyRc linkRc checkedCount true decline? reject?).code = 0) :
    d.header = true ∧ limit = none ∧ checkedCount = (claimLog (realizeAxioms d)).length ∧
    (realizeAxioms d).out.size = d.out.size ∧
    (∀ {n : Nat} {k k' : KDecl}, d.out[n]? = some k → (realizeAxioms d).out[n]? = some k' → RealizedOf k k') ∧
    (∀ x ∈ axs, ∃ (n : Nat) (k : KDecl) (v : AxiomVal),
      d.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.name = x ∧ v.isUnsafe = false) ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT cfg.km axs (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK cfg.km (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv cfg.km.prof M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false) := by
  obtain ⟨hh, hlim, hcnt, -, -⟩ := mkSweepOutcome_code_zero hcode
  rw [runLog_eq_claimLog] at hcnt
  have hR := realizeAxioms_inv hI hE
  obtain ⟨env, rec, hA⟩ := usweep_sound_piF capOf (Walk.piInjK_of_walk Walk.owed) hinit hR.eid hR.dec mask hall
  rw [claimLog_fst hR.eid.sz, initSt_base hinit, initSt_axs hinit] at hA
  refine ⟨hR.hdr ▸ hh, hlim, hcnt, hR.size, hR.rel, fun x hx => assumed_of_log hR (haxs ▸ hx), env, rec,
    hA,
    fun h0 => ?_⟩
  subst h0
  have hK := hA.toAdmitsK
  exact ⟨hK, fun V _ => ⟨specK_modelK V _ hK, fun U => specK_consistentK V _ hK U⟩⟩

theorem arena_outcome_consistentA (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {ls : List ByteArray} {d : Dec}
    {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLineAny {} = .ok d)
    {axs : List Name} (hinit : initSt (realizeAxioms d) cap memoR zI axs = .ok (cfg, st0))
    (haxs : axs = assumedNames (realizeAxioms d) (axCandidates d))
    (mask : ByteArray) (hall : AllPassR (entryRowV capOf) cfg (claimLog (realizeAxioms d)) (st0.freeSrc mask))
    (hcode : (mkSweepOutcome mode (realizeAxioms d).header (realizeAxioms d).out.size
      (runLog (realizeAxioms d)).length limit policyRc linkRc checkedCount true decline? reject?).code = 0) :
    d.header = true ∧ limit = none ∧ checkedCount = (claimLog (realizeAxioms d)).length ∧
    (realizeAxioms d).out.size = d.out.size ∧
    (∀ {n : Nat} {k k' : KDecl}, d.out[n]? = some k → (realizeAxioms d).out[n]? = some k' → RealizedOf k k') ∧
    (∀ x ∈ axs, ∃ (n : Nat) (k : KDecl) (v : AxiomVal),
      d.out[n]? = some k ∧ k.decl = .axiomDecl v ∧ v.name = x ∧ v.isUnsafe = false) ∧
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT cfg.km axs (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK cfg.km (Core.coreEnvK cfg.km.prof) (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv cfg.km.prof M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false) :=
  arena_outcome_consistentI capOf (decodeLines_inv DecInv.empty hd) (decodeLines_eid EidInv.empty hd) hinit haxs mask hall
    hcode

#print axioms refold_spec
#print axioms chunkRowsSus_eq
#print axioms allPass_capMix
#print axioms arena_outcome_consistentA
#print axioms arena_outcome_consistentI
#print axioms usweep_sound_piF
#print axioms Rr_freeSrc
#print axioms chunkRowsSus_congr
#print axioms refold_congr

end Sgcheck.U.Sweep
