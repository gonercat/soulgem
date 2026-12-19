module

public import Sgcheck.U.ArenaPar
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

theorem thmRowV_fst (cfg : Cfg) (capV : Nat) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) : (thmRowV cfg capV st e spP nm lps tyS valS).1 =
      ((valueRowOkV cfg capV st e spP nm lps tyS valS).1 && (thmRowS cfg st e spP nm lps tyS valS).1) := by
  unfold thmRowV okThen
  rfl

theorem thmRowV_snd (cfg : Cfg) (capV : Nat) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name)
    (tyS valS : Nat) : (thmRowV cfg capV st e spP nm lps tyS valS).2.1 = (thmRowS cfg st e spP nm lps tyS valS).2.1 := by
  unfold thmRowV okThen
  rfl

theorem thmRowT_snd (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name) (tyS valS : Nat) :
    (thmRowT cfg st e spP nm lps tyS valS).2.1 = (thmRowS cfg st e spP nm lps tyS valS).2.1 := by
  unfold thmRowT okThen
  simp only []

theorem entryRowWith_valueRow (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) :
    entryRowWith valueRow cfg st e eid = entryRow cfg st e eid := rfl

theorem entryRowWith_congr {vr vr' : ValueRowFn} {cfg : Cfg} {st : SwSt} {e : KDecl} {eid : Array Nat}
    (h : ∀ st spP nm lps tyS valS, vr cfg st e spP nm lps tyS valS = vr' cfg st e spP nm lps tyS valS) :
    entryRowWith vr cfg st e eid = entryRowWith vr' cfg st e eid := by
  unfold entryRowWith
  simp only [h]

theorem entryRowWith_snd {vr vr' : ValueRowFn} {cfg : Cfg} {st : SwSt} {e : KDecl} {eid : Array Nat}
    (h : ∀ st spP nm lps tyS valS, (vr cfg st e spP nm lps tyS valS).2.1 = (vr' cfg st e spP nm lps tyS valS).2.1) :
    (entryRowWith vr cfg st e eid).2.1 = (entryRowWith vr' cfg st e eid).2.1 := by
  unfold entryRowWith
  simp only []
  generalize templRow (preRow st e) e eid = t
  obtain ⟨okT, st2, trT⟩ := t
  simp only []
  split
  · rfl
  · generalize natRow st2 = n
    obtain ⟨st3, trN⟩ := n
    simp only []
    generalize litRow cfg st3 e eid = l
    obtain ⟨okL, st4, trL⟩ := l
    simp only []
    split
    · rename_i nm lps tyS valS _
      have := h st4 st.sp nm lps tyS valS
      generalize vr cfg st4 e st.sp nm lps tyS valS = a at this ⊢
      generalize vr' cfg st4 e st.sp nm lps tyS valS = b at this ⊢
      obtain ⟨_, _, _⟩ := a
      obtain ⟨_, _, _⟩ := b
      exact this
    · rfl

theorem entryRowS_snd (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) :
    (entryRowS cfg st e eid).2.1 = (entryRowT cfg st e eid).2.1 := by
  unfold entryRowS entryRowT
  refine entryRowWith_snd fun st spP nm lps tyS valS => ?_
  unfold valueRowS valueRowT
  split
  · exact (thmRowT_snd ..).symm
  · rfl

theorem tcxV_withCap (st : SwSt) (cfg : Cfg) (lps : List Name) : (st.tcxV cfg lps).withCap cfg.cap = st.tcxV cfg lps :=
  rfl

theorem valueRowOkV_cap (cfg : Cfg) : valueRowOkV cfg cfg.cap = valueRowOk cfg := by
  funext st e spP nm lps tyS valS
  unfold valueRowOkV valueRowOk
  simp only [tcxV_withCap]
  rfl

theorem entryRowT_eq_V : entryRowT = entryRowV (fun c _ _ _ => c.cap) := by
  funext cfg st e eid
  unfold entryRowT entryRowV
  refine entryRowWith_congr fun st spP nm lps tyS valS => ?_
  unfold valueRowT valueRowV thmRowT thmRowV
  rw [valueRowOkV_cap]

theorem entryRowV_snd (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) (cfg : Cfg) (st : SwSt) (e : KDecl)
    (eid : Array Nat) : (entryRowV capOf cfg st e eid).2.1 = (entryRowS cfg st e eid).2.1 := by
  unfold entryRowV entryRowS
  refine entryRowWith_snd fun st spP nm lps tyS valS => ?_
  unfold valueRowV valueRowS
  split
  · exact thmRowV_snd ..
  · rfl

theorem valueRowV_of_not_thm {capV : Nat} {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name}
    {lps : List Name} {tyS valS : Nat} (h : ∀ tv, e.decl ≠ .thmDecl tv) :
    valueRowV capV cfg st e spP nm lps tyS valS = valueRow cfg st e spP nm lps tyS valS := by
  unfold valueRowV
  split
  · rename_i tv htv; exact absurd htv (h tv)
  · rfl

theorem entryRowV_eq_or (capV : Nat) (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) :
    entryRowWith (valueRowV capV) cfg st e eid = entryRow cfg st e eid ∨
      (coreLikeB cfg.base e.decl = false ∧ ∃ nm lps tyS valS tv, valParts e eid = some (nm, lps, tyS, valS) ∧
        e.decl = .thmDecl tv) := by
  by_cases hT : ∃ tv, e.decl = .thmDecl tv
  · obtain ⟨tv, hthm⟩ := hT
    cases hc : coreLikeB cfg.base e.decl
    · cases hvp : valParts e eid with
      | some p =>
        obtain ⟨nm, lps, tyS, valS⟩ := p
        exact Or.inr ⟨rfl, nm, lps, tyS, valS, tv, rfl, hthm⟩
      | none =>
        left
        unfold entryRowWith entryRow
        simp only [hc, hvp]
        rfl
    · left
      unfold entryRowWith entryRow
      simp only [hc]
      rfl
  · left
    rw [← entryRowWith_valueRow]
    exact entryRowWith_congr fun _ _ _ _ _ _ => valueRowV_of_not_thm fun tv h => hT ⟨tv, h⟩

theorem entryRowV_value (capV : Nat) (cfg : Cfg) (st0 : SwSt) (e : KDecl) (eid : Array Nat) {nm : Name}
    {lps : List Name} {tyS valS : Nat} {tv : TheoremVal} (hcore : coreLikeB cfg.base e.decl = false)
    (hvp : valParts e eid = some (nm, lps, tyS, valS)) (hthm : e.decl = .thmDecl tv) :
    (entryRowWith (valueRowV capV) cfg st0 e eid).1 = ((templRow (preRow st0 e) e eid).1 &&
      ((litRow cfg (pre3 st0 e eid) e eid).1 &&
      ((valueRowOkV cfg capV (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).1 &&
       (thmRowS cfg (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).1))) ∧
    (entryRowWith (valueRowV capV) cfg st0 e eid).2.1 =
      (thmRowS cfg (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).2.1 := by
  have hT : ∀ st, valueRowV capV cfg st e st0.sp nm lps tyS valS = thmRowV cfg capV st e st0.sp nm lps tyS valS :=
    fun st => by unfold valueRowV; simp only [hthm]
  have h1 : (entryRowWith (valueRowV capV) cfg st0 e eid).1 = ((templRow (preRow st0 e) e eid).1 &&
      ((litRow cfg (pre3 st0 e eid) e eid).1 &&
      (valueRowV capV cfg (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).1)) ∧
      (entryRowWith (valueRowV capV) cfg st0 e eid).2.1 =
        (valueRowV capV cfg (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).2.1 := by
    unfold entryRowWith
    simp only [hcore, hvp]
    exact ⟨rfl, rfl⟩
  rw [hT, thmRowV_fst, thmRowV_snd] at h1
  exact h1

theorem entryRowWith_templ {vr : ValueRowFn} {cfg : Cfg} {st : SwSt} {e : KDecl} {eid : Array Nat}
    (h : (entryRowWith vr cfg st e eid).1 = true) : (templRow (preRow st e) e eid).1 = true := by
  revert h
  unfold entryRowWith
  intro h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-! ## The value run's cap -/

theorem _root_.Sgcheck.U.TCh.withCap {tcx tcx' : TCx} (hcx : TrKt tcx' = TrKt tcx) {tc : Array (Nat × Nat × Nat)} {src : SStore}
    {t c : Nat} {Γk : List Expr} {Γ : List VExpr} (h : TCh tcx tc src t c Γk Γ) : TCh tcx' tc src t c Γk Γ := by
  induction h with
  | zero => exact .zero
  | succ h1 h2 h3 h4 _ hTr ih => exact .succ h1 h2 h3 h4 ih (hcx ▸ hTr)

theorem _root_.Sgcheck.U.TrP.withCap {tcx : TCx} {c : Nat} {e : Expr} {img : VExpr} (h : TrP tcx e img) : TrP (tcx.withCap c) e img := by
  induction h with
  | bvar => exact .bvar
  | leaf h => exact .leaf h
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2

theorem _root_.Sgcheck.U.TOK.withCap {env : VEnv} {tcx : TCx} {ts : TSt} (c : Nat) (h : TOK env tcx ts) : TOK env (tcx.withCap c) ts where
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
      tyRunK e.decl (st.tcxV cfg lps) tyS st.ts = (.ok tyI, ts1) ∧
      valRun ((st.tcxV cfg lps).withCap capV) valS tyI ts1 = (.ok vi, ts2) := by
  revert h
  unfold valueRowOkV
  simp only []
  rcases htyK : tyRunK e.decl (st.tcxV cfg lps) tyS st.ts with ⟨tyR, ts1⟩
  cases tyR with
  | error m => simp
  | ok tyI =>
    simp only []
    rcases hv : valRun ((st.tcxV cfg lps).withCap capV) valS tyI ts1 with ⟨valR, ts2⟩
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
      tyRunK e.decl (st.tcxV cfg lps) tyS st.ts = (.ok tyI, ts1) ∧
      dropScratch cfg ts1 st.ts.u.s.size #[tyI] = some (rs', ts3) ∧
      (thmRowS cfg st e spP nm lps tyS valS).2.1 = valueCommitT cfg st e nm lps ts3 rs'[0]! (thmThunk st.ts.src.nodes valS) := by
  revert h
  unfold thmRowS tyRunWithMark
  simp only []
  rcases tyRunK e.decl (st.tcxV cfg lps) tyS st.ts with ⟨tyR, ts1⟩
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
    (hinv : SwInv cfg st env) (hM : MetaK env) (hI : ProjInj env (st.cx cfg))
    (hlook : st.ix.look = defValOf E) (hkv : st.ix.kv = recViewG (coreAt cfg.base) E rec) (hrs : st.rs = rec)
    (hN : st.natIn = true → NatRec rec) (hsp : spP.Inv E) (hv : valTV e.decl = some (ty, val))
    (hsrc : st.ts.src.tm tyS = ty ∧ st.ts.src.tm valS = val) (hts : tyS < st.ts.src.size) (hvs : valS < st.ts.src.size)
    (hsb : cfg.srcBase ≤ st.ts.src.size) (hLk : LookClosed (defValOf E))
    (hrow : (valueRowOkV cfg capV st e spP nm lps tyS valS).1 = true)
    (hrowS : (thmRowS cfg st e spP nm lps tyS valS).1 = true) :
    ∃ ci : VDefVal, DefImage (defValOf E) (recViewG (coreAt cfg.base) E rec) env rec nm lps ty val ci ∧ DefWF env ci ∧
      stagesK E e.decl = true ∧ IsLitNameG nm = false ∧ isLitVB nm = false ∧
      ∃ env', env.addConst ci.name ci.toVConstant = some env' ∧
        ∃ (ts3 : TSt) (rs' : Array Nat), (SwInv cfg (valueTables cfg st e nm lps ts3 rs'[0]!
          (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none))
          (addDq env' ((match e.decl with | .defnDecl _ => some rs'[1]! | _ => none : Option Nat).map fun _ => ci.toDefEq)) ∧
          StPre st.ts.u (valueTables cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).ts.u ∧
          (valueTables cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).ts.src = ts3.src ∧
          (∃ S2, SStore.Ext st.ts.src S2 ∧ SStore.Ext ts3.src S2 ∧ ts3.src.size = cfg.srcBase)) ∧
        (thmRowS cfg st e spP nm lps tyS valS).2.1 =
          valueCommit cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none) := by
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
  have hT : TOK env { st.tcxV cfg lps with genv := env } (fresh st.ts) :=
    tok_fresh hinv.cx hinv.su hinv.src hinv.le fun h =>
      ⟨by show LookClosed st.ix.look; rw [hlook]; exact hLk,
       by show IotaClosed st.ix.kv; rw [hkv]; exact iotaClosed_of_recs fun r hr => st.rclOK h r (hrs ▸ hr),
       siteClosed_of_recs (st.rclOK h)⟩
  have hN' : ({ st.tcxV cfg lps with genv := env } : TCx).natRec = true → NatRec ({ st.tcxV cfg lps with genv := env } : TCx).recs := by
    intro h; show NatRec st.rs; rw [hrs]; exact hN h
  have hty' : tyRun { st.tcxV cfg lps with genv := env } tyS st.ts = (.ok tyI, ts1) := by rw [tyRun_genv]; exact hty
  have hval' : valRun (TCx.withCap { st.tcxV cfg lps with genv := env } capV) valS tyI ts1 = (.ok vi, ts2) :=
    (valRun_genv ((st.tcxV cfg lps).withCap capV) env valS tyI ts1).trans hval
  obtain ⟨hT1, hE, imgT, hTrT, hjT, hwT, huT⟩ := tyRun_sound hM hI rfl hN' hT hts hty'
  have hvs1 : valS < ts1.src.size := Nat.lt_of_lt_of_le hvs hE.src.size
  obtain ⟨-, -, imgV, hTrV0, -, hwV, hHT⟩ :=
    valRun_sound (tcx := TCx.withCap { st.tcxV cfg lps with genv := env } capV) hM (fun h => hI h) rfl hN' (hT1.withCap capV) hvs1 hjT hwT huT hval'
  have hTrV : TrKt { st.tcxV cfg lps with genv := env } [] [] (st.ts.src.tm valS) imgV := by
    have e1 : ts1.src.tm valS = st.ts.src.tm valS := hE.src.tm hvs
    rwa [e1] at hTrV0
  have hTrT' : TrK st.ix.look st.ix.kv env st.rs lps lps.length [] [] ty imgT := by rw [← hsrc.1]; exact hTrT
  have hTrV' : TrK st.ix.look st.ix.kv env st.rs lps lps.length [] [] val imgV := by rw [← hsrc.2]; exact hTrV
  obtain ⟨hstg, hnG, hnV⟩ := valSpecS_sound hinv.src hsp (d := e.decl) (n := nm) (tyId := tyS) (valId := valS)
    (fun tv htv => by rw [hv] at htv; cases htv; exact hsrc) hS
  have hfresh : env.constants nm = none := absent_of_check hinv.dom (by simpa using hA) nm (by simp)
  let ci : VDefVal := { name := nm, uvars := lps.length, type := imgT, value := imgV }
  obtain ⟨env', hadd⟩ := addConst_exists (n := nm) ci.toVConstant hfresh
  refine ⟨ci, ⟨rfl, rfl, ?_, ?_⟩, hHT, hstg, hnG, hnV, env', hadd, ts3, rs', ?_, by rw [hthm]; exact hcm⟩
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
    have hTrT'' : TrK st.ix.look st.ix.kv env st.rs lps lps.length [] [] ty imgT := by rw [← hsrc.1]; exact hTrT
    have hTrV'' : TrK st.ix.look st.ix.kv env st.rs lps lps.length [] [] val imgV := by rw [← hsrc.2]; exact hTrV
    have htyT : ∀ t, (lazyTy st lps (valTerms e.decl).1).get = some t → t = ci.type := fun t ht => by
      have ht' : trF st.ix.look st.ix.kv (typeOfEnvV st.ix.kv.small st.env) st.rs lps linkFuel [] ty = some t := by
        have h2 : (lazyTy st lps ty).get = some t := by rw [hd] at ht; exact ht
        exact h2
      exact trF_sweep_eq hinv.le hTrT'' ht'
    have hvalT : ∀ x, trF st.ix.look st.ix.kv (typeOfEnvV st.ix.kv.small st.env) st.rs lps linkFuel []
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

theorem thmRow_sound {cfg : Cfg} {capV : Nat} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {nm : Name} {lps : List Name} {tyS valS : Nat} {ty val : Expr} {tv : TheoremVal} (hthm : e.decl = .thmDecl tv)
    (hinv : SwInv cfg st env) (hM : MetaK env) (hI : ProjInj env (st.cx cfg))
    (hlook : st.ix.look = defValOf E) (hkv : st.ix.kv = recViewG (coreAt cfg.base) E rec) (hrs : st.rs = rec)
    (hN : st.natIn = true → NatRec rec) (hsp : spP.Inv E) (hv : valTV e.decl = some (ty, val))
    (hsrc : st.ts.src.tm tyS = ty ∧ st.ts.src.tm valS = val) (hts : tyS < st.ts.src.size) (hvs : valS < st.ts.src.size)
    (hsb : cfg.srcBase ≤ st.ts.src.size) (hLk : LookClosed (defValOf E))
    (hrow : (valueRowOkV cfg capV st e spP nm lps tyS valS).1 = true)
    (hrowS : (thmRowS cfg st e spP nm lps tyS valS).1 = true) :
    ∃ ci : VDefVal, DefImage (defValOf E) (recViewG (coreAt cfg.base) E rec) env rec nm lps ty val ci ∧ DefWF env ci ∧
      stagesK E e.decl = true ∧ IsLitNameG nm = false ∧ isLitVB nm = false ∧
      ∃ env', env.addConst ci.name ci.toVConstant = some env' ∧
        ∃ (ts3 : TSt) (rs' : Array Nat),
          (∀ (dq : Option VDefEq), (match e.decl with | .defnDecl _ => dq = some ci.toDefEq | _ => True) →
            MetaK (addDq env' dq) →
            ProjInj (addDq env' dq) ((valueTables cfg st e nm lps ts3 rs'[0]!
              (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).cx cfg) →
            SwInv cfg (thmRowS cfg st e spP nm lps tyS valS).2.1 (addDq env' dq)) ∧
          (thmRowS cfg st e spP nm lps tyS valS).2.1 =
            valueCommit cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none) ∧
          StPre st.ts.u (thmRowS cfg st e spP nm lps tyS valS).2.1.ts.u ∧
          (thmRowS cfg st e spP nm lps tyS valS).2.1.ts.src = ts3.src ∧
          (∃ S2, SStore.Ext st.ts.src S2 ∧ SStore.Ext ts3.src S2 ∧ ts3.src.size = cfg.srcBase) := by
  obtain ⟨ci, himg, hwf, hstg, hnG, hnV, env', hadd, ts3, rs', ⟨hinv', hpre3, hsrc3, hS23⟩, hcm⟩ :=
    thmRow_pass hthm hinv hM hI hlook hkv hrs hN hsp hv hsrc hts hvs hsb hLk hrow hrowS
  refine ⟨ci, himg, hwf, hstg, hnG, hnV, env', hadd, ts3, rs', ?_, hcm, by rw [hcm]; exact hpre3, by rw [hcm]; exact hsrc3, hS23⟩
  intro dq hdq hM2 hI2
  rw [hcm]
  have hInv2 : SwInv cfg (valueTables cfg st e nm lps ts3 rs'[0]!
      (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)) (addDq env' dq) := by
    simp only [hthm, Option.map_none] at hinv' hdq ⊢
    exact SwInv.addDq hinv' dq
  exact valueCommit_inv hInv2 hM2 hI2 hM2.ordered.closed
theorem thm_entry_core {cfg : Cfg} {capV : Nat} {d : Dec} {kL : Nat} {E : List KDecl} {rec : List RBlock} {st : SwSt} {env : VEnv}
    {e : KDecl} {eid : Array Nat} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (hP : PiInjK) (hbase : cfg.base = Core.coreEnv)
    (hR : Rr cfg d E st env rec) (hA : AdmitsKT cfg.axs cfg.base E env rec) (hF : Frame kL E env)
    (hcore : coreLikeB cfg.base e.decl = false) (hvp : valParts e eid = some (nm, lps, tyS, valS))
    {tv : TheoremVal} (hthm : e.decl = .thmDecl tv)
    (hEid : ∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV e.decl = some (ty, val) →
      st.ts.src.tm a = ty ∧ st.ts.src.tm b = val ∧ a < st.ts.src.size ∧ b < st.ts.src.size)
    (hk0 : E.length < kL → declLits e.decl = [])
    (hrow : (entryRowWith (valueRowV capV) cfg st e eid).1 = true) :
    ∃ envL ci env', LitPhase E e.decl env envL ∧
      DefImage (defValOf E) (recViewG (coreAt cfg.base) E rec) envL rec nm lps (valTerms e.decl).1 (valTerms e.decl).2 ci ∧
      DefWF envL ci ∧ stagesK E e.decl = true ∧ IsLitNameG nm = false ∧ isLitVB nm = false ∧
      envL.addConst ci.name ci.toVConstant = some env' ∧ valSpecS st.ts.src st.sp e.decl nm tyS valS = true ∧
      (entryRowWith (valueRowV capV) cfg st e eid).2.1.litOn = (st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty)) ∧
      ∀ dq : Option VDefEq, (match e.decl with | .defnDecl _ => dq = some ci.toDefEq | _ => True) →
        AdmitsKT cfg.axs cfg.base (E ++ [e]) (addDq env' dq) rec →
        Rr cfg d (E ++ [e]) (entryRowWith (valueRowV capV) cfg st e eid).2.1 (addDq env' dq) rec := by
  obtain ⟨hv1, hv2⟩ := entryRowV_value capV cfg st e eid hcore hvp hthm
  obtain ⟨ty, val, hv, he0, he1⟩ := valParts_tv hvp
  have hBU : baseU = cfg.base := by rw [hbase]; exact Core.coreEnvOf_all
  have hc : coreAt cfg.base = fun _ => true := by rw [hbase]; exact coreAt_coreEnv
  have hbe : cfg.base ≤ env := by
    have hs := AdmitsKT.steps (hbase ▸ hbase_coreEnv) hA
    exact hs.inv.le
  obtain ⟨i3, l3, x_ix, x_ts, x_rs, x_pr, x_er, x_sp, x_li, x_on, x_nat⟩ := pre3_facts hR.inv hR.lit (fun h => natLitFacts (AdmitsKT.natIn hA (hR.rs ▸ h))) e eid
  have hsrc3 : (pre3 st e eid).ts.src = st.ts.src := by rw [x_ts]
  have hmem : ∀ y, y ∈ declLitsS st.ts.src e.decl eid ↔ y ∈ declLits e.decl :=
    declLitsS_mem hR.inv.src (fun a b ty' val' h0 h1 hv' => hEid a b ty' val' h0 h1 hv')
  have hc' : E.length < kL ∧ declLits e.decl = [] ∨ kL ≤ E.length := by
    by_cases hl : E.length < kL
    · exact Or.inl ⟨hl, hk0 hl⟩
    · exact Or.inr (Nat.le_of_not_lt hl)
  obtain ⟨envL, hL⟩ := litPhase_exists e.decl hF hc'
  have hn : NewLits (pre3 st e eid) env envL
      ((declLitsS (pre3 st e eid).ts.src e.decl eid).filter (!(pre3 st e eid).litIn.contains ·)) := by
    have h := newLits_of (st := pre3 st e eid) l3 hL (fun y => by rw [hsrc3]; exact hmem y)
    rw [hsrc3, x_li] at h ⊢
    exact h
  obtain ⟨i4, l4⟩ := litRow_sound (cfg := cfg) (st := pre3 st e eid) (e := e) (eid := eid) i3 l3 hL.2.1 hn
  obtain ⟨⟨con4, hix4⟩, hrs4, hnat4, hsp4, hproj4, hEr4, hon4, hsrc4⟩ := litRow_same cfg (pre3 st e eid) e eid
  have hCE : CheckEnvKR envL rec := Or.inl ⟨_, E, env, e.decl, by rw [hBU]; exact hA, hL.1⟩
  have hM : MetaK envL := hP.1 envL ⟨rec, hCE⟩
  have hpc : ∀ r, (((litRow cfg (pre3 st e eid) e eid).2.1).cx cfg).projs r = (st.cx cfg).projs r := fun r => by
    show ((litRow cfg (pre3 st e eid) e eid).2.1).projs[r]? = st.projs[r]?
    rw [hproj4, x_pr]
  have hI : ProjInj envL (((litRow cfg (pre3 st e eid) e eid).2.1).cx cfg) := fun {r u fns} h =>
    hP.2 envL rec hCE r.getPrefix (hR.projF r u fns (by rw [← hpc r]; exact h))
  have hrow' : (valueRowOkV cfg capV (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).1 = true := by
    rw [hv1] at hrow
    simp only [Bool.and_eq_true] at hrow
    exact hrow.2.2.1
  have hrowS' : (thmRowS cfg (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).1 = true := by
    rw [hv1] at hrow
    simp only [Bool.and_eq_true] at hrow
    exact hrow.2.2.2
  have hsrc4' : (litRow cfg (pre3 st e eid) e eid).2.1.ts.src = st.ts.src := by rw [hsrc4, hsrc3]
  obtain ⟨hty, hvl, hts, hvs⟩ := hEid tyS valS ty val he0 he1 hv
  have hsb : cfg.srcBase ≤ (litRow cfg (pre3 st e eid) e eid).2.1.ts.src.size := by
    rw [hsrc4']; exact Nat.le_of_eq hR.src.2.1.symm
  obtain ⟨ci, himg, hwf, hstg, hnG, hnV, env', hadd, ts3, rs', hinv5, hcm, hpre, hsrc5, S2, hS2a, hS2b, hS2c⟩ :=
    thmRow_sound hthm (cfg := cfg) (st := (litRow cfg (pre3 st e eid) e eid).2.1) (env := envL) (E := E) (rec := rec) (e := e)
      (spP := st.sp) (nm := nm) (lps := lps) (tyS := tyS) (valS := valS) (ty := ty) (val := val) i4 hM hI
      (by rw [hix4, x_ix]; exact hR.ix.look)
      (by rw [hix4, x_ix, hc, recViewG_open]; exact hR.ix.kv)
      (by rw [hrs4, x_rs]; exact hR.rs)
      (by rw [hnat4]; intro h; rcases x_nat h with h | h; exact hR.nat h; rw [hR.rs] at h; exact h)
      hR.sp hv (by rw [hsrc4']; exact ⟨hty, hvl⟩) (by rw [hsrc4']; exact hts) (by rw [hsrc4']; exact hvs) hsb
      (lookClosed_of_admitsKT hA) hrow' hrowS'
  have hS5 : (entryRowWith (valueRowV capV) cfg st e eid).2.1 = (thmRowS cfg (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).2.1 := hv2
  obtain ⟨_, _, _, _, hokS, -⟩ := valueRowOkV_pass_cases hrow'
  rw [hsrc4'] at hokS
  obtain ⟨k_rs, k_nat, k_sp, k_pr, k_on, k_er, c5, k_ix⟩ := valueCommit_keep' hcm
  have hnl := NotRoot.ne (x := nm) ⟨hnG, hnV⟩
  have hadd' : envL.addConst nm ci.toVConstant = some env' := by rw [← himg.1]; exact hadd
  refine ⟨envL, ci, env', hL, ?_, hwf, hstg, hnG, hnV, hadd, hokS, ?_, fun dq hdq hA2 => ?_⟩
  · rw [valTerms_of_valTV hv]; exact himg
  · rw [hS5, k_on, hon4, x_on]
  · have hCE2 : CheckEnvKR (addDq env' dq) rec := Or.inl ⟨_, E ++ [e], addDq env' dq, .quotDecl, by rw [hBU]; exact hA2, litsPre_of_nil rfl⟩
    have hM2 : MetaK (addDq env' dq) := hP.1 (addDq env' dq) ⟨rec, hCE2⟩
    have hpr2 : ∀ r, ((valueTables cfg (litRow cfg (pre3 st e eid) e eid).2.1 e nm lps ts3 rs'[0]!
        (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).cx cfg).projs r = (st.cx cfg).projs r := fun r => by
      obtain ⟨_, _, _, hvt, -⟩ := valueTables_eq cfg (litRow cfg (pre3 st e eid) e eid).2.1 e nm lps ts3 rs'[0]!
        (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)
      rw [hvt]
      show ((litRow cfg (pre3 st e eid) e eid).2.1).projs[r]? = st.projs[r]?
      rw [hproj4, x_pr]
    have hI2 : ProjInj (addDq env' dq) ((valueTables cfg (litRow cfg (pre3 st e eid) e eid).2.1 e nm lps ts3 rs'[0]!
        (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).cx cfg) := fun {r u fns} h =>
      hP.2 (addDq env' dq) rec hCE2 r.getPrefix (hR.projF r u fns (by rw [← hpr2 r]; exact h))
    rw [hS5]
    refine ⟨hinv5 dq hdq hM2 hI2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact SwLit.value' _ hcm l4 hnl hadd' hpre
    · rw [k_ix, hix4, x_ix, Ix.addE_setCon]; exact (hR.ix.addE e).setCon c5
    · rw [k_sp, hsp4, x_sp]; exact hR.sp.add e
    · rw [k_rs, hrs4, x_rs]; exact hR.rs
    · rw [k_nat, hnat4]; intro h; rcases x_nat h with h | h; exact hR.nat h; rw [hR.rs] at h; exact h
    · rw [k_er, hEr4, x_er, hR.erev, List.filter_append]
      have hni : isInductK e = false := by
        rcases hd : e.decl with _ | _ | _ | _ | _ | _ | _ <;> simp [valTV, hd] at hv <;> simp [isInductK, hd]
      simp [hni]
    · rw [hsrc5]
      have h1 : SStore.Ext (srcOf d) S2 := hR.src.1.trans (by rw [← hsrc4']; exact hS2a)
      have h2 : ts3.src.size = (srcOf d).size := by rw [hS2c]; exact hR.src.2.2
      exact ⟨ext_prefix h1 hS2b h2, hS2c, hR.src.2.2⟩
    · intro r u fns h
      have h' : (st.cx cfg).projs r = some (u, fns) := by
        have : ((thmRowS cfg (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).2.1.cx cfg).projs r =
            (st.cx cfg).projs r := by
          show ((thmRowS cfg (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).2.1).projs[r]? = st.projs[r]?
          rw [k_pr, hproj4, x_pr]
        rw [← this]; exact h
      exact hR.projF r u fns h'
    · exact hbe.trans (hL.2.1.trans ((VEnv.addConst_le hadd).trans (le_addDq _ _)))

/-! ## The fold over a row function -/

theorem entry_templT {cfg : Cfg} {kL : Nat} {E : List KDecl} {st : SwSt} {env : VEnv} {e : KDecl} {eid : Array Nat}
    (hbase : cfg.base = Core.coreEnv) (hinv : SwInv cfg st env) (hbe : cfg.base ≤ env)
    (hon : st.litOn = true ↔ kL < E.length) (hk1 : E.length = kL → declLits e.decl ≠ [])
    (hmem : ∀ y, y ∈ declLitsS st.ts.src e.decl eid ↔ y ∈ declLits e.decl)
    (hT : (templRow (preRow st e) e eid).1 = true) (hEk : E.length = kL) : TemplCore env := by
  have hoff : st.litOn = false := by
    cases hlo : st.litOn
    · rfl
    · exfalso; have := hon.1 hlo; omega
  exact templ_first hinv (hbase ▸ hbe) hT hoff ((litsEmpty_false_iff hmem).2 (hk1 hEk))

abbrev RowFn := Cfg → SwSt → KDecl → Array Nat → Bool × SwSt × Tr

def stAtR (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : Nat → SwSt
  | 0 => st0
  | k + 1 => match log[k]? with
    | some x => (R cfg (stAtR R cfg log st0 k) x.1 x.2).2.1
    | none => stAtR R cfg log st0 k

def AllPassR (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : Prop :=
  ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → (R cfg (stAtR R cfg log st0 k) x.1 x.2).1 = true

def foldRowsR (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st : SwSt) : Bool × SwSt :=
  log.foldl (fun (p : Bool × SwSt) x => let r := R cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st)

def EntryLemmaR (R : RowFn) (cfg : Cfg) (d : Dec) (kL : Nat) : Prop :=
  ∀ (E : List KDecl) (rec : List RBlock) (st : SwSt) (env : VEnv) (e : KDecl) (eid : Array Nat),
    ((valTV e.decl).isSome = true → e.recs = []) →
    Rr cfg d E st env rec → AdmitsKT cfg.axs cfg.base E env rec → Frame kL E env →
    (st.litOn = true ↔ kL < E.length) → (E.length < kL → declLits e.decl = []) → (E.length = kL → declLits e.decl ≠ []) →
    (∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV e.decl = some (ty, val) →
      st.ts.src.tm a = ty ∧ st.ts.src.tm b = val ∧ a < st.ts.src.size ∧ b < st.ts.src.size) →
    (R cfg st e eid).1 = true →
    ∃ env' rec', Rr cfg d (E ++ [e]) (R cfg st e eid).2.1 env' rec' ∧
      ((R cfg st e eid).2.1.litOn = true ↔ kL < (E ++ [e]).length) ∧
      ((E.length + 1 = kL → TemplCore env') → AdmitsKT cfg.axs cfg.base (E ++ [e]) env' rec' ∧ Frame kL (E ++ [e]) env')

theorem fold_admitsR (R : RowFn) {cfg : Cfg} {d : Dec} {kL : Nat} {log : List (KDecl × Array Nat)} {st0 : SwSt}
    (hbase : cfg.base = Core.coreEnv) (hlit0 : LitInvK cfg.base)
    (h0 : Rr cfg d [] st0 cfg.base []) (hon0 : st0.litOn = true ↔ kL < 0)
    (hk0 : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → k < kL → declLits x.1.decl = [])
    (hk1 : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → k = kL → declLits x.1.decl ≠ [])
    (hEidS : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → ∀ S : SStore, SStore.Ext (srcOf d) S →
      ∀ a b ty val, x.2[0]? = some a → x.2[1]? = some b → valTV x.1.decl = some (ty, val) →
        S.tm a = ty ∧ S.tm b = val ∧ a < S.size ∧ b < S.size)
    (hlogQ : ∀ (k : Nat) (x : KDecl × Array Nat), log[k]? = some x → (valTV x.1.decl).isSome = true → x.1.recs = [])
    (hkn : log.length ≠ kL) (hok : ∀ st e eid, (R cfg st e eid).1 = true → (templRow (preRow st e) e eid).1 = true)
    (hentry : EntryLemmaR R cfg d kL) (hall : AllPassR R cfg log st0) :
    ∃ env rec, AdmitsKT cfg.axs cfg.base (log.map Prod.fst) env rec := by
  have key : ∀ k, k ≤ log.length → ∃ env rec, Rr cfg d ((log.map Prod.fst).take k) (stAtR R cfg log st0 k) env rec ∧
      ((stAtR R cfg log st0 k).litOn = true ↔ kL < k) ∧
      ((k = kL → TemplCore env) → AdmitsKT cfg.axs cfg.base ((log.map Prod.fst).take k) env rec ∧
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
      have hQ' : AdmitsKT cfg.axs cfg.base ((log.map Prod.fst).take k) env rec ∧ Frame kL ((log.map Prod.fst).take k) env :=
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

theorem foldRowsR_take (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : ∀ k, k ≤ log.length →
    (((log.take k).foldl (fun (p : Bool × SwSt) x => let r := R cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st0)).2 =
      stAtR R cfg log st0 k) ∧
    (((log.take k).foldl (fun (p : Bool × SwSt) x => let r := R cfg p.2 x.1 x.2; (p.1 && r.1, r.2.1)) (true, st0)).1 = true →
      ∀ j (x : KDecl × Array Nat), j < k → log[j]? = some x → (R cfg (stAtR R cfg log st0 j) x.1 x.2).1 = true) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, fun _ j x hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, log[k]? = some x := ⟨log[k], List.getElem?_eq_getElem (by omega)⟩
    have ht : log.take (k + 1) = log.take k ++ [x] := by
      rw [List.take_add_one, hx]; rfl
    rw [ht, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, fun hall j y hj hy => ?_⟩
    · simp only [stAtR, hx, ih1]
    · simp only [Bool.and_eq_true] at hall
      by_cases hjk : j < k
      · exact ih2 hall.1 j y hjk hy
      · have : j = k := by omega
        subst this
        rw [hx] at hy; cases hy
        rw [← ih1]; exact hall.2

theorem foldRowsR_pass (R : RowFn) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt)
    (h : (foldRowsR R cfg log st0).1 = true) : AllPassR R cfg log st0 := by
  have := (foldRowsR_take R cfg log st0 log.length (Nat.le_refl _)).2
  rw [List.take_length] at this
  intro k x hx
  exact this h k x (List.getElem?_eq_some_iff.1 hx).1 hx

theorem thm_entry {cfg : Cfg} {capV : Nat} {d : Dec} {kL : Nat} {E : List KDecl} {rec : List RBlock} {st : SwSt} {env : VEnv}
    {e : KDecl} {eid : Array Nat} {nm : Name} {lps : List Name} {tyS valS : Nat} {tv : TheoremVal}
    (hP : PiInjK) (hbase : cfg.base = Core.coreEnv)
    (hR : Rr cfg d E st env rec) (hA : AdmitsKT cfg.axs cfg.base E env rec) (hF : Frame kL E env)
    (hcore : coreLikeB cfg.base e.decl = false) (hvp : valParts e eid = some (nm, lps, tyS, valS))
    (hthm : e.decl = .thmDecl tv) (hrecs : e.recs = [])
    (hEid : ∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV e.decl = some (ty, val) →
      st.ts.src.tm a = ty ∧ st.ts.src.tm b = val ∧ a < st.ts.src.size ∧ b < st.ts.src.size)
    (hon : st.litOn = true ↔ kL < E.length)
    (hk0 : E.length < kL → declLits e.decl = []) (hk1 : E.length = kL → declLits e.decl ≠ [])
    (hrow : (entryRowWith (valueRowV capV) cfg st e eid).1 = true) :
    ∃ env' rec', Rr cfg d (E ++ [e]) (entryRowWith (valueRowV capV) cfg st e eid).2.1 env' rec' ∧
      ((entryRowWith (valueRowV capV) cfg st e eid).2.1.litOn = true ↔ kL < (E ++ [e]).length) ∧
      ((E.length + 1 = kL → TemplCore env') → AdmitsKT cfg.axs cfg.base (E ++ [e]) env' rec' ∧ Frame kL (E ++ [e]) env') := by
  obtain ⟨hv1, -⟩ := entryRowV_value capV cfg st e eid hcore hvp hthm
  have hmem : ∀ y, y ∈ declLitsS st.ts.src e.decl eid ↔ y ∈ declLits e.decl :=
    declLitsS_mem hR.inv.src (fun a b ty' val' h0 h1 hv' => hEid a b ty' val' h0 h1 hv')
  have hT : (templRow (preRow st e) e eid).1 = true := by
    have h := hrow
    rw [hv1] at h; simp only [Bool.and_eq_true] at h; exact h.1
  have hlitiff := lit_on_iff (eid := eid) hon hk0 hk1 hmem
  obtain ⟨envL, ci, env', hL, himg, hwf, hstg, hnG, hnV, hadd, -, hon', hRr⟩ :=
    thm_entry_core hP hbase hR hA hF hcore hvp hthm hEid hk0 hrow
  have hlon : (templRow (preRow st e) e eid).2.1.litOn = true ↔ kL < E.length + 1 := hlitiff
  have hlit : ∀ n, n ∈ declNamesK e → E.length < kL ∧ declLits e.decl = [] ∨ kL ≤ E.length ∧ templFreeB n = true := by
    intro n hn
    by_cases hl : E.length < kL
    · exact Or.inl ⟨hl, hk0 hl⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have := templRow_free hT (hlon.2 (by omega))
      exact List.all_eq_true.1 this n hn
  obtain ⟨dl, recs⟩ := e
  dsimp only at hrecs hthm
  subst hrecs; subst hthm
  obtain ⟨hnm, hlps⟩ := valParts_thm hvp
  subst hnm; subst hlps
  have hQ := lit_close_val_Q (dq := some ci.toDefEq) hF hadd
    ((hlit tv.name (by simp [declNamesK])).imp id (fun ⟨h, h'⟩ => ⟨h, himg.1 ▸ h'⟩))
  have hA2 := AdmitsKT.thm hA himg hwf hadd hstg hL.1 hnG hQ
  refine ⟨addDq env' (some ci.toDefEq), rec, hRr (some ci.toDefEq) trivial hA2, ?_, fun hTk => ?_⟩
  · rw [hon', List.length_append]; simpa using hlitiff
  · exact thm_step hA hF hL himg hwf hadd himg.1 hstg hnG hnV (hlit tv.name (by simp [declNamesK])) hTk

theorem entryLemmaV (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {cfg : Cfg} {d : Dec} {kL : Nat} (hP : PiInjK)
    (hbase : cfg.base = Core.coreEnv) (hE : EntryLemma cfg d kL) : EntryLemmaR (entryRowV capOf) cfg d kL := by
  intro E rec st env e eid hrecs hR hA hF hon hk0 hk1 hEid hrow
  unfold entryRowV at hrow ⊢
  rcases entryRowV_eq_or (capOf cfg st e eid) cfg st e eid with heq | ⟨hcore, nm, lps, tyS, valS, tv, hvp, hthm⟩
  · rw [heq] at hrow ⊢
    exact hE E rec st env e eid trivial hrecs hR hA hF hon hk0 hk1 hEid hrow
  · have hv : (valTV e.decl).isSome = true := by rw [hthm]; rfl
    exact thm_entry hP hbase hR hA hF hcore hvp hthm (hrecs hv) hEid hon hk0 hk1 hrow

theorem usweep_sound_piV (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {d : Dec} {cap : Nat}
    {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hP : PiInjK) {axs : List Name} (hinit : initSt d cap memoR zI axs = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : DecInv d)
    (hall : AllPassR (entryRowV capOf) cfg (claimLog d) st0) :
    ∃ env rec, AdmitsKT cfg.axs cfg.base ((claimLog d).map Prod.fst) env rec := by
  have hbase := initSt_base hinit
  obtain ⟨hk0, hk1, hkn⟩ := kLg_spec (claimLog d)
  refine fold_admitsR (entryRowV capOf) (d := d) (kL := kLg ((claimLog d).map Prod.fst)) hbase ?_ (initSt_Rr hinit (srcOf_inv hI))
    (by simp [initSt_litOn hinit]) hk0 hk1 (fun k x hx S hS => eidFacts hE hI (claimLog_idx hx) S hS) (hrecs_of_eid hE)
    hkn (fun _ _ _ h => entryRowWith_templ h)
    (entryLemmaV capOf hP hbase (entryLemma_of_kinds hP hbase (core_entry hP hbase) (plain_entry hP hbase)
      (nested_entry hP hbase))) hall
  rw [hbase, ← Core.coreEnvOf_all]; exact litInvK_coreEnvOf _

theorem Rr_freeSrc {cfg : Cfg} {d : Dec} {E : List KDecl} {st : SwSt} {env : VEnv} {rec : List RBlock}
    (h : Rr cfg d E st env rec) (mask : ByteArray) : Rr cfg d E (st.freeSrc mask) env rec where
  inv := ⟨h.inv.cx, h.inv.su, SStore.free_inv h.inv.src 0 mask, h.inv.envEq, h.inv.le, h.inv.dom, h.inv.dfs, h.inv.rul,
    h.inv.eta, h.inv.dfsKeys, h.inv.famsOK, h.inv.etaKeys⟩
  lit := ⟨h.lit.mirror, h.lit.ty, h.lit.eq, h.lit.pend, h.lit.strTP, h.lit.lzNone, h.lit.dfsLit⟩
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
    (hP : PiInjK) {axs : List Name} (hinit : initSt d cap memoR zI axs = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : DecInv d)
    (mask : ByteArray) (hall : AllPassR (entryRowV capOf) cfg (claimLog d) (st0.freeSrc mask)) :
    ∃ env rec, AdmitsKT cfg.axs cfg.base ((claimLog d).map Prod.fst) env rec := by
  have hbase := initSt_base hinit
  obtain ⟨hk0, hk1, hkn⟩ := kLg_spec (claimLog d)
  refine fold_admitsR (entryRowV capOf) (d := d) (kL := kLg ((claimLog d).map Prod.fst)) hbase ?_
    (Rr_freeSrc (initSt_Rr hinit (srcOf_inv hI)) mask)
    (by simp [SwSt.freeSrc, initSt_litOn hinit]) hk0 hk1 (fun k x hx S hS => eidFacts hE hI (claimLog_idx hx) S hS) (hrecs_of_eid hE)
    hkn (fun _ _ _ h => entryRowWith_templ h)
    (entryLemmaV capOf hP hbase (entryLemma_of_kinds hP hbase (core_entry hP hbase) (plain_entry hP hbase)
      (nested_entry hP hbase))) hall
  rw [hbase, ← Core.coreEnvOf_all]; exact litInvK_coreEnvOf _

theorem usweep_sound_piT {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit} {cfg : Cfg} {st0 : SwSt}
    (hP : PiInjK) {axs : List Name} (hinit : initSt d cap memoR zI axs = .ok (cfg, st0)) (hE : Sgcheck.EidInv d) (hI : DecInv d)
    (hall : AllPassR entryRowT cfg (claimLog d) st0) :
    ∃ env rec, AdmitsKT cfg.axs cfg.base ((claimLog d).map Prod.fst) env rec :=
  usweep_sound_piV _ hP hinit hE hI (entryRowT_eq_V ▸ hall)

theorem stAtR_V (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) (cfg : Cfg) (log : List (KDecl × Array Nat))
    (st0 : SwSt) (k : Nat) : stAtR (entryRowV capOf) cfg log st0 k = stAtR entryRowT cfg log st0 k := by
  induction k with
  | zero => simp only [stAtR]
  | succ k ih =>
    cases hx : log[k]? with
    | none => simp only [stAtR, hx, ih]
    | some x => simp only [stAtR, hx, ih, entryRowV_snd, entryRowS_snd]

/-! ## The chunked run computes `entryRowT`'s fold -/

theorem spine_stAtR (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt) : ∀ k, k ≤ log.length →
    (log.take k).foldl (fun st x => (entryRowS cfg st x.1 x.2).2.1) st0 = stAtR entryRowT cfg log st0 k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    obtain ⟨x, hx⟩ : ∃ x, log[k]? = some x := ⟨log[k], List.getElem?_eq_getElem (by omega)⟩
    rw [List.take_add_one, hx, List.foldl_append, ih (by omega)]
    simp only [Option.toList, List.foldl_cons, List.foldl_nil, stAtR, hx, entryRowS_snd]

theorem chunkRows_spec (cfg : Cfg) (xs : Array (KDecl × Array Nat)) (st0 : SwSt) : ∀ n k (out : Array RowOut),
    k + n ≤ xs.size →
    (chunkRows cfg xs k n (stAtR entryRowT cfg xs.toList st0 k) out).size = out.size + n ∧
    (∀ i, i < out.size → (chunkRows cfg xs k n (stAtR entryRowT cfg xs.toList st0 k) out)[i]? = out[i]?) ∧
    ∀ i x, i < n → xs.toList[k + i]? = some x →
      ((chunkRows cfg xs k n (stAtR entryRowT cfg xs.toList st0 k) out)[out.size + i]?).map (·.ok) =
        some (entryRowT cfg (stAtR entryRowT cfg xs.toList st0 (k + i)) x.1 x.2).1 := by
  intro n
  induction n with
  | zero => intro k out _; exact ⟨rfl, fun _ _ => rfl, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro k out hk
    obtain ⟨x, hx⟩ : ∃ x, xs[k]? = some x := ⟨xs[k], Array.getElem?_eq_getElem (by omega)⟩
    have hxl : xs.toList[k]? = some x := by simpa using hx
    obtain ⟨e, eid⟩ := x
    have hst : (entryRowT cfg (stAtR entryRowT cfg xs.toList st0 k) e eid).2.1 = stAtR entryRowT cfg xs.toList st0 (k + 1) := by
      simp only [stAtR, hxl]
    unfold chunkRows
    rw [hx]
    simp only []
    rcases hr : entryRowT cfg (stAtR entryRowT cfg xs.toList st0 k) e eid with ⟨ok, st', tr⟩
    rw [hr] at hst
    dsimp only at hst ⊢
    subst hst
    obtain ⟨h1, h2, h3⟩ := ih (k + 1) (out.push { ok, tr, src? := if ok then none else some (stAtR entryRowT cfg xs.toList st0 (k + 1)).ts.src })
      (by omega)
    refine ⟨by rw [h1, Array.size_push]; omega, fun i hi => ?_, fun i y hi hy => ?_⟩
    · rw [h2 i (by rw [Array.size_push]; omega), Array.getElem?_push]
      simp [Nat.ne_of_lt hi]
    · cases i with
      | zero =>
        rw [Nat.add_zero] at hy; rw [hxl] at hy; cases hy
        simp only [Nat.add_zero]
        rw [h2 out.size (by rw [Array.size_push]; omega), Array.getElem?_push_size, hr]
        rfl
      | succ i =>
        have := h3 i y (by omega) (by rw [show k + 1 + i = k + (i + 1) by omega]; exact hy)
        rw [Array.size_push, show out.size + 1 + i = out.size + (i + 1) by omega,
          show k + 1 + i = k + (i + 1) by omega] at this
        exact this

theorem usweep_sound_finalT {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl} {zI : NT Unit}
    {cfg : Cfg} {st0 : SwSt} (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d)
    (hinit : initSt d cap memoR zI = .ok (cfg, st0)) (hall : AllPassR entryRowT cfg (claimLog d) st0) :
    ∃ env rec, AdmitsK cfg.base ((claimLog d).map Prod.fst) env rec :=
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
    (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d)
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
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT axs Core.coreEnv (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK Core.coreEnv (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f) ∧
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
  exact ⟨hK, fun V _ => ⟨specK_model V hK, fun U => specK_consistent V hK U⟩⟩

#print axioms arena_outcome_consistentV

theorem arena_outcome_consistentT {ls : List ByteArray} {d : Dec} {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d)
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
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT axs Core.coreEnv (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK Core.coreEnv (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false) :=
  arena_outcome_consistentV _ hd hinit haxs (entryRowT_eq_V ▸ hcode)

#print axioms arena_outcome_consistentT

/-! ## Suspend and recheck: stopped chunks, refolded states, rows at a second value cap -/

theorem refold_spec (cfg : Cfg) (xs : Array (KDecl × Array Nat)) (st0 : SwSt) : ∀ n k, k + n ≤ xs.size →
    refold cfg xs k n (stAtR entryRowT cfg xs.toList st0 k) = stAtR entryRowT cfg xs.toList st0 (k + n) := by
  intro n
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k hk
    obtain ⟨x, hx⟩ : ∃ x, xs[k]? = some x := ⟨xs[k], Array.getElem?_eq_getElem (by omega)⟩
    have hxl : xs.toList[k]? = some x := by simpa using hx
    obtain ⟨e, eid⟩ := x
    have hst : (entryRowS cfg (stAtR entryRowT cfg xs.toList st0 k) e eid).2.1 =
        stAtR entryRowT cfg xs.toList st0 (k + 1) := by
      rw [entryRowS_snd]; simp only [stAtR, hxl]
    unfold refold
    rw [hx]
    simp only []
    rw [hst, ih (k + 1) (by omega), show k + 1 + n = k + (n + 1) by omega]

theorem chunkRowsSus_eq (cfg : Cfg) (xs : Array (KDecl × Array Nat)) : ∀ n k (st : SwSt) (out : Array RowOut),
    ((chunkRowsSus cfg xs k n st out).2 = none → (chunkRowsSus cfg xs k n st out).1 = chunkRows cfg xs k n st out) ∧
    ∀ ks, (chunkRowsSus cfg xs k n st out).2 = some ks →
      ∃ m, m < n ∧ ks = k + m ∧ (chunkRowsSus cfg xs k n st out).1 = chunkRows cfg xs k m st out := by
  intro n
  induction n with
  | zero => intro k st out; exact ⟨fun _ => rfl, fun _ h => by simp [chunkRowsSus] at h⟩
  | succ n ih =>
    intro k st out
    cases hx : xs[k]? with
    | none =>
      have h1 : chunkRowsSus cfg xs k (n + 1) st out = (out, none) := by unfold chunkRowsSus; rw [hx]
      have h2 : chunkRows cfg xs k (n + 1) st out = out := by unfold chunkRows; rw [hx]
      rw [h1, h2]; exact ⟨fun _ => rfl, fun _ h => by simp at h⟩
    | some x =>
      obtain ⟨e, eid⟩ := x
      rcases hr : entryRowT cfg st e eid with ⟨ok, st', tr⟩
      have h2 : chunkRows cfg xs k (n + 1) st out =
          chunkRows cfg xs (k + 1) n st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src }) := by
        conv => lhs; unfold chunkRows
        rw [hx]; simp only [hr]
      by_cases hc : (!ok && valueCapOut cfg.cap tr) = true
      · have h1 : chunkRowsSus cfg xs k (n + 1) st out = (out, some k) := by
          unfold chunkRowsSus; rw [hx]; simp only [hr, hc, ite_true]
        rw [h1]
        exact ⟨fun h => by simp at h, fun ks h => ⟨0, by omega, by simp at h; omega,
          by unfold chunkRows; rfl⟩⟩
      · have h1 : chunkRowsSus cfg xs k (n + 1) st out =
            chunkRowsSus cfg xs (k + 1) n st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src }) := by
          have hc' : (!ok && valueCapOut cfg.cap tr) = false := by simpa using hc
          conv => lhs; unfold chunkRowsSus
          rw [hx]; simp only [hr, hc', Bool.false_eq_true, ite_false]
        obtain ⟨ihA, ihB⟩ := ih (k + 1) st' (out.push { ok, tr, src? := if ok then none else some st'.ts.src })
        rw [h1, h2]
        refine ⟨ihA, fun ks h => ?_⟩
        obtain ⟨m, hm, hks, he⟩ := ihB ks h
        refine ⟨m + 1, by omega, by omega, ?_⟩
        rw [he]
        conv => rhs; unfold chunkRows
        rw [hx]; simp only [hr]

theorem chunkRowsSus_congr (cfg : Cfg) (xs ys : Array (KDecl × Array Nat)) : ∀ n k (st : SwSt) (out : Array RowOut),
    (∀ i, k ≤ i → i < k + n → xs[i]? = ys[i]?) → chunkRowsSus cfg xs k n st out = chunkRowsSus cfg ys k n st out := by
  intro n
  induction n with
  | zero => intro k st out _; rfl
  | succ n ih =>
    intro k st out h
    have hk : xs[k]? = ys[k]? := h k (Nat.le_refl _) (by omega)
    have ih' : ∀ st out, chunkRowsSus cfg xs (k + 1) n st out = chunkRowsSus cfg ys (k + 1) n st out :=
      fun st out => ih (k + 1) st out fun i h1 h2 => h i (by omega) (by omega)
    unfold chunkRowsSus
    rw [hk]
    simp only [ih']

theorem refold_congr (cfg : Cfg) (xs ys : Array (KDecl × Array Nat)) : ∀ n k (st : SwSt),
    (∀ i, k ≤ i → i < k + n → xs[i]? = ys[i]?) → refold cfg xs k n st = refold cfg ys k n st := by
  intro n
  induction n with
  | zero => intro k st _; rfl
  | succ n ih =>
    intro k st h
    have hk : xs[k]? = ys[k]? := h k (Nat.le_refl _) (by omega)
    have ih' : ∀ st, refold cfg xs (k + 1) n st = refold cfg ys (k + 1) n st :=
      fun st => ih (k + 1) st fun i h1 h2 => h i (by omega) (by omega)
    unfold refold
    rw [hk]
    simp only [ih']

/-- A theorem's value cap: `c.cap` where `entryRowT` passes, else `capY`. -/
def capMix (capY : Nat) (c : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat) : Nat :=
  if (entryRowT c st e eid).1 then c.cap else capY

theorem entryRowV_capMix (capY : Nat) (cfg : Cfg) (st : SwSt) (e : KDecl) (eid : Array Nat)
    (h : (entryRowT cfg st e eid).1 = true ∨ (entryRowV (fun _ _ _ _ => capY) cfg st e eid).1 = true) :
    (entryRowV (capMix capY) cfg st e eid).1 = true := by
  unfold entryRowV
  by_cases ht : (entryRowT cfg st e eid).1 = true
  · have hc : capMix capY cfg st e eid = cfg.cap := ite_eq_left ht
    rw [hc]
    rw [entryRowT_eq_V] at ht
    exact ht
  · have hc : capMix capY cfg st e eid = capY := ite_eq_right ht
    rw [hc]
    exact h.resolve_left ht

theorem allPass_capMix (capY : Nat) (cfg : Cfg) (log : List (KDecl × Array Nat)) (st0 : SwSt)
    (h : ∀ k x, log[k]? = some x → (entryRowT cfg (stAtR entryRowT cfg log st0 k) x.1 x.2).1 = true ∨
      (entryRowV (fun _ _ _ _ => capY) cfg (stAtR entryRowT cfg log st0 k) x.1 x.2).1 = true) :
    AllPassR (entryRowV (capMix capY)) cfg log st0 := by
  intro k x hx
  rw [stAtR_V]
  exact entryRowV_capMix capY _ _ _ _ (h k x hx)

theorem arena_outcome_consistentA (capOf : Cfg → SwSt → KDecl → Array Nat → Nat) {ls : List ByteArray} {d : Dec}
    {cap : Nat} {memoR : IO.Ref Search.MemoTbl}
    {zI : NT Unit} {cfg : Cfg} {st0 : SwSt} {mode : RunMode} {limit : Option Nat} {policyRc linkRc : UInt32}
    {checkedCount : Nat} {decline? : Option DeclineReason} {reject? : Option RejectReason}
    (hd : ls.foldlM Sgcheck.decodeLine {} = .ok d)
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
    ∃ (env : VEnv) (rec : List RBlock), AdmitsKT axs Core.coreEnv (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
      (axs = [] → AdmitsK Core.coreEnv (keepCoreAxioms (realizeAxioms d).out.toList) env rec ∧
        ∀ (V : Type u) [SetTheory V],
          (∃ (M : CInterp V) (MJf : RBlock → CInterp V) (envJf envJ₁f : RBlock → VEnv),
            IsModel M env ∧ RecInv M env rec MJf envJf envJ₁f) ∧
          ∀ U, ¬ ∃ e, env.HasType U [] e VExpr.false) := by
  obtain ⟨hh, hlim, hcnt, -, -⟩ := mkSweepOutcome_code_zero hcode
  rw [runLog_eq_claimLog] at hcnt
  have hR := realizeAxioms_inv (decodeLines_inv DecInv.empty hd) (decodeLines_eid EidInv.empty hd)
  obtain ⟨env, rec, hA⟩ := usweep_sound_piF capOf (Walk.piInjK_of_walk Walk.owed) hinit hR.eid hR.dec mask hall
  rw [claimLog_fst hR.eid.sz, initSt_base hinit, initSt_axs hinit] at hA
  refine ⟨hR.hdr ▸ hh, hlim, hcnt, hR.size, hR.rel, fun x hx => assumed_of_log hR (haxs ▸ hx), env, rec,
    hA,
    fun h0 => ?_⟩
  subst h0
  have hK := hA.toAdmitsK
  exact ⟨hK, fun V _ => ⟨specK_model V hK, fun U => specK_consistent V hK U⟩⟩

#print axioms refold_spec
#print axioms chunkRowsSus_eq
#print axioms allPass_capMix
#print axioms arena_outcome_consistentA
#print axioms usweep_sound_piF
#print axioms Rr_freeSrc
#print axioms chunkRowsSus_congr
#print axioms refold_congr

end Sgcheck.U.Sweep
