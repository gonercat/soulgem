module

public import Sgcheck.U.SweepRowsInv
public import Sgcheck.U.SweepRow
public import Sgcheck.U.SweepMonoWF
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
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The core row against the chain -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem _root_.Sgcheck.U.EnvLE.cle {a b : VEnv} (h : EnvLE a b) : Soulgem.Checks.CLe a b := fun _ _ hc => h.cons hc

theorem _root_.Sgcheck.U.EnvLE.tyLE {a b : VEnv} (h : EnvLE a b) (sm : Name → Bool) :
    TyLE (typeOfEnvV sm a) (typeOfEnvV sm b) := ⟨fun c => h.ty sm c, fun s => h.typeOf_lit sm s⟩

theorem trStated_genv (ts : TSt) (sb : Nat) (tcx : TCx) (g : VEnv) (e : Expr) :
    trStated kp ts sb { tcx with genv := g } e = trStated kp ts sb tcx e := by
  unfold trStated
  simp only [TM.tr_genv]

theorem ext_prefix_le {a b s : SStore} (hab : SStore.Ext a s) (hbs : SStore.Ext b s) (hle : a.size ≤ b.size) :
    SStore.Ext a b :=
  ⟨hle, fun {i} hi => by rw [← hab.nodes hi, ← hbs.nodes (Nat.lt_of_lt_of_le hi hle)],
    fun {i} hi => by rw [← hab.v hi, ← hbs.v (Nat.lt_of_lt_of_le hi hle)],
    fun {i} hi => by rw [← hab.r hi, ← hbs.r (Nat.lt_of_lt_of_le hi hle)]⟩

theorem trStated_sound {kp : Soulgem.Spec.KProfile} {env : VEnv} {tcx : TCx} (hM : MetaK env) (hI : ProjInj env tcx.u) (henv : tcx.genv = env)
    (hN : tcx.natRec = true → NatRec tcx.recs) {ts : TSt} (hT : TOK kp env tcx (fresh ts)) {sb : Nat} {e : Expr}
    (h : (trStated kp ts sb tcx e).1 = true) :
    (∃ img, TrKt kp tcx [] [] e img) ∧ ∃ ts1, TOK kp env tcx ts1 ∧ TExt (fresh ts) ts1 ∧
      (trStated kp ts sb tcx e).2 = ts1.truncSrc sb := by
  have hch0 : ∀ ts' : TSt, TCh kp tcx ts'.tc ts'.src 0 0 [] [] := fun _ => .zero
  have hm : TOk kp env tcx (do
      let id ← TM.ofE e
      let _ ← TM.tr kp tcx M.depth 0 id
      pure () : TM Unit) (fresh ts) (fun _ _ => ∃ img, TrKt kp tcx [] [] e img) := by
    refine tok_bind _ (tok_ofE hT e) ?_
    rintro id ts' hT' hE' ⟨s, rfl, hs, hext, hid, hte⟩
    intro a ts'' h2
    simp only [bind, EStateM.bind] at h2
    split at h2
    · rename_i j ts3 hr
      obtain ⟨hT3, hE3, img, hTr, -⟩ := TM.tr_sound hM hI henv hN hT' (hch0 _) hid M.depth hr
      simp only [pure, EStateM.pure] at h2
      cases h2
      exact ⟨hT3, hE3, img, by rw [hte] at hTr; exact hTr⟩
    · cases h2
  have hdef : ∀ r ts1, runTM (fresh ts) (do
      let id ← TM.ofE e
      let _ ← TM.tr kp tcx M.depth 0 id
      pure () : TM Unit) = (r, ts1) → trStated kp ts sb tcx e = (r matches .ok _, ts1.truncSrc sb) := by
    intro r ts1 hrun
    unfold trStated
    rw [hrun]
    rfl
  rcases hrun : runTM (fresh ts) (do
      let id ← TM.ofE e
      let _ ← TM.tr kp tcx M.depth 0 id
      pure () : TM Unit) with ⟨r, ts1⟩
  have hq := hdef r ts1 hrun
  rw [hq] at h ⊢
  cases r with
  | error m => simp at h
  | ok u =>
    have hr : (do
        let id ← TM.ofE e
        let _ ← TM.tr kp tcx M.depth 0 id
        pure () : TM Unit) (fresh ts) = .ok () ts1 := by
      unfold runTM at hrun
      split at hrun
      · rename_i a ts' hq
        obtain ⟨h1, h2⟩ := Prod.mk.inj hrun
        cases h2
        exact hq
      · cases hrun
    obtain ⟨hT1, hE1, img, hTr⟩ := hm () ts1 hr
    exact ⟨⟨img, hTr⟩, ts1, hT1, hE1, rfl⟩

theorem _root_.Sgcheck.U.TExt.stPre {ts ts1 : TSt} (h : TExt (fresh ts) ts1) : StPre ts.u ts1.u :=
  ⟨h.u.store.size, h.u.store.tm, h.u.zero, h.u.succ, h.u.btrue, h.u.dbl⟩

theorem StPre.trans {a b c : St} (h1 : StPre a b) (h2 : StPre b c) : StPre a c :=
  ⟨Nat.le_trans h1.size h2.size, fun i hi => (h2.tm i (Nat.lt_of_lt_of_le hi h1.size)).trans (h1.tm i hi),
    h2.zero.trans h1.zero, h2.succ.trans h1.succ, h2.btrue.trans h1.btrue, h2.dbl.trans h1.dbl⟩

theorem StPre.refl (a : St) : StPre a a := ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem addTyTS_src (ts : TSt) (cty : Std.HashMap Name (Nat × Nat)) (n : Name) (ci : VConstant) :
    (addTyTS ts cty n ci).1.src = ts.src := by
  obtain ⟨j, ts', hr⟩ := runTM_ofV ts ci.type
  have e : addTyTS ts cty n ci = (ts', cty.insert n (ci.uvars, j)) := by simp only [addTyTS, hr]
  rw [e]
  exact (runTM_u hr).2

theorem addTyAll_src (cs : List (Name × VConstant)) : ∀ (ts : TSt) (cty : Std.HashMap Name (Nat × Nat)),
    (addTyAll ts cty cs).1.src = ts.src := by
  induction cs with
  | nil => intro ts cty; rfl
  | cons c cs ih => intro ts cty; simp only [addTyAll, List.foldl_cons] at ih ⊢; rw [ih, addTyTS_src]

theorem trFold_mono (srcBase : Nat) (key tag : String) :
    ∀ (items : List (Name × TCx × Expr)) (p : Bool × TSt × Tr), (items.foldl (trStep kp srcBase key tag) p).1 = true → p.1 = true := by
  intro items
  induction items with
  | nil => intro p h; exact h
  | cons it items ih =>
    intro p h
    have := ih _ h
    simp only [trStep, Bool.and_eq_true] at this
    exact this.1

theorem trFold_sound {kp : Soulgem.Spec.KProfile} {env : VEnv} (hM : MetaK env) {sb : Nat} {key tag : String} {ts0 : TSt} :
    ∀ (items : List (Name × TCx × Expr)) (p : Bool × TSt × Tr),
    (∀ it ∈ items, ProjInj env it.2.1.u ∧ (it.2.1.natRec = true → NatRec it.2.1.recs) ∧
      CxOK env it.2.1.u ts0.u ∧ EnvLE it.2.1.env env ∧ it.2.1.cl = false) →
    SOk p.2.1.u → p.2.1.src.Inv → sb ≤ p.2.1.src.size → StPre ts0.u p.2.1.u →
    (items.foldl (trStep kp sb key tag) p).1 = true →
    (∀ it ∈ items, ∃ img, TrKt kp { it.2.1 with genv := env } [] [] it.2.2 img) ∧
    (SOk (items.foldl (trStep kp sb key tag) p).2.1.u ∧ (items.foldl (trStep kp sb key tag) p).2.1.src.Inv ∧
      sb ≤ (items.foldl (trStep kp sb key tag) p).2.1.src.size ∧ StPre ts0.u (items.foldl (trStep kp sb key tag) p).2.1.u ∧
      (SStore.Ext ts0.src p.2.1.src → p.2.1.src.size = sb →
        SStore.Ext ts0.src (items.foldl (trStep kp sb key tag) p).2.1.src ∧ (items.foldl (trStep kp sb key tag) p).2.1.src.size = sb)) := by
  intro items
  induction items with
  | nil =>
    intro p _ hso hs hsb hp _
    exact ⟨fun _ h => absurd h List.not_mem_nil, hso, hs, hsb, hp, fun h1 h2 => ⟨h1, h2⟩⟩
  | cons it items ih =>
    intro p hit hso hs hsb hp h
    obtain ⟨hI, hN, hcx, hle, hcl0⟩ := hit it (List.mem_cons_self ..)
    simp only [List.foldl_cons] at h ⊢
    have hb : (trStated kp p.2.1 sb it.2.1 it.2.2).1 = true := by
      have := trFold_mono sb key tag items _ h
      simp only [trStep, Bool.and_eq_true] at this
      exact this.2
    have hcx' : CxOK env it.2.1.u p.2.1.u := hcx.pre hp
    have hT : TOK kp env { it.2.1 with genv := env } (fresh p.2.1) := tok_fresh (tcx := { it.2.1 with genv := env }) hcx' hso hs hle
      fun h => absurd (hcl0.symm.trans h) Bool.false_ne_true
    have hb' : (trStated kp p.2.1 sb { it.2.1 with genv := env } it.2.2).1 = true := by rw [trStated_genv]; exact hb
    obtain ⟨⟨img, hTr⟩, ts1, hT1, hE1, hq0⟩ := trStated_sound (tcx := { it.2.1 with genv := env }) hM hI rfl hN hT hb'
    have hq : (trStated kp p.2.1 sb it.2.1 it.2.2).2 = ts1.truncSrc sb := by rw [← trStated_genv _ _ _ env]; exact hq0
    have hstep : (trStep kp sb key tag p it).2.1 = (trStated kp p.2.1 sb it.2.1 it.2.2).2 := rfl
    have hsz : sb ≤ ts1.src.size := Nat.le_trans hsb hE1.src.size
    have hinv := SStore.truncate_inv hT1.hs hsz
    obtain ⟨ih1, ih2⟩ := ih (trStep kp sb key tag p it) (fun it' hit' => hit it' (List.mem_cons_of_mem _ hit'))
      (by rw [hstep, hq, TSt.truncSrc_u]; exact hT1.hu.sok)
      (by rw [hstep, hq, TSt.truncSrc_src]; exact hinv.1)
      (by rw [hstep, hq, TSt.truncSrc_src, hinv.2.1]; exact Nat.le_refl _) (by rw [hstep, hq, TSt.truncSrc_u]; exact hp.trans hE1.stPre) h
    refine ⟨fun it' hit' => ?_, ih2.1, ih2.2.1, ih2.2.2.1, ih2.2.2.2.1, fun hx hz => ?_⟩
    · rcases List.mem_cons.1 hit' with rfl | hm
      · exact ⟨img, hTr⟩
      · exact ih1 it' hm
    · have h1 : SStore.Ext ts0.src ts1.src := hx.trans hE1.src
      have h2 : SStore.Ext ts0.src (trStep kp sb key tag p it).2.1.src := by
        rw [hstep, hq, TSt.truncSrc_src]
        exact ext_prefix_le h1 hinv.2.2 (by rw [hinv.2.1, ← hz]; exact hx.size)
      exact ih2.2.2.2.2 h2 (by rw [hstep, hq, TSt.truncSrc_src]; exact hinv.2.1)

/-! ## Table updates that keep `SwInv` -/

theorem _root_.Sgcheck.U.CxOK.congr {env : VEnv} {cx cx' : Cx} {st : St} (h : CxOK env cx st) (h1 : cx'.cty = cx.cty)
    (h2 : cx'.ds = cx.ds) (h3 : cx'.projs = cx.projs) (h4 : cx'.fams = cx.fams) : CxOK env cx' st where
  cty hc := by rw [h1] at hc; exact h.cty hc
  ds hd := by rw [h2] at hd; exact h.ds hd
  iota hd := by rw [h2] at hd; exact h.iota hd
  projs hp := by rw [h3] at hp; exact h.projs hp
  fams := by rw [h4]; exact h.fams
  zero := h.zero
  succ := h.succ
  btrue := h.btrue
  dbl := h.dbl

theorem preRow_inv {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) (e : KDecl) :
    SwInv cfg (preRow st e) env :=
  { h with cx := h.cx.congr rfl rfl rfl rfl }

theorem SwInv.of_ts {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) {ts' : TSt} (hso : SOk ts'.u)
    (hs : ts'.src.Inv) (hp : StPre st.ts.u ts'.u) : SwInv cfg { st with ts := ts' } env :=
  { h with cx := h.cx.pre hp, su := hso, src := hs }

theorem SwInv.setIx {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) {ix' : Ix} (hc : ix'.con = st.ix.con)
    (rsRev : List RBlock) (Erev : List KDecl) (rsF : List RBlock) (hF : rsF = rsRev.reverse) {rcl : Bool}
    (hcl : rcl = true → ∀ r ∈ rsRev, recClB st.rclP r = true) (sn' : Snap ix'.con ix'.dv st.lz) :
    SwInv cfg { st with ix := ix', sn := sn', rsRev := rsRev, rsF := rsF, rsF_eq := hF, Erev := Erev, rcl := rcl, rclOK := hcl } env :=
  { h with envEq := by show st.env = withLazy (reix cfg.base ix'.con cfg.base) st.lz; rw [hc]; exact h.envEq
           dom := by intro c; have := h.dom c; rw [hc]; exact this }

theorem Ix.addCore_con (ix : Ix) (k : KDecl) : (ix.addCore k).con = ix.con := by
  unfold Ix.addCore Ix.addE Ix.addEWith Ix.addR
  split <;> (try split) <;> rfl

theorem addTyAll_inv {cfg : Cfg} {env : VEnv} :
    ∀ (cs : List (Name × VConstant)) (st : SwSt), SwInv cfg st env → (∀ c ∈ cs, env.constants c.1 = some c.2) →
      SwInv cfg { st with ts := (addTyAll st.ts st.cty cs).1, cty := (addTyAll st.ts st.cty cs).2 } env := by
  intro cs
  induction cs with
  | nil => intro st h _; exact h
  | cons c cs ih =>
    intro st h hc
    have h1 := addTyTS_inv h (hc c (List.mem_cons_self ..))
    have h2 := ih _ h1 (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))
    simpa [addTyAll, List.foldl_cons] using h2

/-! ## The Spec checks read the sweep's lazily typed environment; the chain's is larger -/

theorem trF_mono_env {kp : Soulgem.Spec.KProfile} {senv genv : VEnv} (h : EnvLE senv genv) {look : Name → Option (List Name × Expr)} {kv : RecView}
    {rs : List RBlock} {Us : List Name} {n : Nat} {Γ : List Expr} {e : Expr} {t : VExpr}
    (ht : trF kp look kv (typeOfEnvV kv.small senv) rs Us n Γ e = some t) :
    trF kp look kv (typeOfEnvV kv.small genv) rs Us n Γ e = some t :=
  (trF_monoT (fun c => h.ty _ c) (fun s => h.typeOf_lit _ s) n Γ e).le t ht

theorem pinEq_mono {o o' : Option VExpr} {v : VExpr} (h : ∀ x, o = some x → o' = some x) (hp : pinEq o v = true) :
    pinEq o' v = true := by
  cases ho : o with
  | none => simp [ho, pinEq] at hp
  | some x => rw [ho] at hp; rw [h x ho]; exact hp

theorem coreMatchB_mono {km : Soulgem.SpecK.KMode} {senv genv : VEnv} (h : EnvLE senv genv) (n : Nat) (ix : Ix) (rs : List RBlock) (base : VEnv)
    (d : Declaration) (hb : coreMatchB km n ix senv rs base d = true) : coreMatchB km n ix genv rs base d = true := by
  unfold coreMatchB at hb ⊢
  cases d with
  | quotDecl => exact hb
  | axiomDecl v | inductDecl _ _ _ _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
    all_goals
    simp only [Bool.and_eq_true] at hb ⊢
    refine ⟨⟨hb.1.1, ?_⟩, hb.2⟩
    refine List.all_eq_true.2 fun c hc => ?_
    have h1 := List.all_eq_true.1 hb.1.2 c hc
    unfold coreImgB at h1 ⊢
    cases hbc : base.constants c.1 with
    | none => simp [hbc] at h1
    | some ci =>
      simp only [hbc, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
      exact ⟨h1.1, trF_mono_env h h1.2⟩

theorem coreRecPinB_mono {tr tr' : List Name → Expr → Option VExpr} (h : ∀ Us x r, tr Us x = some r → tr' Us x = some r)
    (base : VEnv) (d : Declaration) (recs : List KRec) (hb : coreRecPinB km tr base d recs = true) :
    coreRecPinB km tr' base d recs = true := by
  unfold coreRecPinB at hb ⊢
  cases d with
  | inductDecl lps nps tys u =>
    match tys, hb with
    | [t], hb =>
      simp only [] at hb ⊢
      match recs, base.constants (.str t.name "rec"), coreRecRule t.name, hb with
      | [r], some ci, some (cn, nf, rhsV), hb =>
        simp only [Bool.and_eq_true] at hb ⊢
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
        refine ⟨⟨⟨h1, h2⟩, pinEq_mono (h _ _) h3⟩, ?_⟩
        revert h4; split
        · simp only [Bool.and_eq_true]; exact fun h4 => ⟨h4.1, pinEq_mono (h _ _) h4.2⟩
        · exact id
      | [], _, _, hb => exact hb
      | _ :: _ :: _, _, _, hb => exact hb
      | [_], none, _, hb => exact hb
      | [_], some _, none, hb => exact hb
    | [], hb => exact hb
    | _ :: _ :: _, hb => exact hb
  | _ => exact hb


theorem cxOK_addTyTS {env env' : VEnv} (hle : env ≤ env') {cty defs rules etas kenv shapes fams cap projs}
    {ts : TSt} (hx : CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) ts.u) (hso : SOk ts.u)
    {n : Name} {ci : VConstant} (hc : env'.constants n = some ci) :
    CxOK env' (cxOf (addTyTS ts cty n ci).2 defs rules etas kenv shapes fams cap projs) (addTyTS ts cty n ci).1.u ∧
      SOk (addTyTS ts cty n ci).1.u ∧ StPre ts.u (addTyTS ts cty n ci).1.u ∧ (addTyTS ts cty n ci).1.src = ts.src := by
  obtain ⟨j, ts', hr⟩ := runTM_ofV ts ci.type
  obtain ⟨hso', hpre, hj, hjt, hsrc⟩ := sok_ofV_run hso hr
  have e : addTyTS ts cty n ci = (ts', cty.insert n (ci.uvars, j)) := by simp only [addTyTS, hr]
  rw [e]
  refine ⟨?_, hso', hpre, hsrc⟩
  exact cxOK_commit hle (cty := cty) (defs := defs) (rules := rules) (etas := etas) (kenv := kenv) (shapes := shapes)
    (fams := fams) (cap := cap) (projs := projs) hx hpre (nm := n) (u := ci.uvars) (t := j) ⟨hj, ci, hc, rfl, hjt⟩
    (ent := none) (fun w hw => by cases hw) (fun g hg => NatOps.NumFam.Facts.mono hle (hx.fams g hg))

theorem cxOK_addTyAll' {env' : VEnv} {defs rules etas kenv shapes fams cap projs} :
    ∀ (cs : List (Name × VConstant)) (ts : TSt) (cty : Std.HashMap Name (Nat × Nat)),
    CxOK env' (cxOf cty defs rules etas kenv shapes fams cap projs) ts.u → SOk ts.u →
    (∀ c ∈ cs, env'.constants c.1 = some c.2) →
    CxOK env' (cxOf (addTyAll ts cty cs).2 defs rules etas kenv shapes fams cap projs) (addTyAll ts cty cs).1.u ∧
      SOk (addTyAll ts cty cs).1.u ∧ StPre ts.u (addTyAll ts cty cs).1.u ∧ (addTyAll ts cty cs).1.src = ts.src := by
  intro cs
  induction cs with
  | nil => intro ts cty hx hso _; exact ⟨hx, hso, StPre.refl _, rfl⟩
  | cons c cs ih =>
    intro ts cty hx hso hc
    obtain ⟨h1, h2, h3, h4⟩ := cxOK_addTyTS (VEnv.LE.rfl) hx hso (hc c (List.mem_cons_self ..))
    obtain ⟨g1, g2, g3, g4⟩ := ih _ _ h1 h2 (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))
    simp only [addTyAll, List.foldl_cons] at g1 g2 g3 g4 ⊢
    exact ⟨g1, g2, h3.trans g3, g4.trans h4⟩

theorem cxOK_addTyAll {env env' : VEnv} (hle : env ≤ env') {defs rules etas kenv shapes fams cap projs}
    (cs : List (Name × VConstant)) (ts : TSt) (cty : Std.HashMap Name (Nat × Nat))
    (hx : CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) ts.u) (hso : SOk ts.u)
    (hc : ∀ c ∈ cs, env'.constants c.1 = some c.2) :
    CxOK env' (cxOf (addTyAll ts cty cs).2 defs rules etas kenv shapes fams cap projs) (addTyAll ts cty cs).1.u ∧
      SOk (addTyAll ts cty cs).1.u ∧ StPre ts.u (addTyAll ts cty cs).1.u ∧ (addTyAll ts cty cs).1.src = ts.src :=
  cxOK_addTyAll' cs ts cty (hx.mono hle) hso hc


theorem coreSpecB_mono {km : Soulgem.SpecK.KMode} {senv genv : VEnv} (h : EnvLE senv genv) (n : Nat) (ix : Ix) (sp : SpS) (rs : List RBlock)
    (base : VEnv) (k : KDecl) (hb : coreSpecB km n ix sp senv rs base k = true) :
    coreSpecB km n ix sp genv rs base k = true := by
  unfold coreSpecB coreRecPinT at hb ⊢
  simp only [Bool.and_eq_true] at hb ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  exact ⟨⟨⟨coreMatchB_mono h n ix rs base k.decl h1,
    coreRecPinB_mono (fun _ _ _ ht => trF_mono_env h ht) base k.decl k.recs h2⟩, h3⟩, h4⟩

theorem coreRow_pass {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {e : KDecl} {spP : SpS}
    (hinv : SwInv cfg st env) (hM : MetaK env) (hI : ProjInj env (st.cx cfg))
    (hIx : IxInv cfg.base { st.ix with dq := .nil } ⟨E, reix cfg.base st.ix.con cfg.base, rec, ds⟩) (hc : coreAt cfg.base = fun _ => true) (hrs : st.rs = rec)
    (hN : st.natIn = true → NatRec rec) (hsb : cfg.srcBase ≤ st.ts.src.size) (hbase : cfg.base ≤ env)
    (hrow : (coreRow cfg st e spP).1 = true) :
    (∀ c ∈ declConsts e.decl, ∃ img, TrK cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) env rec c.2.1 c.2.1.length []
      [] c.2.2 img) ∧ coreSpecB cfg.km linkFuel st.ix spP env rec cfg.base e = true ∧
    SwInv cfg (coreRow cfg st e spP).2.1 env ∧ StPre st.ts.u (coreRow cfg st e spP).2.1.ts.u ∧
    (st.ts.src.size = cfg.srcBase → SStore.Ext st.ts.src (coreRow cfg st e spP).2.1.ts.src ∧
      (coreRow cfg st e spP).2.1.ts.src.size = cfg.srcBase) := by
  have hlook : st.ix.look = defValOf E := hIx.look
  have hkv : st.ix.kv cfg.km = recViewG cfg.km (coreAt cfg.base) E rec := by rw [hc, recViewG_open]; exact hIx.kv
  have hcs : ∀ c ∈ (declNamesK e).filterMap (fun nm => (cfg.base.constants nm).map (nm, ·)), env.constants c.1 = some c.2 := by
    intro c hc
    obtain ⟨nm, -, hnm⟩ := List.mem_filterMap.1 hc
    obtain ⟨ci, hci, rfl⟩ := Option.map_eq_some_iff.1 hnm
    exact hbase.1 hci
  have hA := addTyAll_inv _ st hinv hcs
  have hB : SwInv cfg (coreStA cfg st e) env := hA.setIx (Ix.addCore_con st.ix e) _ _ _ (coreStA cfg st e).rsF_eq (coreStA cfg st e).rclOK _
  have hrt : (coreRow cfg st e spP).1 = true := by rw [hrow]
  unfold coreRow at hrow ⊢
  rcases hfold : trFold cfg.km.prof cfg.srcBase "core-typed" "CORETYPED" (coreItems cfg st e) (coreStA cfg st e).ts with ⟨okT, tsB, trT⟩
  simp only [hfold, Bool.and_eq_true] at hrow ⊢
  obtain ⟨hokS, hokT⟩ := hrow
  have hS' : coreSpecB cfg.km linkFuel st.ix spP env rec cfg.base e = true := by
    rw [← hrs]; exact coreSpecB_mono hinv.le _ _ _ _ _ _ hokS
  have hfold' : (trFold cfg.km.prof cfg.srcBase "core-typed" "CORETYPED" (coreItems cfg st e) (coreStA cfg st e).ts).1 = true := by
    rw [hfold]; exact hokT
  unfold trFold at hfold hfold'
  have hsb' : cfg.srcBase ≤ (coreStA cfg st e).ts.src.size := by
    show cfg.srcBase ≤ (addTyAll st.ts st.cty _).1.src.size
    rw [addTyAll_src]; exact hsb
  have hit : ∀ it ∈ coreItems cfg st e, ProjInj env it.2.1.u ∧ (it.2.1.natRec = true → NatRec it.2.1.recs) ∧
      CxOK env it.2.1.u (coreStA cfg st e).ts.u ∧ EnvLE it.2.1.env env ∧ it.2.1.cl = false := by
    intro it hit
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hit
    exact ⟨fun {r u fns} hp => hI hp, fun h => by show NatRec st.rs; rw [hrs]; exact hN h, hB.cx, hinv.le, rfl⟩
  obtain ⟨hTr, hso, hs, hsb', hpre, hxs⟩ := trFold_sound hM (sb := cfg.srcBase) (key := "core-typed") (tag := "CORETYPED")
    (ts0 := (coreStA cfg st e).ts) _ (true, (coreStA cfg st e).ts, #[]) hit hB.su hB.src hsb' (StPre.refl _) hfold'
  rw [hfold] at hso hs hpre hxs
  obtain ⟨-, -, hpA, hsrcA⟩ := cxOK_addTyAll (VEnv.LE.rfl) ((declNamesK e).filterMap fun nm => (cfg.base.constants nm).map (nm, ·)) st.ts st.cty hinv.cx hinv.su hcs
  refine ⟨?_, hS', hB.of_ts hso hs hpre, hpA.trans hpre, fun hz => ?_⟩
  rintro ⟨cn, cl, ce⟩ hc
  obtain ⟨img, hk⟩ := hTr _ (List.mem_map.2 ⟨(cn, cl, ce), hc, rfl⟩)
  have hk' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs cl cl.length [] [] ce img := hk
  rw [hlook, hkv, hrs] at hk'
  exact ⟨img, hk'⟩
  obtain ⟨e1, e2⟩ := hxs (SStore.Ext.refl _) (by show (addTyAll st.ts st.cty _).1.src.size = _; rw [hsrcA]; exact hz)
  exact ⟨by rw [← hsrcA]; exact e1, e2⟩


end Sgcheck.U.Sweep
