module

public import Sgcheck.U.SweepValue
public import Sgcheck.U.SpecStep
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
import all Init.Data.ToString.Name
import all Init.Grind.Lemmas
import all Init.Meta.Defs
import all Init.Prelude
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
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

/-! # The value row against the chain -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem tyRun_genv (kp : Soulgem.Spec.KProfile) (tcx : TCx) (g : VEnv) (tyS : Nat) (ts : TSt) : tyRun kp { tcx with genv := g } tyS ts = tyRun kp tcx tyS ts := by
  unfold tyRun
  simp only [TM.tr_genv]

theorem valRun_genv (kp : Soulgem.Spec.KProfile) (tcx : TCx) (g : VEnv) (valS tyI : Nat) (ts : TSt) :
    valRun kp { tcx with genv := g } valS tyI ts = valRun kp tcx valS tyI ts := by
  unfold valRun
  simp only [TM.tr_genv]
  rfl

theorem valueRow_ty {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (h : (valueRow cfg st e spP nm lps tyS valS).1 = true) :
    ∃ tyI ts1, tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS st.ts = (.ok tyI, ts1) := by
  unfold valueRow tyRunWithMark at h
  simp only [] at h
  rcases htyp : tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS st.ts with ⟨tyR, ts1⟩
  rw [htyp] at h
  cases tyR with
  | error m => simp only [] at h; split at h <;> simp at h
  | ok tyI => exact ⟨tyI, ts1, rfl⟩

theorem valueRow_eq {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name} {lps : List Name} {tyS valS : Nat}
    {tyI : Nat} {ts1 : TSt} (htyp : tyRunK cfg.km.prof e.decl (st.tcxV cfg lps) tyS st.ts = (.ok tyI, ts1)) :
    valueRow cfg st e spP nm lps tyS valS = if axRowB cfg e nm tyS valS then
      valueTail cfg { st with ts := TSt.blank } st.ts.u.s.size e nm lps
        (valSpecS st.ts.src spP e.decl nm tyS valS && namesAbsentB st.ix cfg.base [nm]) tyI (.ok tyI) ts1 else
      valueTail cfg { st with ts := TSt.blank } st.ts.u.s.size e nm lps
        (valSpecS st.ts.src spP e.decl nm tyS valS && namesAbsentB st.ix cfg.base [nm]) tyI
        (valRun cfg.km.prof (st.tcxV cfg lps) valS tyI ts1).1 (valRun cfg.km.prof (st.tcxV cfg lps) valS tyI ts1).2 := by
  unfold valueRow tyRunWithMark
  simp only []
  rw [htyp]

theorem valueRow_pass_cases {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (h : (valueRow cfg st e spP nm lps tyS valS).1 = true) (hax : axRowB cfg e nm tyS valS = false) :
    ∃ tyI vi ts1 ts2 rs' ts3,
      valSpecS st.ts.src spP e.decl nm tyS valS = true ∧ namesAbsentB st.ix cfg.base [nm] = true ∧
      tyRun cfg.km.prof (st.tcxV cfg lps) tyS st.ts = (.ok tyI, ts1) ∧
      valRun cfg.km.prof (st.tcxV cfg lps) valS tyI ts1 = (.ok vi, ts2) ∧
      dropScratch cfg ts2 st.ts.u.s.size (match e.decl with | .defnDecl _ => #[tyI, vi] | _ => #[tyI]) = some (rs', ts3) ∧
      (valueRow cfg st e spP nm lps tyS valS).2.1 =
        valueCommit cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none) := by
  obtain ⟨tyI, ts1, htyp⟩ := valueRow_ty h
  have hq := valueRow_eq (e := e) (spP := spP) (nm := nm) (valS := valS) htyp
  rw [hq] at h ⊢
  simp only [hax, Bool.false_eq_true, ↓reduceIte] at h ⊢
  obtain ⟨valR, ts2, hval⟩ : ∃ valR ts2, valRun cfg.km.prof (st.tcxV cfg lps) valS tyI ts1 = (valR, ts2) := ⟨_, _, rfl⟩
  rw [hval] at h ⊢
  simp only [] at h ⊢
  unfold valueTail at h ⊢
  cases valR with
  | error m =>
    simp only [] at h
    split at h <;> simp at h
  | ok vi =>
    refine ⟨tyI, vi, ts1, ts2, ?_⟩
    cases hd : e.decl <;> simp only [hd] at h ⊢ <;>
    · split at h
      · simp at h
      · rename_i rs' ts3 hdr
        simp only [Bool.and_eq_true] at h
        refine ⟨rs', ts3, h.1.1, h.1.2, tyRunK_ok htyp, hval, ?_, ?_⟩ <;> simp_all [valueCommit_ts]

theorem valueRow_pass_cases_ax {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name} {lps : List Name}
    {tyS valS : Nat} (h : (valueRow cfg st e spP nm lps tyS valS).1 = true) (hax : axRowB cfg e nm tyS valS = true) :
    ∃ tyI ts1 rs' ts3,
      valSpecS st.ts.src spP e.decl nm tyS valS = true ∧ namesAbsentB st.ix cfg.base [nm] = true ∧
      tyRun cfg.km.prof (st.tcxV cfg lps) tyS st.ts = (.ok tyI, ts1) ∧
      dropScratch cfg ts1 st.ts.u.s.size #[tyI] = some (rs', ts3) ∧
      (valueRow cfg st e spP nm lps tyS valS).2.1 = valueCommit cfg st e nm lps ts3 rs'[0]! none := by
  obtain ⟨tyI, ts1, htyp⟩ := valueRow_ty h
  have hq := valueRow_eq (e := e) (spP := spP) (nm := nm) (valS := valS) htyp
  rw [hq] at h ⊢
  simp only [hax, ↓reduceIte] at h ⊢
  obtain ⟨ov, hov⟩ : ∃ ov, e.decl = .opaqueDecl ov := by
    unfold axRowB at hax
    cases hd : e.decl <;> simp [hd] at hax
    exact ⟨_, rfl⟩
  unfold valueTail at h ⊢
  simp only [hov] at h ⊢
  split at h
  · simp at h
  · rename_i rs' ts3 hdr
    simp only [Bool.and_eq_true] at h
    refine ⟨tyI, ts1, rs', ts3, h.1.1, h.1.2, tyRunK_ok htyp, hdr, ?_⟩
    simp_all [valueCommit_ts]

theorem axRowB_spec {cfg : Cfg} {e : KDecl} {nm : Name} {tyS valS : Nat} (h : axRowB cfg e nm tyS valS = true) :
    (∃ ov, e.decl = .opaqueDecl ov) ∧ tyS = valS ∧ nm ∈ cfg.axs := by
  unfold axRowB at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  refine ⟨?_, h.1.2, h.2⟩
  have h1 := h.1.1
  cases hd : e.decl <;> simp [hd] at h1
  exact ⟨_, rfl⟩

/-- The typing fact of a passing value row: the value's type (`DefWF`), or for an axiom (`axRowB`) the type's sort. -/
def ValWF (axs : List Name) (d : Declaration) (nm : Name) (ty val : Expr) (env : VEnv) (ci : VDefVal) : Prop :=
  DefWF env ci ∨ (nm ∈ axs ∧ ty = val ∧ (∃ ov, d = .opaqueDecl ov) ∧ env.IsType ci.uvars [] ci.type)

theorem valTerms_of_valTV {d : Declaration} {ty val : Expr} (h : valTV d = some (ty, val)) : valTerms d = (ty, val) := by
  cases d <;> simp [valTV, valTerms] at h ⊢ <;> exact h

theorem dropScratch_spec {cfg : Cfg} {ts2 : TSt} {mark : Nat} {roots rs' : Array Nat} {ts3 : TSt}
    (h : dropScratch cfg ts2 mark roots = some (rs', ts3)) :
    M.compactTo mark roots ts2.u = .ok rs' ts3.u ∧ ts3.src = ts2.src.truncate cfg.srcBase := by
  unfold dropScratch at h
  rcases hr : runTM ts2 (TM.u (M.compactTo mark roots)) with ⟨r, ts1⟩
  rw [hr] at h
  cases r with
  | error m => simp at h
  | ok rs =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := runTM_u hr
    exact ⟨h1, by rw [TSt.truncSrc_src, h2]⟩

theorem valueRow_pass_val {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {nm : Name} {lps : List Name} {tyS valS : Nat} {ty val : Expr}
    (hinv : SwInv cfg st env) (hM : MetaK env) (hI : ProjInj env (st.cx cfg))
    (hlook : st.ix.look = defValOf E) (hkv : st.ix.kv cfg.km = recViewG cfg.km (coreAt cfg.base) E rec) (hrs : st.rs = rec)
    (hN : st.natIn = true → NatRec rec) (hsp : spP.Inv E) (hv : valTV e.decl = some (ty, val))
    (hsrc : st.ts.src.tm tyS = ty ∧ st.ts.src.tm valS = val) (hts : tyS < st.ts.src.size) (hvs : valS < st.ts.src.size)
    (hsb : cfg.srcBase ≤ st.ts.src.size) (hLk : LookClosed (defValOf E))
    (hrow : (valueRow cfg st e spP nm lps tyS valS).1 = true) (hax : axRowB cfg e nm tyS valS = false) :
    ∃ ci : VDefVal, DefImage cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) env rec nm lps ty val ci ∧ DefWF env ci ∧
      stagesK E e.decl = true ∧ IsLitNameG nm = false ∧ isLitVB nm = false ∧
      ∃ env', env.addConst ci.name ci.toVConstant = some env' ∧
        ∃ (ts3 : TSt) (rs' : Array Nat), (SwInv cfg (valueTables cfg st e nm lps ts3 rs'[0]!
          (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none))
          (addDq env' ((match e.decl with | .defnDecl _ => some rs'[1]! | _ => none : Option Nat).map fun _ => ci.toDefEq)) ∧
          StPre st.ts.u (valueTables cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).ts.u ∧
          (valueTables cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).ts.src = ts3.src ∧
          (∃ S2, SStore.Ext st.ts.src S2 ∧ SStore.Ext ts3.src S2 ∧ ts3.src.size = cfg.srcBase)) ∧
        (valueRow cfg st e spP nm lps tyS valS).2.1 =
          valueCommit cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none) := by
  obtain ⟨tyI, vi, ts1, ts2, rs', ts3, hS, hA, hty, hval, hdr, hcm⟩ := valueRow_pass_cases hrow hax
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
  have hval' : valRun cfg.km.prof { st.tcxV cfg lps with genv := env } valS tyI ts1 = (.ok vi, ts2) := by rw [valRun_genv]; exact hval
  obtain ⟨hT2, hE, imgT, imgV, hTrT, hTrV, hjT, hjV, hwT, hwV, hHT⟩ :=
    value_rows_sound hM hI rfl hN' hT hts hvs hty' hval'
  have hTrT' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] ty imgT := by rw [← hsrc.1]; exact hTrT
  have hTrV' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] val imgV := by rw [← hsrc.2]; exact hTrV
  obtain ⟨hstg, hnG, hnV⟩ := valSpecS_sound hinv.src hsp (d := e.decl) (n := nm) (tyId := tyS) (valId := valS)
    (fun tv htv => by rw [hv] at htv; cases htv; exact hsrc) hS
  have hfresh : env.constants nm = none := absent_of_check hinv.dom (by simpa using hA) nm (by simp)
  let ci : VDefVal := { name := nm, uvars := lps.length, type := imgT, value := imgV }
  obtain ⟨env', hadd⟩ := addConst_exists (n := nm) ci.toVConstant hfresh
  refine ⟨ci, ⟨rfl, rfl, ?_, ?_⟩, hHT, hstg, hnG, hnV, env', hadd, ts3, rs', ?_, hcm⟩
  · rw [hlook, hkv, hrs] at hTrT'; exact hTrT'
  · rw [hlook, hkv, hrs] at hTrV'; exact hTrV'
  · have hSinv : ts2.u.s.Inv := hT2.hu.store
    have hconst : ∀ {j : Nat} {v : VExpr}, ImgAt ts2.u.s [] j v → ts2.u.s.tm j = fun _ _ => v :=
      fun {j v} h => funext fun L => funext fun k => by
        have hl0 : ts2.u.s.lvl j = 0 := by have := h.2.2.1.1; simp only [List.map_nil, List.length_nil] at this; omega
        rw [Store.tm_lvl0 hSinv _ L k 0 0 hl0]; exact h.2.2.2
    have hmT := hconst hjT
    have hmV := hconst hjV
    have hm : st.ts.u.s.size ≤ ts2.u.s.size := hE.u.store.size
    have hpre' : ∀ i, i < st.ts.u.s.size → ts2.u.s.tm i = st.ts.u.s.tm i := fun i hi => hE.u.store.tm i hi
    have hsz : cfg.srcBase ≤ ts2.src.size := Nat.le_trans hsb hE.src.size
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
    cases hdecl : e.decl <;> simp only [hdecl] at hdr hcm ⊢
    case defnDecl =>
      obtain ⟨hcpt, hsrc3⟩ := dropScratch_spec hdr
      obtain ⟨hS3, hP3, hrsz, hroot⟩ := compactTo_pre (env := env') (U := lps.length) hSinv hm hpre' hE.u.zero hE.u.succ
        hE.u.btrue hE.u.dbl hcpt
      have hsrc3' : ts3.src.Inv := by rw [hsrc3]; exact (SStore.truncate_inv hT2.hs hsz).1
      have hr2 : rs'.size = 2 := by simpa using hrsz
      have e0 : rs'[0]! = rs'[0]'(by omega) := getElem!_pos rs' 0 (by omega)
      have e1 : rs'[1]! = rs'[1]'(by omega) := getElem!_pos rs' 1 (by omega)
      obtain ⟨h0a, h0b⟩ := hroot 0 (by simp) (by omega)
      obtain ⟨h1a, h1b⟩ := hroot 1 (by simp) (by omega)
      refine ⟨valueTables_inv hinv hP3 hS3 hsrc3' ⟨by rw [e0]; exact h0a, by rw [e0]; exact h0b.trans (show ts2.u.s.tm tyI = _ from hmT)⟩ ?_ rfl rfl hadd htyT hvalT hlit, (valueTables_pre hP3 hS3).1, (valueTables_pre hP3 hS3).2, ts2.src, hE.src, by rw [hsrc3]; exact (SStore.truncate_inv hT2.hs hsz).2.2, by rw [hsrc3]; exact (SStore.truncate_inv hT2.hs hsz).2.1⟩
      intro v hv'
      cases hv'
      exact ⟨by rw [e1]; exact h1a, by rw [e1]; exact h1b.trans (show ts2.u.s.tm vi = _ from hmV)⟩
    all_goals
      obtain ⟨hcpt, hsrc3⟩ := dropScratch_spec hdr
      obtain ⟨hS3, hP3, hrsz, hroot⟩ := compactTo_pre (env := env') (U := lps.length) hSinv hm hpre' hE.u.zero hE.u.succ
        hE.u.btrue hE.u.dbl hcpt
      have hsrc3' : ts3.src.Inv := by rw [hsrc3]; exact (SStore.truncate_inv hT2.hs hsz).1
      have hr1 : rs'.size = 1 := by simpa using hrsz
      have e0 : rs'[0]! = rs'[0]'(by omega) := getElem!_pos rs' 0 (by omega)
      obtain ⟨h0a, h0b⟩ := hroot 0 (by simp) (by omega)
      refine ⟨valueTables_inv hinv hP3 hS3 hsrc3' ⟨by rw [e0]; exact h0a, by rw [e0]; exact h0b.trans (show ts2.u.s.tm tyI = _ from hmT)⟩ ?_ rfl rfl hadd htyT hvalT hlit, (valueTables_pre hP3 hS3).1, (valueTables_pre hP3 hS3).2, ts2.src, hE.src, by rw [hsrc3]; exact (SStore.truncate_inv hT2.hs hsz).2.2, by rw [hsrc3]; exact (SStore.truncate_inv hT2.hs hsz).2.1⟩
      intro v hv'
      cases hv'

theorem valueRow_pass_ax {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {nm : Name} {lps : List Name} {tyS valS : Nat} {ty val : Expr}
    (hinv : SwInv cfg st env) (hM : MetaK env) (hI : ProjInj env (st.cx cfg))
    (hlook : st.ix.look = defValOf E) (hkv : st.ix.kv cfg.km = recViewG cfg.km (coreAt cfg.base) E rec) (hrs : st.rs = rec)
    (hN : st.natIn = true → NatRec rec) (hsp : spP.Inv E) (hv : valTV e.decl = some (ty, val))
    (hsrc : st.ts.src.tm tyS = ty ∧ st.ts.src.tm valS = val) (hts : tyS < st.ts.src.size) (hvs : valS < st.ts.src.size)
    (hsb : cfg.srcBase ≤ st.ts.src.size) (hLk : LookClosed (defValOf E))
    (hrow : (valueRow cfg st e spP nm lps tyS valS).1 = true) (hax : axRowB cfg e nm tyS valS = true) :
    ∃ ci : VDefVal, DefImage cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) env rec nm lps ty val ci ∧
      (nm ∈ cfg.axs ∧ ty = val ∧ (∃ ov, e.decl = .opaqueDecl ov) ∧ env.IsType ci.uvars [] ci.type) ∧
      stagesK E e.decl = true ∧ IsLitNameG nm = false ∧ isLitVB nm = false ∧
      ∃ env', env.addConst ci.name ci.toVConstant = some env' ∧
        ∃ (ts3 : TSt) (rs' : Array Nat), (SwInv cfg (valueTables cfg st e nm lps ts3 rs'[0]!
          (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none))
          (addDq env' ((match e.decl with | .defnDecl _ => some rs'[1]! | _ => none : Option Nat).map fun _ => ci.toDefEq)) ∧
          StPre st.ts.u (valueTables cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).ts.u ∧
          (valueTables cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).ts.src = ts3.src ∧
          (∃ S2, SStore.Ext st.ts.src S2 ∧ SStore.Ext ts3.src S2 ∧ ts3.src.size = cfg.srcBase)) ∧
        (valueRow cfg st e spP nm lps tyS valS).2.1 =
          valueCommit cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none) := by
  obtain ⟨⟨ov, hov⟩, hSV, hmem⟩ := axRowB_spec hax
  obtain ⟨tyI, ts1, rs', ts3, hS, hA, hty, hdr, hcm⟩ := valueRow_pass_cases_ax hrow hax
  have hd := valTerms_of_valTV hv
  have hTV : ty = val := by rw [← hsrc.1, ← hsrc.2, hSV]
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
  obtain ⟨hT1, hE, imgT, hTrT, hjT, hwT, u, huT⟩ := tyRun_sound hM hI rfl hN' hT hts hty'
  have hTrT' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] ty imgT := by rw [← hsrc.1]; exact hTrT
  obtain ⟨hstg, hnG, hnV⟩ := valSpecS_sound hinv.src hsp (d := e.decl) (n := nm) (tyId := tyS) (valId := valS)
    (fun tv htv => by rw [hv] at htv; cases htv; exact hsrc) hS
  have hfresh : env.constants nm = none := absent_of_check hinv.dom (by simpa using hA) nm (by simp)
  let ci : VDefVal := { name := nm, uvars := lps.length, type := imgT, value := imgT }
  obtain ⟨env', hadd⟩ := addConst_exists (n := nm) ci.toVConstant hfresh
  refine ⟨ci, ⟨rfl, rfl, ?_, ?_⟩, ⟨hmem, hTV, ⟨ov, hov⟩, u, huT.symm.trans huT⟩, hstg, hnG, hnV, env', hadd, ts3, rs', ?_,
    by rw [hov]; exact hcm⟩
  · rw [hlook, hkv, hrs] at hTrT'; exact hTrT'
  · rw [← hTV]; rw [hlook, hkv, hrs] at hTrT'; exact hTrT'
  · have hSinv : ts1.u.s.Inv := hT1.hu.store
    have hconst : ∀ {j : Nat} {v : VExpr}, ImgAt ts1.u.s [] j v → ts1.u.s.tm j = fun _ _ => v :=
      fun {j v} h => funext fun L => funext fun k => by
        have hl0 : ts1.u.s.lvl j = 0 := by have := h.2.2.1.1; simp only [List.map_nil, List.length_nil] at this; omega
        rw [Store.tm_lvl0 hSinv _ L k 0 0 hl0]; exact h.2.2.2
    have hmT := hconst hjT
    have hm : st.ts.u.s.size ≤ ts1.u.s.size := hE.u.store.size
    have hpre' : ∀ i, i < st.ts.u.s.size → ts1.u.s.tm i = st.ts.u.s.tm i := fun i hi => hE.u.store.tm i hi
    have hsz : cfg.srcBase ≤ ts1.src.size := Nat.le_trans hsb hE.src.size
    have htyT : ∀ t, (lazyTy cfg.km st lps (valTerms e.decl).1).get = some t → t = ci.type := fun t ht => by
      have ht' : trF cfg.km.prof st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small st.env) st.rs lps linkFuel [] ty = some t := by
        have h2 : (lazyTy cfg.km st lps ty).get = some t := by rw [hd] at ht; exact ht
        exact h2
      exact trF_sweep_eq hinv.le hTrT' ht'
    have hvalT : ∀ x, trF cfg.km.prof st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small st.env) st.rs lps linkFuel []
        (valTerms e.decl).2 = some x → x = ci.value := fun x hx => by
      rw [hd, ← hTV] at hx
      exact trF_sweep_eq hinv.le hTrT' hx
    have hlit : ∀ s, nm ≠ litName s ∧ nm ≠ litNameQ s ∧ nm ≠ litNameV s := fun s => by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp_all [IsLitNameG, isLitVB, litName, litNameQ, litNameV]
    simp only [hov]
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

/-- What a value row is checked against: the sweep state's invariant and the source terms of the entry. -/
structure RowHyp (cfg : Cfg) (st : SwSt) (env : VEnv) (E : List KDecl) (rec : List RBlock) (e : KDecl) (spP : SpS)
    (tyS valS : Nat) (ty val : Expr) : Prop where
  inv : SwInv cfg st env
  hM : MetaK env
  proj : ProjInj env (st.cx cfg)
  look : st.ix.look = defValOf E
  kv : st.ix.kv cfg.km = recViewG cfg.km (coreAt cfg.base) E rec
  rs : st.rs = rec
  nat : st.natIn = true → NatRec rec
  sp : spP.Inv E
  tv : valTV e.decl = some (ty, val)
  src : st.ts.src.tm tyS = ty ∧ st.ts.src.tm valS = val
  tyLt : tyS < st.ts.src.size
  valLt : valS < st.ts.src.size
  base : st.ts.src.size = cfg.srcBase
  cl : LookClosed (defValOf E)

/-- The entry's declaration is checked and `S` is `st` with it committed. -/
def RowImg (cfg : Cfg) (st : SwSt) (env : VEnv) (E : List KDecl) (rec : List RBlock) (e : KDecl) (nm : Name)
    (lps : List Name) (ty val : Expr) (S : SwSt) : Prop :=
  ∃ ci : VDefVal, DefImage cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) env rec nm lps ty val ci ∧ ValWF cfg.axs e.decl nm ty val env ci ∧
      stagesK E e.decl = true ∧ IsLitNameG nm = false ∧ isLitVB nm = false ∧
      ∃ env', env.addConst ci.name ci.toVConstant = some env' ∧
        ∃ (ts3 : TSt) (rs' : Array Nat), (SwInv cfg (valueTables cfg st e nm lps ts3 rs'[0]!
          (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none))
          (addDq env' ((match e.decl with | .defnDecl _ => some rs'[1]! | _ => none : Option Nat).map fun _ => ci.toDefEq)) ∧
          StPre st.ts.u (valueTables cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).ts.u ∧
          (valueTables cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).ts.src = ts3.src ∧
          (∃ S2, SStore.Ext st.ts.src S2 ∧ SStore.Ext ts3.src S2 ∧ ts3.src.size = cfg.srcBase)) ∧
        S = valueCommit cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)

/-- A passing value row `V` from `st` checks its declaration. -/
def ValuePass (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name) (tyS valS : Nat)
    (V : Bool × SwSt × Tr) : Prop :=
  ∀ env E rec ty val, RowHyp cfg st env E rec e spP tyS valS ty val → V.1 = true →
    valSpecS st.ts.src spP e.decl nm tyS valS = true ∧ RowImg cfg st env E rec e nm lps ty val V.2.1

theorem valueRow_okS {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (h : (valueRow cfg st e spP nm lps tyS valS).1 = true) :
    valSpecS st.ts.src spP e.decl nm tyS valS = true := by
  cases hax : axRowB cfg e nm tyS valS
  · exact (let ⟨_, _, _, _, _, _, hS, _⟩ := valueRow_pass_cases h hax; hS)
  · exact (let ⟨_, _, _, _, hS, _⟩ := valueRow_pass_cases_ax h hax; hS)

theorem valueRow_pass (cfg : Cfg) (st : SwSt) (e : KDecl) (spP : SpS) (nm : Name) (lps : List Name) (tyS valS : Nat) :
    ValuePass cfg st e spP nm lps tyS valS (valueRow cfg st e spP nm lps tyS valS) := by
  intro env E rec ty val h hrow
  refine ⟨valueRow_okS hrow, ?_⟩
  have hsb := Nat.le_of_eq h.base.symm
  cases hax : axRowB cfg e nm tyS valS
  · obtain ⟨ci, himg, hwf, rest⟩ := valueRow_pass_val h.inv h.hM h.proj h.look h.kv h.rs h.nat h.sp h.tv h.src h.tyLt h.valLt
      hsb h.cl hrow hax
    exact ⟨ci, himg, .inl hwf, rest⟩
  · obtain ⟨ci, himg, hwf, rest⟩ := valueRow_pass_ax h.inv h.hM h.proj h.look h.kv h.rs h.nat h.sp h.tv h.src h.tyLt h.valLt
      hsb h.cl hrow hax
    exact ⟨ci, himg, .inr hwf, rest⟩

end Sgcheck.U.Sweep
