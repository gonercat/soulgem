module

public import Sgcheck.U.SweepRr
public import Sgcheck.U.SweepRow
public import Sgcheck.U.SweepRowsSound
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

/-! # The value entry: one passing definition, theorem or opaque row against the chain -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested Soulgem.SpecK.NatOps

/-- The state after an entry's pre-steps (`preRow`, `templRow`, `natRow`). -/
def pre3 (st : SwSt) (e : KDecl) (eid : Array Nat) : SwSt := (natRow (templRow (preRow st e) e eid).2.1).1

theorem entryRow_value (cfg : Cfg) (st0 : SwSt) (e : KDecl) (eid : Array Nat) {nm : Name} {lps : List Name} {tyS valS : Nat}
    (hcore : coreLikeB cfg.base e.decl = false) (hvp : valParts e eid = some (nm, lps, tyS, valS)) :
    (entryRow cfg st0 e eid).1 = ((templRow (preRow st0 e) e eid).1 && ((litRow cfg (pre3 st0 e eid) e eid).1 && (valueRow cfg (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).1)) ∧
    (entryRow cfg st0 e eid).2.1 = (valueRow cfg (litRow cfg (pre3 st0 e eid) e eid).2.1 e st0.sp nm lps tyS valS).2.1 := by
  unfold entryRow
  simp only [hcore, hvp]
  exact ⟨rfl, rfl⟩


theorem valueTables_eq (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) : ∃ ts' ent dfOpt, valueTables cfg st e nm lps ts3 tyI' vI = valueTablesWith cfg st e nm lps ts' tyI' ent dfOpt ∧
      (∀ c, c ≠ nm → (valueTablesWith cfg st e nm lps ts' tyI' ent dfOpt).dfsV[c]? = st.dfsV[c]?) := by
  unfold valueTables
  cases vI with
  | none => exact ⟨_, _, none, rfl, fun _ _ => rfl⟩
  | some v =>
    simp only []
    split
    · refine ⟨_, _, _, rfl, fun c hc => ?_⟩
      simp [valueTablesWith, Std.HashMap.getElem?_insert, hc.symm]
    · exact ⟨_, _, none, rfl, fun _ _ => rfl⟩

theorem valueCommit_fields (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) :
    (valueCommit cfg st e nm lps ts3 tyI' vI).litIn = st.litIn ∧ (valueCommit cfg st e nm lps ts3 tyI' vI).litPend = st.litPend ∧
    (∃ tyT, (valueCommit cfg st e nm lps ts3 tyI' vI).lz = st.lz.insert nm (lps.length, tyT)) ∧
    (∀ c, c ≠ nm → (valueCommit cfg st e nm lps ts3 tyI' vI).dfsV[c]? = st.dfsV[c]?) := by
  obtain ⟨ts', ent, dfs', hv, hd⟩ := valueTables_eq cfg st e nm lps ts3 tyI' vI
  unfold valueCommit
  rw [hv]
  exact ⟨rfl, rfl, ⟨_, rfl⟩, hd⟩

theorem SwLit.value {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {vI : Option Nat} {envL env' : VEnv} {ci : VConstant} (dq : Option VDefEq) (hlit : SwLit cfg st envL)
    (hnl : ∀ s, nm ≠ litName s ∧ nm ≠ litNameQ s ∧ nm ≠ litNameV s) (hadd : envL.addConst nm ci = some env')
    (hsz : StPre st.ts.u (valueCommit cfg st e nm lps ts3 tyI' vI).ts.u) :
    SwLit cfg (valueCommit cfg st e nm lps ts3 tyI' vI) (addDq env' dq) := by
  obtain ⟨h1, h2, ⟨tyT, h3⟩, h4⟩ := valueCommit_fields cfg st e nm lps ts3 tyI' vI
  obtain ⟨-, hc, -⟩ := addConst_cases hadd
  have hle : envL ≤ env' := VEnv.addConst_le hadd
  have hcon : ∀ s, (addDq env' dq).constants (litName s) = envL.constants (litName s) := fun s => by
    rw [addDq_constants]; exact hc _ (hnl s).1.symm
  refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, ?_, fun s => ?_, fun s => ?_⟩
  · rw [h1, hcon]; exact hlit.mirror s
  · rw [h1] at hs; rw [hcon]; exact hlit.ty s hs
  · rw [h1] at hs; exact (hle.trans (le_addDq _ _)).2 (hlit.eq s hs)
  · rw [h2] at hs; rw [h1]; exact hlit.pend s hs
  · exact ⟨Nat.lt_of_lt_of_le hlit.strTP.1 hsz.size, by rw [hsz.tm _ hlit.strTP.1]; exact hlit.strTP.2⟩
  · rw [h3, NT.find?_insert, ite_eq_right (hnl s).1]; exact hlit.lzNone s
  · rw [h4 _ (hnl s).1.symm]; exact hlit.dfsLit s

theorem SwLit.value' {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {vI : Option Nat} {S : SwSt} {envL env' : VEnv} {ci : VConstant} (dq : Option VDefEq) (hS : S = valueCommit cfg st e nm lps ts3 tyI' vI)
    (hlit : SwLit cfg st envL) (hnl : ∀ s, nm ≠ litName s ∧ nm ≠ litNameQ s ∧ nm ≠ litNameV s)
    (hadd : envL.addConst nm ci = some env') (hsz : StPre st.ts.u S.ts.u) : SwLit cfg S (addDq env' dq) := by
  subst hS; exact SwLit.value dq hlit hnl hadd hsz

theorem valueRow_okS {cfg : Cfg} {st : SwSt} {e : KDecl} {spP : SpS} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (h : (valueRow cfg st e spP nm lps tyS valS).1 = true) :
    valSpecS st.ts.src spP e.decl nm tyS valS = true := by
  cases hax : axRowB cfg e nm tyS valS
  · exact (let ⟨_, _, _, _, _, _, hS, _⟩ := valueRow_pass_cases h hax; hS)
  · exact (let ⟨_, _, _, _, hS, _⟩ := valueRow_pass_cases_ax h hax; hS)

theorem valParts_tv {e : KDecl} {eid : Array Nat} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (h : valParts e eid = some (nm, lps, tyS, valS)) :
    ∃ ty val, valTV e.decl = some (ty, val) ∧ eid[0]? = some tyS ∧ eid[1]? = some valS := by
  unfold valParts at h
  rcases hd : e.decl with v | v | v | v | v | v | v <;> rcases h0 : eid[0]? with _ | a <;> rcases h1 : eid[1]? with _ | b <;>
    simp [hd, h0, h1] at h <;> simp [valTV, ← h.2.2.1, ← h.2.2.2]


theorem ext_prefix {a b s : SStore} (hab : SStore.Ext a s) (hbs : SStore.Ext b s) (hsz : b.size = a.size) :
    SStore.Ext a b :=
  ⟨hsz ▸ Nat.le_refl _, fun {i} hi => by rw [← hab.nodes hi, ← hbs.nodes (hsz ▸ hi)],
    fun {i} hi => by rw [← hab.v hi, ← hbs.v (hsz ▸ hi)], fun {i} hi => by rw [← hab.r hi, ← hbs.r (hsz ▸ hi)]⟩

theorem Ix.addE_setCon (ix : Ix) (e : KDecl) (c : NT VConstant) : ({ ix with con := c } : Ix).addE e = { ix.addE e with con := c } := by
  unfold Ix.addE Ix.addEWith; split <;> rfl

theorem valueCommit_keep (cfg : Cfg) (st : SwSt) (e : KDecl) (nm : Name) (lps : List Name) (ts3 : TSt) (tyI' : Nat)
    (vI : Option Nat) :
    (valueCommit cfg st e nm lps ts3 tyI' vI).rs = st.rs ∧ (valueCommit cfg st e nm lps ts3 tyI' vI).natIn = st.natIn ∧
    (valueCommit cfg st e nm lps ts3 tyI' vI).sp = st.sp ∧ (valueCommit cfg st e nm lps ts3 tyI' vI).projs = st.projs ∧
    (valueCommit cfg st e nm lps ts3 tyI' vI).litOn = st.litOn ∧ (valueCommit cfg st e nm lps ts3 tyI' vI).Erev = st.Erev ∧
    ∃ c, (valueCommit cfg st e nm lps ts3 tyI' vI).ix = { st.ix.addE e with con := c } := by
  obtain ⟨ts', ent, dfs', hv, -⟩ := valueTables_eq cfg st e nm lps ts3 tyI' vI
  unfold valueCommit
  rw [hv]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩

theorem valueCommit_keep' {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {vI : Option Nat} {S : SwSt} (h : S = valueCommit cfg st e nm lps ts3 tyI' vI) :
    S.rs = st.rs ∧ S.natIn = st.natIn ∧ S.sp = st.sp ∧ S.projs = st.projs ∧ S.litOn = st.litOn ∧ S.Erev = st.Erev ∧
    ∃ c, S.ix = { st.ix.addE e with con := c } := by
  subst h; exact valueCommit_keep cfg st e nm lps ts3 tyI' vI

theorem natLitFacts {env : VEnv} (hN : Soulgem.SpecK.NatIn env) : NatOps.LitFacts env :=
  fun {_ _} n => Soulgem.SpecK.NatOps.natB_unary hN n

theorem pre3_facts {cfg : Cfg} {st : SwSt} {env : VEnv} (hinv : SwInv cfg st env) (hlit : SwLit cfg st env)
    (hLF : NatRec st.rs → NatOps.LitFacts env) (e : KDecl) (eid : Array Nat) :
    let st3 := pre3 st e eid
    SwInv cfg st3 env ∧ SwLit cfg st3 env ∧ st3.ix = st.ix ∧ st3.ts = st.ts ∧ st3.rs = st.rs ∧ st3.projs = st.projs ∧
    st3.Erev = st.Erev ∧ st3.sp = st.sp.add e ∧ st3.litIn = st.litIn ∧
    st3.litOn = (st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty)) ∧
    (st3.natIn = true → st.natIn = true ∨ NatRec st.rs) := by
  intro st3
  have h2inv : SwInv cfg (templRow (preRow st e) e eid).2.1 env := by
    have := hinv.bookkeep (st.kenv.addDecl e) ((Search.recShapes e).foldl (fun m p => m.insert p.1 p.2) st.shapes) (st.sp.add e)
      (st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty)) st.Erev
    exact this
  have h2lit : SwLit cfg (templRow (preRow st e) e eid).2.1 env := by
    have := hlit.bookkeep (st.kenv.addDecl e) ((Search.recShapes e).foldl (fun m p => m.insert p.1 p.2) st.shapes) (st.sp.add e)
      (st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty)) st.Erev
    exact this
  dsimp only [st3, pre3]
  unfold natRow
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
    exact ⟨h2inv.setNat (hLF hc.2), ⟨h2lit.mirror, h2lit.ty, h2lit.eq, h2lit.pend, h2lit.strTP, h2lit.lzNone, h2lit.dfsLit⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Or.inr hc.2⟩
  · exact ⟨h2inv, h2lit, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => Or.inl h⟩


theorem value_entry_core {cfg : Cfg} {d : Dec} {kL : Nat} {E : List KDecl} {rec : List RBlock} {st : SwSt} {env : VEnv}
    {e : KDecl} {eid : Array Nat} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (hP : PiInjK) (hbase : cfg.base = Core.coreEnv)
    (hR : Rr cfg d E st env rec) (hA : AdmitsKT cfg.axs cfg.base E env rec) (hF : Frame kL E env)
    (hcore : coreLikeB cfg.base e.decl = false) (hvp : valParts e eid = some (nm, lps, tyS, valS))
    (hEid : ∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV e.decl = some (ty, val) →
      st.ts.src.tm a = ty ∧ st.ts.src.tm b = val ∧ a < st.ts.src.size ∧ b < st.ts.src.size)
    (hk0 : E.length < kL → declLits e.decl = [])
    (hrow : (entryRow cfg st e eid).1 = true) :
    ∃ envL ci env', LitPhase E e.decl env envL ∧
      DefImage (defValOf E) (recViewG (coreAt cfg.base) E rec) envL rec nm lps (valTerms e.decl).1 (valTerms e.decl).2 ci ∧
      ValWF cfg.axs e.decl nm (valTerms e.decl).1 (valTerms e.decl).2 envL ci ∧ stagesK E e.decl = true ∧
      IsLitNameG nm = false ∧ isLitVB nm = false ∧
      envL.addConst ci.name ci.toVConstant = some env' ∧ valSpecS st.ts.src st.sp e.decl nm tyS valS = true ∧
      (entryRow cfg st e eid).2.1.litOn = (st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty)) ∧
      ∀ dq : Option VDefEq, (match e.decl with | .defnDecl _ => dq = some ci.toDefEq | _ => True) →
        AdmitsKT cfg.axs cfg.base (E ++ [e]) (addDq env' dq) rec →
        Rr cfg d (E ++ [e]) (entryRow cfg st e eid).2.1 (addDq env' dq) rec := by
  obtain ⟨hv1, hv2⟩ := entryRow_value cfg st e eid hcore hvp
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
  have hrow' : (valueRow cfg (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).1 = true := by
    rw [hv1] at hrow
    simp only [Bool.and_eq_true] at hrow
    exact hrow.2.2
  have hsrc4' : (litRow cfg (pre3 st e eid) e eid).2.1.ts.src = st.ts.src := by rw [hsrc4, hsrc3]
  obtain ⟨hty, hvl, hts, hvs⟩ := hEid tyS valS ty val he0 he1 hv
  have hsb : cfg.srcBase ≤ (litRow cfg (pre3 st e eid) e eid).2.1.ts.src.size := by
    rw [hsrc4']; exact Nat.le_of_eq hR.src.2.1.symm
  obtain ⟨ci, himg, hwf, hstg, hnG, hnV, env', hadd, ts3, rs', hinv5, hcm, hpre, hsrc5, S2, hS2a, hS2b, hS2c⟩ :=
    valueRow_sound (cfg := cfg) (st := (litRow cfg (pre3 st e eid) e eid).2.1) (env := envL) (E := E) (rec := rec) (e := e)
      (spP := st.sp) (nm := nm) (lps := lps) (tyS := tyS) (valS := valS) (ty := ty) (val := val) i4 hM hI
      (by rw [hix4, x_ix]; exact hR.ix.look)
      (by rw [hix4, x_ix, hc, recViewG_open]; exact hR.ix.kv)
      (by rw [hrs4, x_rs]; exact hR.rs)
      (by rw [hnat4]; intro h; rcases x_nat h with h | h; exact hR.nat h; rw [hR.rs] at h; exact h)
      hR.sp hv (by rw [hsrc4']; exact ⟨hty, hvl⟩) (by rw [hsrc4']; exact hts) (by rw [hsrc4']; exact hvs) hsb
      (lookClosed_of_admitsKT hA) hrow'
  have hS5 : (entryRow cfg st e eid).2.1 = (valueRow cfg (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).2.1 := hv2
  have hokS := valueRow_okS hrow'
  rw [hsrc4'] at hokS
  obtain ⟨k_rs, k_nat, k_sp, k_pr, k_on, k_er, c5, k_ix⟩ := valueCommit_keep' hcm
  have hnl := NotRoot.ne (x := nm) ⟨hnG, hnV⟩
  have hadd' : envL.addConst nm ci.toVConstant = some env' := by rw [← himg.1]; exact hadd
  refine ⟨envL, ci, env', hL, ?_, ?_, hstg, hnG, hnV, hadd, hokS, ?_, fun dq hdq hA2 => ?_⟩
  · rw [valTerms_of_valTV hv]; exact himg
  · rw [valTerms_of_valTV hv]; exact hwf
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
        have : ((valueRow cfg (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).2.1.cx cfg).projs r =
            (st.cx cfg).projs r := by
          show ((valueRow cfg (litRow cfg (pre3 st e eid) e eid).2.1 e st.sp nm lps tyS valS).2.1).projs[r]? = st.projs[r]?
          rw [k_pr, hproj4, x_pr]
        rw [← this]; exact h
      exact hR.projF r u fns h'
    · exact hbe.trans (hL.2.1.trans ((VEnv.addConst_le hadd).trans (le_addDq _ _)))

theorem templ_first {cfg : Cfg} {st : SwSt} {env : VEnv} {e : KDecl} {eid : Array Nat} (hinv : SwInv cfg st env)
    (hle : Core.coreEnv ≤ env) (hT : (templRow (preRow st e) e eid).1 = true) (hoff : st.litOn = false)
    (hne : (declLitsS st.ts.src e.decl eid).isEmpty = false) : TemplCore env := by
  unfold templRow at hT
  have hf : (!(preRow st e).litOn && !(declLitsS (preRow st e).ts.src e.decl eid).isEmpty) = true := by
    simp [preRow, hoff, hne]
  simp only [Bool.and_eq_true] at hT
  have h1 := hT.1
  rw [hf] at h1
  have h2 : templChk (preRow st e) = true := by simpa using h1
  exact templChk_sound (preRow_inv hinv e) hle h2

theorem templRow_free {s : SwSt} {e : KDecl} {eid : Array Nat} (h : (templRow s e eid).1 = true)
    (hl : (templRow s e eid).2.1.litOn = true) : (declNamesK e).all templFreeB = true := by
  unfold templRow at h hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h.2 with h2 | h2
  · simp only [] at hl; rw [h2] at hl; cases hl
  · exact h2

theorem litsEmpty_false_iff {s : SStore} {d : Declaration} {eid : Array Nat}
    (hmem : ∀ y, y ∈ declLitsS s d eid ↔ y ∈ declLits d) : (declLitsS s d eid).isEmpty = false ↔ declLits d ≠ [] := by
  constructor
  · intro h hn
    have : declLitsS s d eid = [] := by
      cases hl : declLitsS s d eid with
      | nil => rfl
      | cons a l => exact absurd ((hmem a).1 (by rw [hl]; simp)) (by rw [hn]; simp)
    rw [this] at h; cases h
  · intro h
    cases hl : declLitsS s d eid with
    | nil =>
      exfalso; apply h
      cases hd : declLits d with
      | nil => rfl
      | cons a l => exact absurd ((hmem a).2 (by rw [hd]; simp)) (by rw [hl]; simp)
    | cons a l => rfl

theorem valParts_defn {dv : DefinitionVal} {recs : List KRec} {eid : Array Nat} {nm : Name} {lps : List Name} {a b : Nat}
    (h : valParts ⟨.defnDecl dv, recs⟩ eid = some (nm, lps, a, b)) : nm = dv.name ∧ lps = dv.levelParams := by
  unfold valParts at h
  rcases h0 : eid[0]? with _ | x <;> rcases h1 : eid[1]? with _ | y <;> simp [h0, h1] at h
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem valParts_thm {dv : TheoremVal} {recs : List KRec} {eid : Array Nat} {nm : Name} {lps : List Name} {a b : Nat}
    (h : valParts ⟨.thmDecl dv, recs⟩ eid = some (nm, lps, a, b)) : nm = dv.name ∧ lps = dv.levelParams := by
  unfold valParts at h
  rcases h0 : eid[0]? with _ | x <;> rcases h1 : eid[1]? with _ | y <;> simp [h0, h1] at h
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem valParts_opaq {dv : OpaqueVal} {recs : List KRec} {eid : Array Nat} {nm : Name} {lps : List Name} {a b : Nat}
    (h : valParts ⟨.opaqueDecl dv, recs⟩ eid = some (nm, lps, a, b)) : nm = dv.name ∧ lps = dv.levelParams := by
  unfold valParts at h
  rcases h0 : eid[0]? with _ | x <;> rcases h1 : eid[1]? with _ | y <;> simp [h0, h1] at h
  exact ⟨h.1.symm, h.2.1.symm⟩


theorem lit_on_iff {E : List KDecl} {kL : Nat} {st : SwSt} {e : KDecl} {eid : Array Nat}
    (hon : st.litOn = true ↔ kL < E.length) (hk0 : E.length < kL → declLits e.decl = [])
    (hk1 : E.length = kL → declLits e.decl ≠ [])
    (hmem : ∀ y, y ∈ declLitsS st.ts.src e.decl eid ↔ y ∈ declLits e.decl) :
    (st.litOn || (!st.litOn && !(declLitsS st.ts.src e.decl eid).isEmpty)) = true ↔ kL < E.length + 1 := by
  have hne : (declLitsS st.ts.src e.decl eid).isEmpty = false ↔ declLits e.decl ≠ [] := by
    constructor
    · intro h hn
      have : declLitsS st.ts.src e.decl eid = [] := by
        cases hl : declLitsS st.ts.src e.decl eid with
        | nil => rfl
        | cons a l => exact absurd ((hmem a).1 (by rw [hl]; simp)) (by rw [hn]; simp)
      rw [this] at h; cases h
    · intro h
      cases hl : declLitsS st.ts.src e.decl eid with
      | nil =>
        exfalso; apply h
        cases hd : declLits e.decl with
        | nil => rfl
        | cons a l => exact absurd ((hmem a).2 (by rw [hd]; simp)) (by rw [hl]; simp)
      | cons a l => rfl
  cases hlo : st.litOn
  · simp only [Bool.false_or, Bool.not_false, Bool.true_and, Bool.not_eq_true']
    rw [hne]
    have hn : ¬ kL < E.length := fun h => by have := hon.2 h; rw [hlo] at this; cases this
    constructor
    · intro h
      by_cases hl : E.length < kL
      · exact absurd (hk0 hl) h
      · omega
    · intro h
      exact hk1 (by omega)
  · simp only [Bool.true_or, true_iff]
    have := hon.1 hlo
    omega

theorem valSpecS_safe {s : SStore} {sp : SpS} {d : Declaration} {n : Name} {a b : Nat}
    (h : valSpecS s sp d n a b = true) :
    (∀ v, d = .defnDecl v → v.safety = .safe) ∧ (∀ v, d = .opaqueDecl v → v.isUnsafe = false) := by
  unfold valSpecS at h
  simp only [Bool.and_eq_true] at h
  have h2 := h.2
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;> subst hv
  · dsimp only at h2
    cases hs : v.safety
    all_goals first | rfl | (rw [hs] at h2; exact absurd h2 (by decide))
  · dsimp only at h2
    simpa using h2

theorem entryRow_templ {cfg : Cfg} {st : SwSt} {e : KDecl} {eid : Array Nat} (h : (entryRow cfg st e eid).1 = true) :
    (templRow (preRow st e) e eid).1 = true := by
  revert h
  unfold entryRow
  intro h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem entry_templ {cfg : Cfg} {kL : Nat} {E : List KDecl} {st : SwSt} {env : VEnv} {e : KDecl} {eid : Array Nat}
    (hbase : cfg.base = Core.coreEnv) (hinv : SwInv cfg st env) (hbe : cfg.base ≤ env)
    (hon : st.litOn = true ↔ kL < E.length) (hk1 : E.length = kL → declLits e.decl ≠ [])
    (hmem : ∀ y, y ∈ declLitsS st.ts.src e.decl eid ↔ y ∈ declLits e.decl)
    (hrow : (entryRow cfg st e eid).1 = true) (hEk : E.length = kL) : TemplCore env := by
  have hoff : st.litOn = false := by
    cases hlo : st.litOn
    · rfl
    · exfalso; have := hon.1 hlo; omega
  exact templ_first hinv (hbase ▸ hbe) (entryRow_templ hrow) hoff ((litsEmpty_false_iff hmem).2 (hk1 hEk))


theorem value_entry {cfg : Cfg} {d : Dec} {kL : Nat} {E : List KDecl} {rec : List RBlock} {st : SwSt} {env : VEnv}
    {e : KDecl} {eid : Array Nat} {nm : Name} {lps : List Name} {tyS valS : Nat}
    (hP : PiInjK) (hbase : cfg.base = Core.coreEnv)
    (hR : Rr cfg d E st env rec) (hA : AdmitsKT cfg.axs cfg.base E env rec) (hF : Frame kL E env)
    (hcore : coreLikeB cfg.base e.decl = false) (hvp : valParts e eid = some (nm, lps, tyS, valS))
    (hrecs : e.recs = [])
    (hEid : ∀ a b ty val, eid[0]? = some a → eid[1]? = some b → valTV e.decl = some (ty, val) →
      st.ts.src.tm a = ty ∧ st.ts.src.tm b = val ∧ a < st.ts.src.size ∧ b < st.ts.src.size)
    (hon : st.litOn = true ↔ kL < E.length)
    (hk0 : E.length < kL → declLits e.decl = []) (hk1 : E.length = kL → declLits e.decl ≠ [])
    (hrow : (entryRow cfg st e eid).1 = true) :
    (E.length = kL → TemplCore env) ∧
    ∃ env', Rr cfg d (E ++ [e]) (entryRow cfg st e eid).2.1 env' rec ∧
      ((entryRow cfg st e eid).2.1.litOn = true ↔ kL < (E ++ [e]).length) ∧
      ((E.length + 1 = kL → TemplCore env') → AdmitsKT cfg.axs cfg.base (E ++ [e]) env' rec ∧ Frame kL (E ++ [e]) env') := by
  obtain ⟨hv1, hv2⟩ := entryRow_value cfg st e eid hcore hvp
  have hmem : ∀ y, y ∈ declLitsS st.ts.src e.decl eid ↔ y ∈ declLits e.decl :=
    declLitsS_mem hR.inv.src (fun a b ty' val' h0 h1 hv' => hEid a b ty' val' h0 h1 hv')
  have hT : (templRow (preRow st e) e eid).1 = true := by
    rw [hv1] at hrow; simp only [Bool.and_eq_true] at hrow; exact hrow.1
  have hbe : cfg.base ≤ env :=
    (AdmitsKT.steps (hbase ▸ hbase_coreEnv) hA).inv.le
  have hlitiff := lit_on_iff (eid := eid) hon hk0 hk1 hmem
  refine ⟨fun hEk => ?_, ?_⟩
  · have hoff : st.litOn = false := by
      cases hlo : st.litOn
      · rfl
      · exfalso; have := hon.1 hlo; omega
    exact templ_first hR.inv (hbase ▸ hbe) hT hoff ((litsEmpty_false_iff hmem).2 (hk1 hEk))
  obtain ⟨envL, ci, env', hL, himg, hwf, hstg, hnG, hnV, hadd, hokS, hon', hRr⟩ :=
    value_entry_core hP hbase hR hA hF hcore hvp hEid hk0 hrow
  have hlon : (templRow (preRow st e) e eid).2.1.litOn = true ↔ kL < E.length + 1 := hlitiff
  have hlit : ∀ n, n ∈ declNamesK e → E.length < kL ∧ declLits e.decl = [] ∨ kL ≤ E.length ∧ templFreeB n = true := by
    intro n hn
    by_cases hl : E.length < kL
    · exact Or.inl ⟨hl, hk0 hl⟩
    · refine Or.inr ⟨by omega, ?_⟩
      have := templRow_free hT (hlon.2 (by omega))
      exact List.all_eq_true.1 this n hn
  obtain ⟨hs1, hs2⟩ := valSpecS_safe hokS
  have hsl := hlitiff
  obtain ⟨dl, recs⟩ := e
  dsimp only at hrecs; subst hrecs
  rcases dl with v0 | dv | tv | ov | v1 | v2 | v3
  · simp [valParts] at hvp
  · obtain ⟨hnm, hlps⟩ := valParts_defn hvp
    subst hnm; subst hlps
    have hQ := lit_close_val_Q (dq := some ci.toDefEq) hF hadd
      ((hlit dv.name (by simp [declNamesK])).imp id (fun ⟨h, h'⟩ => ⟨h, himg.1 ▸ h'⟩))
    replace hwf : DefWF envL ci := hwf.resolve_right fun ⟨_, _, ⟨_, h⟩, _⟩ => nomatch h
    have hA2 := AdmitsKT.defn hA (hs1 dv rfl) himg hwf hadd hstg hL.1 hnG hQ
    refine ⟨addDq env' (some ci.toDefEq), hRr (some ci.toDefEq) rfl hA2, ?_, fun hTk => ?_⟩
    · rw [hon', List.length_append]; simpa using hsl
    · exact defn_step hA hF hL (hs1 dv rfl) himg hwf hadd himg.1 hstg hnG hnV (hlit dv.name (by simp [declNamesK])) hTk
  · obtain ⟨hnm, hlps⟩ := valParts_thm hvp
    subst hnm; subst hlps
    have hQ := lit_close_val_Q (dq := some ci.toDefEq) hF hadd
      ((hlit tv.name (by simp [declNamesK])).imp id (fun ⟨h, h'⟩ => ⟨h, himg.1 ▸ h'⟩))
    replace hwf : DefWF envL ci := hwf.resolve_right fun ⟨_, _, ⟨_, h⟩, _⟩ => nomatch h
    have hA2 := AdmitsKT.thm hA himg hwf hadd hstg hL.1 hnG hQ
    refine ⟨addDq env' (some ci.toDefEq), hRr (some ci.toDefEq) trivial hA2, ?_, fun hTk => ?_⟩
    · rw [hon', List.length_append]; simpa using hsl
    · exact thm_step hA hF hL himg hwf hadd himg.1 hstg hnG hnV (hlit tv.name (by simp [declNamesK])) hTk
  · obtain ⟨hnm, hlps⟩ := valParts_opaq hvp
    subst hnm; subst hlps
    have hQ := lit_close_val_Q (dq := none) hF hadd
      ((hlit ov.name (by simp [declNamesK])).imp id (fun ⟨h, h'⟩ => ⟨h, himg.1 ▸ h'⟩))
    replace hwf : DefWF envL ci ∨ AxWF cfg.axs ov envL ci :=
      hwf.imp_right fun ⟨hm, he, _, ht⟩ => ⟨hm, he.symm, ht⟩
    have hA2 := AdmitsKT.opaq hA (hs2 ov rfl) himg hwf hadd hstg hL.1 hnG hQ
    refine ⟨env', hRr none trivial hA2, ?_, fun hTk => ?_⟩
    · rw [hon', List.length_append]; simpa using hsl
    · exact opaq_step hA hF hL (hs2 ov rfl) himg hwf hadd himg.1 hstg hnG hnV (hlit ov.name (by simp [declNamesK])) hTk
  all_goals simp [valParts] at hvp

end Sgcheck.U.Sweep
