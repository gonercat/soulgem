module

public import Sgcheck.U.SweepRowsSound
public import Sgcheck.U.SpecPassEnv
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
public import Sgcheck.U.GenAdm

@[expose] public section

/-! # The plain row against the chain -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

structure RowEnv (cfg : Cfg) (st : SwSt) (envP env : VEnv) (E : List KDecl) (rec : List RBlock) (ds : List VDefEq) (d : Declaration) : Prop where
  inv : SwInv cfg st env
  P : PiInjK cfg.km
  PI : ∀ envX, CheckEnvKR cfg.km envX rec → ProjInj envX (st.cx cfg)
  A : (∃ ax, AdmitsKT cfg.km ax (baseU cfg.km.prof) E envP rec) ∧ LitsPre E d envP env
  bU : cfg.base = (baseU cfg.km.prof)
  Ix : IxInv cfg.base { st.ix with dq := .nil } ⟨E, reix cfg.base st.ix.con cfg.base, rec, ds⟩
  c : coreAt cfg.base = fun _ => true
  rs : st.rs = rec
  N : st.natIn = true → NatRec rec
  sb : cfg.srcBase ≤ st.ts.src.size
  base : cfg.base ≤ env

theorem RowEnv.T {cfg st envP env E rec ds d} (h : RowEnv cfg st envP env E rec ds d) : TypingEnvKR cfg.km env rec :=
  let ⟨ax, hA⟩ := h.A.1
  ⟨ax, E, envP, d, hA, h.A.2⟩

theorem RowEnv.M {cfg st envP env E rec ds d} (h : RowEnv cfg st envP env E rec ds d) : MetaK env := h.P.1 env ⟨rec, Or.inl h.T⟩

theorem RowEnv.I {cfg st envP env E rec ds d} (h : RowEnv cfg st envP env E rec ds d) : ProjInj env (st.cx cfg) := h.PI env (Or.inl h.T)

theorem RowEnv.look {cfg st envP env E rec ds d} (h : RowEnv cfg st envP env E rec ds d) : st.ix.look = defValOf E := h.Ix.look

theorem RowEnv.kv {cfg st envP env E rec ds d} (h : RowEnv cfg st envP env E rec ds d) :
    st.ix.kv cfg.km = recViewG cfg.km (coreAt cfg.base) E rec := by rw [h.c, recViewG_open]; exact h.Ix.kv

theorem envLE_withTypes {a b : VEnv} {blk : SBlock} {r1 r2 : VEnv} (h : EnvLE a b) (h1 : blk.withTypes a = some r1)
    (h2 : blk.withTypes b = some r2) (hn : ∀ x ∈ (typeConsts blk).map (·.1), NotRoot x) : EnvLE r1 r2 := by
  have cle := Checks.withTypes_cle blk h.cle h1 h2
  rw [BlockModel.withTypes_eq] at h1 h2
  refine ⟨fun {c ci} hc => cle c ci hc, fun s => ?_⟩
  obtain ⟨l1, l2, l3⟩ := h.lit s
  have e1 : ∀ n, n ∉ (typeConsts blk).map (·.1) → r1.constants n = a.constants n ∧ r2.constants n = b.constants n :=
    fun n hn' => ⟨addFold_frame h1 hn', addFold_frame h2 hn'⟩
  have hn1 : litName s ∉ (typeConsts blk).map (·.1) := fun hm => (hn _ hm).ne s |>.1 rfl
  have hn2 : litNameQ s ∉ (typeConsts blk).map (·.1) := fun hm => (hn _ hm).ne s |>.2.1 rfl
  have hn3 : litNameV s ∉ (typeConsts blk).map (·.1) := fun hm => (hn _ hm).ne s |>.2.2 rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [(e1 _ hn1).1, (e1 _ hn1).2]; exact l1
  · rw [(e1 _ hn2).1, (e1 _ hn2).2]; exact l2
  · rw [(e1 _ hn3).1, (e1 _ hn3).2]; exact l3


theorem addFold_get : ∀ (cs : List (Name × VConstant)) {env e : VEnv}, addFold env cs = some e →
    ∀ x ∈ cs, e.constants x.1 = some x.2
  | [], _, _, _, x, hx => nomatch hx
  | y :: rest, env, e, h, x, hx => by
    rw [addFold_cons] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨e1, h1, h2⟩ := h
    rcases List.mem_cons.1 hx with rfl | hm
    · have : e1.constants x.1 = some x.2 := by
        rw [Soulgem.addConst_constants h1]; simp
      exact addFold_le h2 this
    · exact addFold_get rest h2 x hm

theorem withTypes_get {blk : SBlock} {env envC : VEnv} (h : blk.withTypes env = some envC) :
    ∀ c ∈ typeConsts blk, envC.constants c.1 = some c.2 := by
  rw [BlockModel.withTypes_eq] at h
  exact addFold_get _ h


theorem withTypes_exists_of_le {a env envC : VEnv} (hle : EnvLE a env) {blk : SBlock}
    (h : blk.withTypes env = some envC) : ∃ r, blk.withTypes a = some r := by
  rw [BlockModel.withTypes_eq] at h ⊢
  obtain ⟨hab, -, -, -, hnd, -⟩ := addFold_spec h
  refine addFold_exists _ _ hnd (fun x hx => ?_)
  cases hc : a.constants x.1 with
  | none => rfl
  | some v => have := hle.cons hc; rw [hab x hx] at this; cases this


theorem hasLet_any_false {tys : List InductiveType}
    (h : tys.any (fun t => hasLet t.type || t.ctors.any fun c => hasLet c.type) = false) :
    (∀ t ∈ tys, hasLet t.type = false) ∧ ∀ t ∈ tys, ∀ c ∈ t.ctors, hasLet c.type = false := by
  have h' := List.any_eq_false.1 h
  refine ⟨fun t ht => ?_, fun t ht c hc => ?_⟩
  · have := h' t ht
    simp only [Bool.or_eq_true, not_or] at this
    simpa using this.1
  · have := h' t ht
    simp only [Bool.or_eq_true, not_or, List.any_eq_true, not_exists, not_and] at this
    simpa using this.2 c hc

theorem letPhase_sound {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {d : Declaration} (R : RowEnv cfg st envP env E rec ds d) {lps : List Name} {tys : List InductiveType} {blk : SBlock} {envC : VEnv}
    (hw : blk.withTypes env = some envC) (hnr : ∀ x ∈ (typeConsts blk).map (·.1), NotRoot x)
    (hMC : MetaK envC) (hI₁ : ProjInj envC (st.cx cfg)) (h : (letPhase cfg st lps tys blk).1 = true) :
    LetTyped cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) env rec lps blk tys ∧
      SwInv cfg { st with ts := (letPhase cfg st lps tys blk).2.1 } env ∧ cfg.srcBase ≤ (letPhase cfg st lps tys blk).2.1.src.size ∧
      StPre st.ts.u (letPhase cfg st lps tys blk).2.1.u ∧
      (st.ts.src.size = cfg.srcBase → SStore.Ext st.ts.src (letPhase cfg st lps tys blk).2.1.src ∧
        (letPhase cfg st lps tys blk).2.1.src.size = cfg.srcBase) := by
  have hinv := R.inv
  unfold letPhase at h ⊢
  by_cases hany : tys.any (fun t => hasLet t.type || t.ctors.any fun c => hasLet c.type) = true
  · simp only [hany, ite_true] at h ⊢
    obtain ⟨envS, hwS⟩ := withTypes_exists_of_le hinv.le hw
    generalize hf1 : trFold cfg.km.prof cfg.srcBase "let-typed" "LETTYPED" (letItems1 cfg st lps tys) st.ts = r1 at h ⊢
    obtain ⟨ok1, ts1, tr1⟩ := r1
    simp only [hwS] at h ⊢
    generalize hA : addTyAll ts1 st.cty (typeConsts blk) = rA at h ⊢
    obtain ⟨tsA, ctyA⟩ := rA
    simp only [] at h ⊢
    generalize hf2 : trFold cfg.km.prof cfg.srcBase "let-typed" "LETTYPED" (letItems2 (letTcxC cfg st lps envS ctyA) tys) tsA = r2 at h ⊢
    obtain ⟨ok2, ts2, tr2⟩ := r2
    simp only [Bool.and_eq_true] at h
    obtain ⟨hok1, hok2⟩ := h
    have hit1 : ∀ it ∈ letItems1 cfg st lps tys, ProjInj env it.2.1.u ∧ (it.2.1.natRec = true → NatRec it.2.1.recs) ∧
        CxOK env it.2.1.u st.ts.u ∧ EnvLE it.2.1.env env ∧ it.2.1.cl = false := by
      intro it hit
      obtain ⟨t, -, hh⟩ := List.mem_filterMap.1 hit
      split at hh
      · cases hh
        exact ⟨R.I, fun h => by show NatRec st.rs; rw [R.rs]; exact R.N h, hinv.cx, hinv.le, rfl⟩
      · cases hh
    unfold trFold at hf1
    have hf1' : (List.foldl (trStep cfg.km.prof cfg.srcBase "let-typed" "LETTYPED") (true, st.ts, #[]) (letItems1 cfg st lps tys)).1 = true := by
      rw [hf1]; exact hok1
    obtain ⟨hTr1, hso1, hs1, hsb1, hp1, hxs1⟩ := trFold_sound R.M (sb := cfg.srcBase) (key := "let-typed") (tag := "LETTYPED")
      (ts0 := st.ts) _ (true, st.ts, #[]) hit1 hinv.su hinv.src R.sb (StPre.refl _) hf1'
    rw [hf1] at hso1 hs1 hsb1 hp1 hxs1
    simp only [] at hso1 hs1 hsb1 hp1 hxs1
    have hx1 : CxOK env (cxOf st.cty st.defs st.rules st.etas st.kenv st.shapes st.famL cfg.cap st.projs) ts1.u := hinv.cx.pre hp1
    have hle : env ≤ envC := (addFold_spec (by rwa [BlockModel.withTypes_eq] at hw)).2.2.1
    obtain ⟨hcx2, hso2, hp2, hsrc2⟩ := cxOK_addTyAll hle (typeConsts blk) ts1 st.cty hx1 hso1 (withTypes_get hw)
    rw [hA] at hcx2 hso2 hp2 hsrc2
    have hit2 : ∀ it ∈ letItems2 (letTcxC cfg st lps envS ctyA) tys, ProjInj envC it.2.1.u ∧
        (it.2.1.natRec = true → NatRec it.2.1.recs) ∧ CxOK envC it.2.1.u tsA.u ∧ EnvLE it.2.1.env envC ∧ it.2.1.cl = false := by
      intro it hit
      obtain ⟨t, -, hh⟩ := List.mem_flatMap.1 hit
      obtain ⟨c, -, hh2⟩ := List.mem_filterMap.1 hh
      split at hh2
      · cases hh2
        exact ⟨fun {r u fns} hp => hI₁ hp, fun h => by show NatRec st.rs; rw [R.rs]; exact R.N h, hcx2,
          envLE_withTypes hinv.le hwS hw hnr, rfl⟩
      · cases hh2
    unfold trFold at hf2
    have hf2' : (List.foldl (trStep cfg.km.prof cfg.srcBase "let-typed" "LETTYPED") (true, tsA, #[])
        (letItems2 (letTcxC cfg st lps envS ctyA) tys)).1 = true := by rw [hf2]; exact hok2
    have hsA : tsA.src.Inv := by rw [hsrc2]; exact hs1
    have hsbA : cfg.srcBase ≤ tsA.src.size := by rw [hsrc2]; exact hsb1
    obtain ⟨hTr2, hso3, hs3, hsb3, hp3, hxs3⟩ := trFold_sound hMC (sb := cfg.srcBase) (key := "let-typed") (tag := "LETTYPED")
      (ts0 := tsA) _ (true, tsA, #[]) hit2 hso2 hsA hsbA (StPre.refl _) hf2'
    rw [hf2] at hso3 hs3 hsb3 hp3 hxs3
    simp only [] at hso3 hs3 hsb3 hp3 hxs3
    refine ⟨⟨fun t ht hl => ?_, fun envC' hw' t ht c hc hl => ?_⟩, hinv.of_ts hso3 hs3 (hp1.trans (hp2.trans hp3)), hsb3, hp1.trans (hp2.trans hp3), fun hz => ?_⟩
    · obtain ⟨img, hk⟩ := hTr1 (t.name, st.tcx cfg lps, t.type) (List.mem_filterMap.2 ⟨t, ht, by rw [ite_eq_left hl]⟩)
      have hk' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] t.type img := hk
      rw [R.look, R.kv, R.rs] at hk'
      exact ⟨img, hk'⟩
    · have hce : envC' = envC := Option.some.inj (hw'.symm.trans hw)
      rw [hce]
      obtain ⟨img, hk⟩ := hTr2 (c.name, letTcxC cfg st lps envS ctyA, c.type) (List.mem_flatMap.2 ⟨t, ht, List.mem_filterMap.2 ⟨c, hc, by rw [ite_eq_left hl]⟩⟩)
      have hk' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) envC st.rs lps lps.length [] [] c.type img := hk
      rw [R.look, R.kv, R.rs] at hk'
      exact ⟨img, hk'⟩
    · have e1 := hxs1 (SStore.Ext.refl _) hz
      have e3 := hxs3 (SStore.Ext.refl _) (by rw [hsrc2]; exact e1.2)
      exact ⟨e1.1.trans (by rw [← hsrc2]; exact e3.1), e3.2⟩
  · have hf : tys.any (fun t => hasLet t.type || t.ctors.any fun c => hasLet c.type) = false := by simpa using hany
    simp only [hf, Bool.false_eq_true, ite_false]
    obtain ⟨h1, h2⟩ := hasLet_any_false hf
    refine ⟨⟨fun t ht hl => ?_, fun _ _ t ht c hc hl => ?_⟩, hinv, R.sb, StPre.refl _, fun hz => ⟨SStore.Ext.refl _, hz⟩⟩
    · simp [h1 t ht] at hl
    · simp [h2 t ht c hc] at hl


/-! ## The generated declarations typed at their stages by U -/

theorem _root_.Sgcheck.U.Typed.append {a b c : VEnv} {gs hs : List Gen} (h1 : Typed a gs b) (h2 : Typed b hs c) : Typed a (gs ++ hs) c := by
  induction h1 with
  | nil => exact h2
  | const hw ha _ ih => exact .const hw ha (ih h2)
  | rule hw _ ih => exact .rule hw (ih h2)

theorem genConsts_ok_mono {cfg : Cfg} {st : SwSt} {shapes : Std.HashMap Name Search.RecShape} {kind : String} :
    ∀ (cs : List (Name × VConstant)) (g : GenSt), (genConsts cfg st shapes kind g cs).ok = true → g.ok = true := by
  intro cs
  induction cs with
  | nil => intro g h; exact h
  | cons c cs ih =>
    intro g h
    have := ih _ h
    simp only [genConstStep, Bool.and_eq_true] at this
    exact this.1

theorem genConstOk_wf {env : VEnv} {rec : List RBlock} (hP : PiInjK km) {cx : Cx} {ts : TSt} {ci : VConstant}
    (hE : CheckEnvKR km env rec) (hI : ProjInj env cx) (hx : CxOK env cx ts.u) (hso : SOk ts.u)
    (h : genConstOk ts cx ci = true) : ci.WF env := by
  have hx' : CxOK env cx (fresh ts).u := hx.pre ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  exact (uOracle_sound hP ⟨rec, hE⟩ hI hx' (hso.fresh env ci.uvars)).isType h

theorem genConsts_sound {cfg : Cfg} {st : SwSt} {rec : List RBlock} (hP : PiInjK cfg.km)
    (PI : ∀ envX, CheckEnvKR cfg.km envX rec → ProjInj envX (st.cx cfg)) {shapes : Std.HashMap Name Search.RecShape}
    {kind : String} {gensAll : List Gen} {env₂ : VEnv}
    (hSt : ∀ done envX, done <+: gensAll → Typed env₂ done envX → CheckEnvKR cfg.km envX rec) :
    ∀ (cs : List (Name × VConstant)) (g : GenSt) (done : List Gen) {envS envE : VEnv},
    Typed env₂ done envS → done ++ constGens cs <+: gensAll → addFold envS cs = some envE →
    CxOK envS (st.cxL cfg g.cty shapes st.rules st.etas) g.ts.u → SOk g.ts.u → g.ts.src.Inv →
    (genConsts cfg st shapes kind g cs).ok = true →
    Typed envS (constGens cs) envE ∧
      CxOK envE (st.cxL cfg (genConsts cfg st shapes kind g cs).cty shapes st.rules st.etas)
        (genConsts cfg st shapes kind g cs).ts.u ∧
      SOk (genConsts cfg st shapes kind g cs).ts.u ∧ (genConsts cfg st shapes kind g cs).ts.src.Inv ∧
      StPre g.ts.u (genConsts cfg st shapes kind g cs).ts.u ∧
      (genConsts cfg st shapes kind g cs).ts.src = g.ts.src := by
  intro cs
  induction cs with
  | nil =>
    intro g done envS envE hT hpre hA hx hso hs hok
    simp only [addFold, List.foldlM_nil] at hA
    cases hA
    exact ⟨.nil, hx, hso, hs, StPre.refl _, rfl⟩
  | cons c cs ih =>
    intro g done envS envE hT hpre hA hx hso hs hok
    rw [addFold_cons] at hA
    simp only [Option.bind_eq_some_iff] at hA
    obtain ⟨envY, hY, hA'⟩ := hA
    have hok' := genConsts_ok_mono cs _ hok
    have hokI : genConstOk g.ts (st.cxL cfg g.cty shapes st.rules st.etas) c.2 = true := by
      simp only [genConstStep, Bool.and_eq_true] at hok'
      exact hok'.2
    have hpre1 : done <+: gensAll := (List.prefix_append done (constGens (c :: cs))).trans hpre
    have hCh := hSt done envS hpre1 hT
    have hI : ProjInj envS (st.cxL cfg g.cty shapes st.rules st.etas) := fun {r u fns} hp => PI _ hCh hp
    have hwf := genConstOk_wf hP hCh hI hx hso hokI
    have hle : envS ≤ envY := VEnv.addConst_le hY
    have hc : envY.constants c.1 = some c.2 := by rw [Soulgem.addConst_constants hY]; simp
    obtain ⟨h1, h2, h3, h4⟩ := cxOK_addTyTS hle
      (show CxOK envS (cxOf g.cty st.defs st.rules st.etas st.kenv shapes st.famL cfg.cap st.projs) g.ts.u from hx) hso hc
    have hT' : Typed env₂ (done ++ [.const c.1 c.2]) envY := hT.append (.const hwf hY .nil)
    have hpre' : (done ++ [.const c.1 c.2]) ++ constGens cs <+: gensAll := by
      simpa [constGens, List.append_assoc] using hpre
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih (genConstStep cfg st shapes kind g c) _ hT' hpre' hA' h1 h2
      (by rw [h4] at *; exact hs) hok
    exact ⟨.const hwf hY r1, r2, r3, r4, h3.trans r5, r6.trans h4⟩


theorem genRuleOk_wf {env : VEnv} {rec : List RBlock} (hP : PiInjK km) {cx : Cx} {ts : TSt} {dq : VDefEq}
    (hE : CheckEnvKR km env rec) (hI : ProjInj env cx) (hx : CxOK env cx ts.u) (hso : SOk ts.u)
    (h : genRuleOk ts cx dq = true) : dq.WF env := by
  have hx' : CxOK env cx (fresh ts).u := hx.pre ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have hS := uOracle_sound hP ⟨rec, hE⟩ hI hx' (hso.fresh env dq.uvars)
  simp only [genRuleOk, Bool.and_eq_true] at h
  exact ⟨hS.hasType h.1, hS.hasType h.2⟩

theorem genRules_ok_all {kind : String} {ts : TSt} {pcx : Cx} :
    ∀ (dqs : List VDefEq) (p : Bool × Tr), (dqs.foldl (genRuleStep kind ts pcx) p).1 = true →
      p.1 = true ∧ ∀ dq ∈ dqs, genRuleOk ts pcx dq = true := by
  intro dqs
  induction dqs with
  | nil => intro p h; exact ⟨h, fun _ h => nomatch h⟩
  | cons d ds ih =>
    intro p h
    obtain ⟨h1, h2⟩ := ih _ h
    simp only [genRuleStep, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun dq hdq => ?_⟩
    rcases List.mem_cons.1 hdq with rfl | hm
    · exact h1.2
    · exact h2 dq hm

theorem genRules_sound {env : VEnv} {rec : List RBlock} (hP : PiInjK km) {cx : Cx} {ts : TSt} {kind : String}
    (hE : CheckEnvKR km env rec) (hI : ProjInj env cx) (hx : CxOK env cx ts.u) (hso : SOk ts.u)
    {dqs : List VDefEq} (h : (genRules kind ts cx dqs).1 = true) :
    Typed env (ruleGens dqs) (dqs.foldl VEnv.addDefEq env) := by
  have hall := (genRules_ok_all dqs _ h).2
  have key : ∀ (ds : List VDefEq) (e : VEnv), env ≤ e → (∀ dq ∈ ds, dq.WF env) → Typed e (ruleGens ds) (ds.foldl VEnv.addDefEq e) := by
    intro ds
    induction ds with
    | nil => intro e _ _; exact .nil
    | cons d ds ih =>
      intro e hle hw
      exact .rule (VDefEq.WF.mono hle (hw d (List.mem_cons_self ..)))
        (ih _ (hle.trans (VEnv.addDefEq_le ..)) (fun dq hq => hw dq (List.mem_cons_of_mem _ hq)))
  exact key dqs env VEnv.LE.rfl (fun dq hq => genRuleOk_wf hP hE hI hx hso (hall dq hq))


/-! ## The plain row's Spec check at the chain's environment -/

theorem pinEq_map_mono {tr tr' : List Name → Expr → Option VExpr} (h : ∀ Us x r, tr Us x = some r → tr' Us x = some r)
    {Us : List Name} {x : Expr} {v : VExpr} (hp : pinEq ((tr Us x).map annNorm) v = true) :
    pinEq ((tr' Us x).map annNorm) v = true :=
  pinEq_mono (fun y hy => by
    cases hh : tr Us x with
    | none => rw [hh] at hy; cases hy
    | some r => rw [hh] at hy; rw [h _ _ _ hh]; exact hy) hp

theorem recPinG_mono {m : KMode} {tr tr' : List Name → Expr → Option VExpr} (h : ∀ Us x r, tr Us x = some r → tr' Us x = some r)
    {b : SBlock} {recs : List KRec} {uv : Nat} {f : VExpr → VExpr} (hb : recPinG m tr b recs uv f hd = true) :
    recPinG m tr' b recs uv f hd = true := by
  unfold recPinG at hb ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hb ⊢
  obtain ⟨hh, h3⟩ := hb
  refine ⟨hh, fun r hr => ?_⟩
  have h4 := h3 r hr
  cases hf : (List.range b.ntypes).find? (fun d => r.name == b.recName d) with
  | none => rw [hf] at h4; cases h4
  | some d =>
    rw [hf] at h4
    simp only [Bool.and_eq_true, List.all_eq_true] at h4 ⊢
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h4
    refine ⟨⟨⟨⟨a1, a2⟩, pinEq_map_mono h a3⟩, a4⟩, fun q hq => ?_⟩
    have a6 := a5 q hq
    cases hq' : r.rules[q]? with
    | none => rw [hq'] at a6; cases a6
    | some w =>
      obtain ⟨cn, nf, rhs⟩ := w
      rw [hq'] at a6
      simp only [Bool.and_eq_true] at a6 ⊢
      exact ⟨a6.1, pinEq_map_mono h a6.2⟩

theorem recPinB_mono {tr tr' : List Name → Expr → Option VExpr} (h : ∀ Us x r, tr Us x = some r → tr' Us x = some r)
    {tys : List InductiveType} {nps : Nat} {b : SBlock} {recs : List KRec} (hb : recPinB km tr tys nps b recs = true) :
    recPinB km tr' tys nps b recs = true := by
  unfold recPinB at hb ⊢
  split at hb
  · rw [ite_eq_left ‹_›]; exact recPinG_mono h hb
  · rw [ite_eq_right ‹_›]; exact recPinG_mono h hb

theorem plainSpecB_mono {km : Soulgem.SpecK.KMode} {senv genv : VEnv} (h : EnvLE senv genv) (n : Nat) (ix : Ix) (sp : SpS) (rs : List RBlock)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) (b : SBlock)
    (hb : plainSpecB km n ix sp senv rs lps nps tys recs b = true) : plainSpecB km n ix sp genv rs lps nps tys recs b = true := by
  unfold plainSpecB plainPinT at hb ⊢
  simp only [Bool.and_eq_true] at hb ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
  exact ⟨⟨⟨⟨h1, recPinB_mono (fun _ _ _ ht => trF_mono_env h ht) h2⟩, h3⟩, h4⟩, h5⟩


/-! ## No hidden projections -/

theorem piCtor_none_of_piGen {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {r : RBlock} (h : piGen kp tys r = []) :
    ∀ j < r.nuser, r.b.piCtor? kp j = none := by
  intro j hj
  unfold piGen at h
  have h1 := List.flatMap_eq_nil_iff.1 h j (List.mem_range.2 hj)
  cases hc : r.b.piCtor? kp j with
  | none => rfl
  | some c =>
    rw [hc] at h1
    simp only [] at h1
    have hne : c.fields ≠ [] := by
      have hp : (r.b.smallCtor? kp j).filter (fun c => c.fields.any fun f => !f.sort.isAlwaysZero) = some c := hc
      rw [Option.filter_eq_some_iff] at hp
      intro he
      have := hp.2
      simp [he] at this
    have h2 : (constGens (r.piConsts (piNames r j) j c)) = [] := by
      have := List.append_eq_nil_iff.1 h1
      exact (List.append_eq_nil_iff.1 this.1).1
    unfold constGens RBlock.piConsts at h2
    have := List.map_eq_nil_iff.1 h2
    have := List.map_eq_nil_iff.1 this
    simp only [List.range_eq_nil] at this
    exact absurd (List.length_eq_zero_iff.1 this) hne

theorem piEnvK_nil {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {r : RBlock} (h : piGen kp tys r = []) (env : VEnv) :
    piEnvK kp tys r env = some env := by
  have hn := piCtor_none_of_piGen h
  unfold piEnvK
  have : ∀ (l : List Nat), (∀ j ∈ l, j < r.nuser) → l.foldlM (fun env j => match r.b.piCtor? kp j with
    | none => some env
    | some c => do
      if (List.range c.fields.length).any fun i => decide (piNames r j i ∈ r.restoredNames) then none else
      let env ← r.addPiProj (piNames r j) j c env
      if !isRecTys tys && r.b.nonRec && (r.b.types[j]!).indices.isEmpty then
        some (env.addDefEq (r.b.etaRulePM (piNames r j) j c))
      else some env) env = some env := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ih =>
      intro hl
      simp only [List.foldlM_cons, hn j (hl j (List.mem_cons_self ..))]
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  exact this _ (fun j hj => List.mem_range.1 hj)


/-! ## The plain block at the chain: names, the block's environments, well-formedness -/

theorem plain_chain {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {d : Declaration} (R : RowEnv cfg st envP env E rec ds d) {b : SBlock}
    (hN : namesAbsentB st.ix cfg.base ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)) = true)
    (hD : namesNodupB ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)) = true)
    (hW : checkWFU b st.env (st.cx cfg) (fresh st.ts).u = true) :
    ∃ env' env₁ env₂, b.add cfg.km.prof env = some env' ∧ b.withTypes env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
      b.WF env ∧ CheckEnvKR cfg.km env₁ rec := by
  have hinv := R.inv
  have habs := absent_of_check hinv.dom hN
  have hnd : ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)).Nodup := by simpa [namesNodupB] using hD
  obtain ⟨env', hadd⟩ := plain_add_exists b env hnd habs
  obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  have hwf : b.WF env := by
    have hE : TypingEnvK cfg.km env := ⟨rec, R.T⟩
    have hcx : CxOK env (st.cx cfg) (fresh st.ts).u := hinv.cx.pre ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    refine checkWFU_sound' R.P hE R.I (fun env₁ hw hT => ?_) hcx (hinv.su.fresh env b.uvars)
      (checkWFU_mono b hinv.le.cle (st.cx cfg) _ h1 hW)
    have hw' : b.withTypes env = some env₁ := by
      simpa [typeConstsOf, SBlock.withTypes, List.foldlM_map] using hw
    exact fun {r u fns} hp => R.PI env₁ (Or.inr (Or.inl ⟨env, b, R.T, hT, hw'⟩)) hp
  refine ⟨_, e1, e2, hadd, h1, h2, hwf, Or.inr (Or.inl ⟨env, b, R.T, fun t ht => ?_, h1⟩)⟩
  let ⟨u, hu⟩ := (hwf.types t ht).2
  exact ⟨u, hu.hasType.1⟩


theorem EnvLE.tyLE {a b : VEnv} (h : EnvLE a b) (sm : Name → Bool) : TyLE (typeOfEnvV sm a) (typeOfEnvV sm b) :=
  ⟨fun c => h.ty _ c, fun s => h.typeOf_lit _ s⟩

theorem SwInv.le_chain {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) (hb : cfg.base ≤ env) :
    st.env ≤ env := by
  refine ⟨fun hc => h.le.cons hc, fun hd => ?_⟩
  rw [h.envEq] at hd
  exact hb.2 hd

theorem plain_prem {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {b : SBlock}
    (R : RowEnv cfg st envP env E rec ds (.inductDecl lps nps tys false)) (hsp : spP.Inv E)
    (hbk : buildK cfg.km.prof linkFuel st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small st.env) st.rs lps nps tys = some b)
    (hS : plainSpecB cfg.km linkFuel st.ix spP st.env st.rs lps nps tys recs b = true)
    (hN : namesAbsentB st.ix cfg.base ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)) = true)
    (hD : namesNodupB ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)) = true)
    (hV : ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)).all (!isLitVB ·) = true)
    (hW : checkWFU b st.env (st.cx cfg) (fresh st.ts).u = true)
    (hL : (letPhase cfg st lps tys b).1 = true) (hRef : plainRefusedB cfg.km.prof tys b = true) :
    ∃ env' env₁ env₂, (∃ ax, AdmitsKT cfg.km ax (baseU cfg.km.prof) E envP rec) ∧
      PlainPrem cfg.km (baseU cfg.km.prof) E envP env env' (plainEnvK cfg.km.prof tys b env') rec lps nps tys recs linkFuel b ∧
      b.add cfg.km.prof env = some env' ∧ b.withTypes env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
      CheckEnvKR cfg.km env₁ rec ∧
      SwInv cfg { st with ts := (letPhase cfg st lps tys b).2.1 } env ∧
      cfg.srcBase ≤ (letPhase cfg st lps tys b).2.1.src.size ∧ StPre st.ts.u (letPhase cfg st lps tys b).2.1.u ∧
      (st.ts.src.size = cfg.srcBase → SStore.Ext st.ts.src (letPhase cfg st lps tys b).2.1.src ∧
        (letPhase cfg st lps tys b).2.1.src.size = cfg.srcBase) := by
  have hinv := R.inv
  obtain ⟨env', env₁, env₂, hadd, hw1, hw2, hwf, hCE⟩ := plain_chain R hN hD hW
  have hA := R.A.1; have hLP := R.A.2
  have hc : coreAt (baseU cfg.km.prof) = fun _ => true := by rw [← R.bU]; exact R.c
  have hIx : IxInv (baseU cfg.km.prof) { st.ix with dq := .nil } ⟨E, reix cfg.base st.ix.con cfg.base, rec, ds⟩ := by rw [← R.bU]; exact R.Ix
  have hbk' : buildK cfg.km.prof linkFuel st.ix.look (st.ix.kv cfg.km) (typeOfEnvV (st.ix.kv cfg.km).small env) rec lps nps tys = some b := by
    rw [← R.rs] at *
    exact (buildK_monoT linkFuel st.ix.look (st.ix.kv cfg.km) (hinv.le.tyLE _) st.rs lps nps tys).le b hbk
  have hbE : buildE cfg.km (coreAt (baseU cfg.km.prof)) linkFuel E env rec lps nps tys = some b := by
    rw [hc]; exact (hIx.buildK_env env lps nps tys).symm.trans hbk'
  have hS' : plainSpecB cfg.km linkFuel st.ix spP env rec lps nps tys recs b = true := by
    rw [← R.rs]; exact plainSpecB_mono hinv.le _ _ _ _ _ _ _ _ _ hS
  obtain ⟨hnn, hpin, hu, hst, hnames⟩ := plainSpecB_sound_env hIx env hsp hc hS'
  have hnames' : ∀ x ∈ (typeConsts b).map (·.1), NotRoot x := fun x hx =>
    ⟨hnames x (by simp only [List.map_append, List.mem_append]; exact .inl (.inl hx)),
      by simpa using List.all_eq_true.1 hV x (by simp only [List.map_append, List.mem_append]; exact .inl (.inl hx))⟩
  have hMC : MetaK env₁ := R.P.1 env₁ ⟨rec, hCE⟩
  have hI₁ : ProjInj env₁ (st.cx cfg) := fun {r u fns} hp => R.PI env₁ hCE hp
  obtain ⟨hlet, hinv1, hsb1, hpl, hxl⟩ := letPhase_sound R hw1 hnames' hMC hI₁ hL
  have hlet' : LetTyped cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt (baseU cfg.km.prof)) E rec) env rec lps b tys := by rw [← R.bU]; exact hlet
  refine ⟨env', env₁, env₂, hA, ⟨hbE, hnn, hwf, hadd, hpin, hlet', hu, hst, hLP, hnames, ?_⟩, hadd, hw1, hw2, hCE,
    hinv1, hsb1, hpl, hxl⟩
  have := piEnvK_nil (plainRefusedB_sound hRef).2 (plainEnvK cfg.km.prof tys b env')
  exact this

theorem cxOf_ds_slot (cty defs etas kenv shapes fams cap projs) (rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat))))
    (h : Name) (slot : Option (Nat × Nat × Nat)) (n : Name) :
    (cxOf cty defs (rules.insert h ((rules.getD h #[]).push slot)) etas kenv shapes fams cap projs).ds n =
      (cxOf cty defs rules etas kenv shapes fams cap projs).ds n ∨
    ((n = .num (.str h "_rule") (rules.getD h #[]).size ∨ n = .num (.str h "_iota") (rules.getD h #[]).size) ∧
      (cxOf cty defs (rules.insert h ((rules.getD h #[]).push slot)) etas kenv shapes fams cap projs).ds n = slot) := by
  simp only [cxOf]
  split
  · rename_i r i
    by_cases hr : h = r
    · subst hr
      by_cases hi : i = (rules.getD h #[]).size
      · right; subst hi
        simp
      · left
        simp [Array.getElem?_push, hi]
    · left
      simp [Std.HashMap.getD_insert, hr]
  · rename_i r i
    by_cases hr : h = r
    · subst hr
      by_cases hi : i = (rules.getD h #[]).size
      · right; subst hi
        simp
      · left
        simp [Array.getElem?_push, hi]
    · left
      simp [Std.HashMap.getD_insert, hr]
  · left; rfl
  · left; rfl

theorem cxOf_ds_eta (cty defs rules kenv shapes fams cap projs) (etas : Std.HashMap Name (Nat × Nat × Nat))
    (k : Name) (w : Nat × Nat × Nat) (n : Name) :
    (cxOf cty defs rules (etas.insert k w) kenv shapes fams cap projs).ds n =
      (cxOf cty defs rules etas kenv shapes fams cap projs).ds n ∨
    (n = .str k "_eta" ∧ (cxOf cty defs rules (etas.insert k w) kenv shapes fams cap projs).ds n = some w) := by
  simp only [cxOf]
  split
  · left; rfl
  · left; rfl
  · rename_i k'
    by_cases hk : k = k'
    · subst hk; right; simp
    · left; simp [Std.HashMap.getElem?_insert, hk]
  · left; rfl

theorem cxOK_slot {env : VEnv} {cty defs rules etas kenv shapes fams cap projs} {st st1 : St}
    (hx : CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) st) (hp : StPre st st1)
    (h : Name) (slot : Option (Nat × Nat × Nat))
    (hs : ∀ w, slot = some w → w.2.1 < st1.s.size ∧ w.2.2 < st1.s.size ∧ ∃ df, env.defeqs df ∧ df.uvars = w.1 ∧
      st1.s.tm w.2.1 = (fun _ _ => normLvE df.lhs) ∧ st1.s.tm w.2.2 = (fun _ _ => normLvE df.rhs) ∧
      Det env w.1 (lamSplit df.lhs).1 (lamSplit df.lhs).2) :
    CxOK env (cxOf cty defs (rules.insert h ((rules.getD h #[]).push slot)) etas kenv shapes fams cap projs) st1 := by
  have hx' := hx.pre hp
  refine ⟨fun {n u t} hn => hx'.cty hn, fun {n u l r} hn => ?_, fun {r q u l rr} hn => ?_,
    fun {r u fns} hn => hx'.projs hn, hx'.fams, hx'.zero, hx'.succ, hx'.btrue, hx'.dbl⟩
  · rcases cxOf_ds_slot cty defs etas kenv shapes fams cap projs rules h slot n with h1 | ⟨-, h1⟩
    · rw [h1] at hn; exact hx'.ds hn
    · rw [h1] at hn
      obtain ⟨hl, hr, df, hd, hu, htl, htr, -⟩ := hs _ hn
      exact ⟨hl, hr, df, hd, hu, htl, htr⟩
  · rcases cxOf_ds_slot cty defs etas kenv shapes fams cap projs rules h slot (Search.iotaName r q) with h1 | ⟨-, h1⟩
    · rw [h1] at hn; exact hx'.iota hn
    · rw [h1] at hn
      obtain ⟨hl, hr, df, hd, hu, htl, htr, hdet⟩ := hs _ hn
      exact ⟨df, hd, hu, htl, htr, hdet⟩

theorem cxOK_eta {env : VEnv} {cty defs rules etas kenv shapes fams cap projs} {st st1 : St}
    (hx : CxOK env (cxOf cty defs rules etas kenv shapes fams cap projs) st) (hp : StPre st st1)
    (k : Name) (w : Nat × Nat × Nat)
    (hs : w.2.1 < st1.s.size ∧ w.2.2 < st1.s.size ∧ ∃ df, env.defeqs df ∧ df.uvars = w.1 ∧
      st1.s.tm w.2.1 = (fun _ _ => normLvE df.lhs) ∧ st1.s.tm w.2.2 = (fun _ _ => normLvE df.rhs)) :
    CxOK env (cxOf cty defs rules (etas.insert k w) kenv shapes fams cap projs) st1 := by
  have hx' := hx.pre hp
  refine ⟨fun {n u t} hn => hx'.cty hn, fun {n u l r} hn => ?_, fun {r q u l rr} hn => ?_,
    fun {r u fns} hn => hx'.projs hn, hx'.fams, hx'.zero, hx'.succ, hx'.btrue, hx'.dbl⟩
  · rcases cxOf_ds_eta cty defs rules kenv shapes fams cap projs etas k w n with h1 | ⟨-, h1⟩
    · rw [h1] at hn; exact hx'.ds hn
    · rw [h1] at hn
      obtain rfl := Option.some.inj hn
      exact ⟨hs.1, hs.2.1, hs.2.2⟩
  · rcases cxOf_ds_eta cty defs rules kenv shapes fams cap projs etas k w (Search.iotaName r q) with h1 | ⟨h0, -⟩
    · rw [h1] at hn; exact hx'.iota hn
    · simp [Search.iotaName] at h0


theorem internPair_spec {ts : TSt} (h : SOk ts.u) (dq : VDefEq) :
    SOk (internPair ts dq).2.2.u ∧ StPre ts.u (internPair ts dq).2.2.u ∧ (internPair ts dq).2.2.src = ts.src ∧
    (∀ a, (internPair ts dq).1 = .ok a → a < (internPair ts dq).2.2.u.s.size ∧
      (internPair ts dq).2.2.u.s.tm a = (fun _ _ => normLvE dq.lhs)) ∧
    (∀ a, (internPair ts dq).2.1 = .ok a → a < (internPair ts dq).2.2.u.s.size ∧
      (internPair ts dq).2.2.u.s.tm a = (fun _ _ => normLvE dq.rhs)) := by
  obtain ⟨jl, ts1, h1⟩ := runTM_ofV ts dq.lhs
  obtain ⟨jr, ts2, h2⟩ := runTM_ofV ts1 dq.rhs
  obtain ⟨s1, p1, j1, t1, c1⟩ := sok_ofV_run h h1
  obtain ⟨s2, p2, j2, t2, c2⟩ := sok_ofV_run s1 h2
  have e : internPair ts dq = (.ok jl, .ok jr, ts2) := by simp only [internPair, h1, h2]
  rw [e]
  refine ⟨s2, p1.trans p2, c2.trans c1, fun a ha => ?_, fun a ha => ?_⟩
  · obtain rfl : jl = a := Except.ok.inj ha
    exact ⟨Nat.lt_of_lt_of_le j1 p2.1, by rw [p2.2 _ j1]; exact t1⟩
  · obtain rfl : jr = a := Except.ok.inj ha
    exact ⟨j2, t2⟩

theorem iotaSlots_sound {envR envF : VEnv} {cty defs etas kenv shapes fams cap projs} {dqs : List VDefEq}
    (hdf : ∀ dq ∈ dqs, envF.defeqs dq)
    (hdet : ∀ dq ∈ dqs, detB envR dq = true → Det envF dq.uvars (lamSplit dq.lhs).1 (lamSplit dq.lhs).2) :
    ∀ (p : TSt × Std.HashMap Name (Array (Option (Nat × Nat × Nat))) × Tr),
    CxOK envF (cxOf cty defs p.2.1 etas kenv shapes fams cap projs) p.1.u → SOk p.1.u →
    CxOK envF (cxOf cty defs (dqs.foldl (iotaStep envR) p).2.1 etas kenv shapes fams cap projs) (dqs.foldl (iotaStep envR) p).1.u ∧
      SOk (dqs.foldl (iotaStep envR) p).1.u ∧ StPre p.1.u (dqs.foldl (iotaStep envR) p).1.u ∧
      (dqs.foldl (iotaStep envR) p).1.src = p.1.src := by
  induction dqs with
  | nil => intro p hx hso; exact ⟨hx, hso, StPre.refl _, rfl⟩
  | cons dq dqs ih =>
    intro p hx hso
    simp only [List.foldl_cons]
    obtain ⟨s1, p1, c1, hl, hr⟩ := internPair_spec hso dq
    have hstep : CxOK envF (cxOf cty defs (iotaStep envR p dq).2.1 etas kenv shapes fams cap projs)
        (iotaStep envR p dq).1.u := by
      unfold iotaStep
      generalize hI : internPair p.1 dq = q at hl hr s1 p1 c1 ⊢
      obtain ⟨l, r, ts2⟩ := q
      simp only [] at hl hr s1 p1 c1 ⊢
      refine cxOK_slot hx p1 _ _ fun w hw => ?_
      unfold ruleSlotP at hw
      cases l with
      | error _ => simp at hw
      | ok l =>
        cases r with
        | error _ => simp at hw
        | ok r =>
          simp only [] at hw
          split at hw
          · rename_i hd
            have hw' : some (dq.uvars, l, r) = some w := hw
            have hw'' : (dq.uvars, l, r) = w := Option.some.inj hw'
            subst hw''
            obtain ⟨hl1, hl2⟩ := hl l rfl
            obtain ⟨hr1, hr2⟩ := hr r rfl
            exact ⟨hl1, hr1, dq, hdf dq (List.mem_cons_self ..), rfl, hl2, hr2, hdet dq (List.mem_cons_self ..) hd⟩
          · simp at hw
    have := ih (fun d hd => hdf d (List.mem_cons_of_mem _ hd)) (fun d hd => hdet d (List.mem_cons_of_mem _ hd))
      (iotaStep envR p dq) hstep (by unfold iotaStep; generalize internPair p.1 dq = q at s1; exact (by simpa using s1))
    obtain ⟨a1, a2, a3, a4⟩ := this
    refine ⟨a1, a2, ?_, ?_⟩
    · have : StPre p.1.u (iotaStep envR p dq).1.u := by unfold iotaStep; simpa using p1
      exact this.trans a3
    · rw [a4]; unfold iotaStep; simpa using c1


theorem etaIntern_spec {cfg : Cfg} {st : SwSt} {ctyI : Std.HashMap Name (Nat × Nat)}
    {rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))} {env₀ : VEnv} {ts : TSt}
    {etas : Std.HashMap Name (Nat × Nat × Nat)} (dup : Bool) (h : Name) (dq : VDefEq)
    (hx : CxOK env₀ (cxOf ctyI st.defs rules etas st.kenv st.shapes st.famL cfg.cap st.projs) ts.u) (hso : SOk ts.u) :
    CxOK (env₀.addDefEq dq) (cxOf ctyI st.defs rules (etaIntern ts etas dup h dq).2 st.kenv st.shapes st.famL cfg.cap
      st.projs) (etaIntern ts etas dup h dq).1.u ∧ SOk (etaIntern ts etas dup h dq).1.u ∧
    StPre ts.u (etaIntern ts etas dup h dq).1.u ∧ (etaIntern ts etas dup h dq).1.src = ts.src := by
  have hle : env₀ ≤ env₀.addDefEq dq := VEnv.addDefEq_le ..
  cases dup with
  | true => exact ⟨hx.mono hle, hso, StPre.refl _, rfl⟩
  | false =>
    have hdq : (env₀.addDefEq dq).defeqs dq := Or.inl rfl
    obtain ⟨s1, p1, c1, hl, hr⟩ := internPair_spec hso dq
    unfold etaIntern
    generalize hI : internPair ts dq = q at hl hr s1 p1 c1 ⊢
    obtain ⟨l, r, ts2⟩ := q
    simp only [Bool.false_eq_true, ↓reduceIte] at hl hr s1 p1 c1 ⊢
    refine ⟨?_, s1, p1, c1⟩
    have hx1 : CxOK (env₀.addDefEq dq) (cxOf ctyI st.defs rules etas st.kenv st.shapes st.famL cfg.cap st.projs) ts2.u :=
      (hx.mono hle).pre p1
    cases l with
    | error _ => exact hx1
    | ok l =>
      cases r with
      | error _ => exact hx1
      | ok r =>
        obtain ⟨hl1, hl2⟩ := hl l rfl
        obtain ⟨hr1, hr2⟩ := hr r rfl
        exact cxOK_eta (env := env₀.addDefEq dq) (hx.mono hle) p1 _ _ ⟨hl1, hr1, dq, hdq, rfl, hl2, hr2⟩

theorem plainEta_ok_mono {cfg : Cfg} {st : SwSt} {ctyI : Std.HashMap Name (Nat × Nat)}
    {rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))} :
    ∀ (dqs : List VDefEq) (g : EtaSt), (dqs.foldl (plainEtaStep cfg st ctyI rules) g).ok = true →
      g.ok = true ∧ ∀ (k : Nat) (_hk : k < dqs.length), True := by
  intro dqs
  induction dqs with
  | nil => intro g h; exact ⟨h, fun _ hk => trivial⟩
  | cons d ds ih =>
    intro g h
    have := (ih _ h).1
    simp only [plainEtaStep, Bool.and_eq_true] at this
    exact ⟨this.1, fun _ _ => trivial⟩

theorem plainEta_ok_each {cfg : Cfg} {st : SwSt} {ctyI : Std.HashMap Name (Nat × Nat)}
    {rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))} :
    ∀ (dqs : List VDefEq) (g : EtaSt), (dqs.foldl (plainEtaStep cfg st ctyI rules) g).ok = true →
      ∀ dq ∈ dqs, True := fun _ _ _ _ _ => trivial

theorem plainEta_sound {cfg : Cfg} {st : SwSt} {rec : List RBlock} (hP : PiInjK cfg.km)
    (PI : ∀ envX, CheckEnvKR cfg.km envX rec → ProjInj envX (st.cx cfg)) {ctyI : Std.HashMap Name (Nat × Nat)}
    {rules : Std.HashMap Name (Array (Option (Nat × Nat × Nat)))} :
    ∀ (dqs : List VDefEq) (g : EtaSt) (env₀ : VEnv),
    CxOK env₀ (cxOf ctyI st.defs rules g.etas st.kenv st.shapes st.famL cfg.cap st.projs) g.ts.u → SOk g.ts.u →
    (∀ d ∈ g.done, d.WF env₀) →
    (∀ k, k < dqs.length → ∀ e, Typed env₀ (ruleGens (dqs.take k)) e → CheckEnvKR cfg.km e rec) →
    (dqs.foldl (plainEtaStep cfg st ctyI rules) g).ok = true →
    Typed env₀ (ruleGens dqs) (dqs.foldl VEnv.addDefEq env₀) ∧
    CxOK (dqs.foldl VEnv.addDefEq env₀)
      (cxOf ctyI st.defs rules (dqs.foldl (plainEtaStep cfg st ctyI rules) g).etas st.kenv st.shapes st.famL cfg.cap st.projs)
      (dqs.foldl (plainEtaStep cfg st ctyI rules) g).ts.u ∧
    SOk (dqs.foldl (plainEtaStep cfg st ctyI rules) g).ts.u ∧ StPre g.ts.u (dqs.foldl (plainEtaStep cfg st ctyI rules) g).ts.u ∧
    (dqs.foldl (plainEtaStep cfg st ctyI rules) g).ts.src = g.ts.src := by
  intro dqs
  induction dqs with
  | nil => intro g env₀ hx hso _ _ _; exact ⟨.nil, hx, hso, StPre.refl _, rfl⟩
  | cons dq dqs ih =>
    intro g env₀ hx hso hD hCE hok
    simp only [List.foldl_cons] at hok ⊢
    have hok1 : (plainEtaStep cfg st ctyI rules g dq).ok = true := (plainEta_ok_mono dqs _ hok).1
    have hokI : (decide (dq ∈ g.done) || genRuleOk g.ts (st.cxL cfg ctyI st.shapes rules g.etas) dq) = true := by
      simp only [plainEtaStep, Bool.and_eq_true] at hok1
      exact hok1.2
    have hE0 : CheckEnvKR cfg.km env₀ rec := hCE 0 (Nat.succ_pos _) env₀ (by simpa [ruleGens] using (Typed.nil : Typed env₀ [] env₀))
    have hwf : dq.WF env₀ := by
      rcases Bool.or_eq_true_iff.1 hokI with hm | hg
      · exact hD dq (of_decide_eq_true hm)
      · exact genRuleOk_wf hP (cx := st.cxL cfg ctyI st.shapes rules g.etas) hE0 (fun {r u fns} hp => PI _ hE0 hp) hx hso hg
    have hle : env₀ ≤ env₀.addDefEq dq := VEnv.addDefEq_le ..
    have hD1 : ∀ d ∈ (plainEtaStep cfg st ctyI rules g dq).done, d.WF (env₀.addDefEq dq) := by
      intro d hd
      simp only [plainEtaStep, hokI, ↓reduceIte, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hwf.mono hle
      · exact (hD d hd).mono hle
    obtain ⟨hstep, hso1, p1, c1⟩ := etaIntern_spec (cfg := cfg) (st := st) (ctyI := ctyI) (rules := rules)
      (decide (dq ∈ g.done)) (vhead (lamBody dq.rhs)) dq hx hso
    have hCE' : ∀ k, k < dqs.length → ∀ e, Typed (env₀.addDefEq dq) (ruleGens (dqs.take k)) e → CheckEnvKR cfg.km e rec := fun k hk e hT =>
      hCE (k + 1) (Nat.succ_lt_succ hk) e (by simpa [ruleGens, List.take_succ_cons] using Typed.rule hwf hT)
    obtain ⟨a1, a2, a3, a4, a5⟩ := ih (plainEtaStep cfg st ctyI rules g dq) _ hstep hso1 hD1 hCE' hok
    refine ⟨.rule hwf a1, a2, a3, ?_, ?_⟩
    · exact p1.trans a4
    · rw [a5]; exact c1

end Sgcheck.U.Sweep
