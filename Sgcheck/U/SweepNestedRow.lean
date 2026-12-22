module

public import Sgcheck.U.SweepNested
public import Sgcheck.U.SweepPlainRow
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
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # `nestedRow_pass`: a passing nested row -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem nestedRow_some {cfg : Cfg} {st : SwSt} {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec}
    (h : (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).1 = true) :
    ∃ t' sn' ud tr b fams,
      stepNestedTP cfg.km (st.idxP cfg) cfg.base cfg.zI ⟨⟨st.Erev.reverse, st.env, st.rs, []⟩, st.ix⟩ lps nps tys recs = some t' ∧
      nestedTP cfg.km (st.idxP cfg) st.ix st.env st.rs lps nps tys recs = some (ud, tr, b, fams) ∧
      nestedWFU cfg.km.prof tr b ud.types.length st.rs st.env ud fams (st.cx cfg) (fresh st.ts).u = true ∧
      (nestedGenRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys ud tr b fams).1 = true ∧
      (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1 =
        (nestedSt2 cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
          (nestedGenRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys ud tr b fams).2.1 sn').1 := by
  unfold nestedRow at h ⊢
  dsimp only at h ⊢
  split at h
  · simp at h
  · rename_i t' hstep
    split at h
    · rename_i ud tr b fams hnt
      simp only [hnt] at h ⊢
      simp only [Bool.and_eq_true] at h
      exact ⟨t', _, ud, tr, b, fams, hstep, rfl, h.1, h.2, rfl⟩
    · simp at h

/-- The checks a passing nested row made, read off the row. -/
structure NestedOk (cfg : Cfg) (st : SwSt) (spP : SpS) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) (t' : LT) (ud : UDecl) (tr : Translated) (b : SBlock) (fams : List Fam) : Prop where
  step : stepNestedTP cfg.km (st.idxP cfg) cfg.base cfg.zI ⟨⟨st.Erev.reverse, st.env, st.rs, []⟩, st.ix⟩ lps nps tys recs = some t'
  nt : nestedTP cfg.km (st.idxP cfg) st.ix st.env st.rs lps nps tys recs = some (ud, tr, b, fams)
  wf : nestedWFU cfg.km.prof tr b ud.types.length st.rs st.env ud fams (st.cx cfg) (fresh st.ts).u = true
  spec : nestedSpecBP cfg.km (st.idxP cfg) linkFuel st.ix spP st.env st.rs lps nps tys recs tr b ud.types.length = true
  abs : namesAbsentB st.ix cfg.base ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1) ++
    (nConsts cfg.km.prof tr b ud.types.length).map (·.1)) = true
  nodB : namesNodupB ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)) = true
  nodC : namesNodupB ((nConsts cfg.km.prof tr b ud.types.length).map (·.1)) = true
  litV : ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1) ++ (nConsts cfg.km.prof tr b ud.types.length).map (·.1)).all
    (fun x => !isLitVB x && !IsLitNameG x) = true
  free : (!st.litOn || nestFreeB cfg.km.prof tr b ud.types.length) = true
  letOk : (nestedLetP cfg st lps nps tys recs b).1 = true
  piE : (piGen cfg.km.prof tys { b := b, nuser := ud.types.length, tr := tr }).isEmpty = true
  certE : (certTypings cfg.km.prof tr b ud.types.length st.rs fams).isEmpty = true
  data : nestedDataB cfg.km.prof tr b ud.types.length = true
  aux : (!b.large || Lean4Lean.VEnv.Glued.nestedAuxB cfg.km.prof tr b ud.types.length (Lean4Lean.VEnv.Glued.allConts st.rs)) = true
  uv : (!b.large || userOkB tr b ud.types.length (st.cx cfg) (fresh st.ts).u) = true
  g1ok : (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ok = true
  ioOk : (nestedIotaOk cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).1 = true
  noProj : (tys.all fun t => !hasProjE t.type && t.ctors.all fun c => !hasProjE c.type) = true
  imgOk : (nestedImg cfg st lps nps tys recs b ud.types.length).1 = true

theorem nestedRow_ok {cfg : Cfg} {st : SwSt} {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec}
    (h : (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).1 = true) :
    ∃ t' sn' ud tr b fams, NestedOk cfg st spP lps nps tys recs t' ud tr b fams ∧
      (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1 =
        (nestedSt2 cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
          (nestedGenRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys ud tr b fams).2.1 sn').1 := by
  obtain ⟨t', sn', ud, tr, b, fams, hstep, hnt, hwf, hg, hst⟩ := nestedRow_some h
  refine ⟨t', sn', ud, tr, b, fams, ?_, hst⟩
  unfold nestedGenRow at hg
  simp only [Bool.and_eq_true, and_assoc] at hg
  obtain ⟨hS, hN, hD, hD2, hV, hF, hL, hp, hc, hd, hax, huv, hg1, hio, hnp, hu⟩ := hg
  exact ⟨hstep, hnt, hwf, hS, hN, hD, hD2, hV, by simpa using hF, hL, hp, hc, hd, hax, huv, hg1, hio, hnp, hu⟩

theorem nested_prem1 {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {t' : LT} {ud : UDecl}
    {tr : Translated} {b : SBlock} {fams : List Fam}
    (R : RowEnv cfg st envP env E rec ds (.inductDecl lps nps tys false)) (hsp : spP.Inv E)
    (K : NestedOk cfg st spP lps nps tys recs t' ud tr b fams) :
    ∃ env' env₁ envA, addNested cfg.km.prof tr b ud.types.length env = some env' ∧ b.withTypes env = some env₁ ∧
      b.add cfg.km.prof env = some envA ∧ NestedWF cfg.km.prof tr b ud.types.length rec env ud fams ∧ CheckEnvKR cfg.km env₁ rec ∧
      nestedE cfg.km (coreAt cfg.base) linkFuel E env rec lps nps tys recs = some (ud, tr, b, fams) ∧ tr.aux ≠ [] ∧
      notNested E nps tys = false ∧
      LevelPin cfg.km (coreAt cfg.base) linkFuel E env rec lps tys b.level ∧
      nestedPin cfg.km (coreAt cfg.base) linkFuel E env rec lps nps tys recs tr b ud.types.length = true ∧
      uniformK lps nps tys = true ∧ stagesNestedK E env lps nps tys recs = true ∧
      ∀ x ∈ (nTypeConsts b ud.types.length ++ nCtorConsts tr b ud.types.length ++
        nRecConsts cfg.km.prof tr b ud.types.length).map (·.1), IsLitNameG x = false := by
  obtain ⟨ud', tr', b', fams', env₁s, hn', hax, hnn, -, hadd, ht'⟩ := stepNestedTP_some K.step
  have hu : ud = ud' ∧ tr = tr' ∧ b = b' ∧ fams = fams' := by
    have := hn'.symm.trans K.nt
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  subst hu1 hu2 hu3 hu4
  obtain ⟨env', env₁, envA, h1, h2, h3, h4, h5⟩ := nested_chain R (st := st) (tr := tr) (b := b) (nu := ud.types.length)
    (ud := ud) (fams := fams) (by simpa [nConsts] using K.abs) K.nodB (by simpa [nConsts] using K.nodC) K.wf
  obtain ⟨h6, h7, h8, h9, h10, h11⟩ := nestedSpec_chain R hsp K.spec
  refine ⟨env', env₁, envA, h1, h2, h3, h4, h5, ?_, by simpa using hax, ?_, h7, h8, h9, h10, h11⟩
  · exact nestedTP_chain R K.nt
  · have hnp : st.ix.np = indParamsOf (E.map KDecl.decl) := R.Ix.np
    show notNestedP (indParamsOf (E.map KDecl.decl)) nps tys = false
    rw [← hnp]; exact hnn

theorem notRoot_of_litV {cfg : Cfg} {st : SwSt} {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} {t' : LT} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (K : NestedOk cfg st spP lps nps tys recs t' ud tr b fams) {x : Name}
    (hx : x ∈ (typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1) ++ (nConsts cfg.km.prof tr b ud.types.length).map (·.1)) :
    NotRoot x := by
  have := List.all_eq_true.1 K.litV x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.2, this.1⟩

theorem nested_let {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {t' : LT} {ud : UDecl}
    {tr : Translated} {b : SBlock} {fams : List Fam} {env₁ : VEnv}
    (R : RowEnv cfg st envP env E rec ds (.inductDecl lps nps tys false))
    (K : NestedOk cfg st spP lps nps tys recs t' ud tr b fams) (hw : b.withTypes env = some env₁)
    (hCE : CheckEnvKR cfg.km env₁ rec) :
    (∀ et ∈ elimE E env lps nps tys recs,
      LetTyped cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) env rec lps b et.types) ∧
    SwInv cfg (nestedSt0 cfg st lps nps tys recs b) env ∧ cfg.srcBase ≤ (nestedSt0 cfg st lps nps tys recs b).ts.src.size ∧
    StPre st.ts.u (nestedSt0 cfg st lps nps tys recs b).ts.u ∧
    (st.ts.src.size = cfg.srcBase → SStore.Ext st.ts.src (nestedSt0 cfg st lps nps tys recs b).ts.src ∧
      (nestedSt0 cfg st lps nps tys recs b).ts.src.size = cfg.srcBase) := by
  have he : elimK st.ix.ik.find? (st.idxP cfg) lps nps tys (recOvK recs tys nps) =
      elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) := by
    have hik : st.ix.ik.find? = indKOf (E.map KDecl.decl) := R.Ix.indK
    rw [hik, idxP_eq R]
  have hL := K.letOk
  unfold nestedLetP at hL
  unfold nestedSt0 nestedLetP
  unfold elimE
  rw [he] at hL ⊢
  generalize elimK (indKOf (E.map KDecl.decl)) (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps) = r at hL ⊢
  cases r with
  | error m =>
    simp only [Except.toOption, Option.mem_def]
    exact ⟨(fun et h => by cases h), R.inv, R.sb, StPre.refl _, fun hz => ⟨SStore.Ext.refl _, hz⟩⟩
  | ok et =>
    simp only [Except.toOption, Option.mem_def, Option.some.injEq] at hL ⊢
    have hnr : ∀ x ∈ (typeConsts b).map (·.1), NotRoot x := fun x hx =>
      notRoot_of_litV K (List.mem_append_left _ (by simp only [List.map_append, List.mem_append]; exact .inl (.inl hx)))
    obtain ⟨hlet, hinv1, hsb1, hpl, hxl⟩ := letPhase_sound R hw hnr (R.P.1 env₁ ⟨rec, hCE⟩) (fun {r u fns} hp => R.PI env₁ hCE hp) hL
    exact ⟨(fun et' h => by cases h; exact hlet), hinv1, hsb1, hpl, hxl⟩

theorem RowEnv.setTs {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {d : Declaration} (R : RowEnv cfg st envP env E rec ds d) {ts : TSt} (hinv : SwInv cfg { st with ts := ts } env)
    (hsb : cfg.srcBase ≤ ts.src.size) : RowEnv cfg { st with ts := ts } envP env E rec ds d :=
  { R with inv := hinv, sb := hsb }

theorem addCertified_nil {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nu : Nat) (rs : List RBlock) (env : VEnv) :
    addCertified kp tr b nu rs [] env = env := by
  simp [addCertified, certTypings]

theorem certTypings_nil {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nu : Nat} {rs : List RBlock} {fams : List Fam}
    (h : (certTypings kp tr b nu rs fams).isEmpty = true) (env : VEnv) : addCertified kp tr b nu rs fams env = env := by
  have : certTypings kp tr b nu rs fams = [] := List.isEmpty_iff.1 h
  simp [addCertified, this]

theorem nested_litN {cfg : Cfg} {st : SwSt} {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} {t' : LT} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (K : NestedOk cfg st spP lps nps tys recs t' ud tr b fams) {c : Name}
    (hc : c ∈ (nConsts cfg.km.prof tr b ud.types.length).map (·.1)) (s : String) :
    c ≠ litName s ∧ c ≠ litNameQ s ∧ c ≠ litNameV s := by
  have hnr := notRoot_of_litV K (List.mem_append_right _ hc)
  exact hnr.ne s

theorem nestedNames_eq {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nu : Nat) :
    nestedNames kp tr b nu = (nConsts kp tr b nu).map (·.1) := by
  simp [nestedNames, nConsts, nTypeConsts, nCtorConsts, nRecConsts, List.map_map, Function.comp_def]

theorem nUserBlk_typeConsts (b : SBlock) (nu : Nat) : typeConsts (nUserBlk b nu) = nTypeConsts b nu := by
  simp [typeConsts, nTypeConsts, nUserBlk, List.map_take]

theorem nested_img {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {t' : LT} {ud : UDecl}
    {tr : Translated} {b : SBlock} {fams : List Fam} {env' : VEnv}
    (R : RowEnv cfg st envP env E rec ds (.inductDecl lps nps tys false))
    (K : NestedOk cfg st spP lps nps tys recs t' ud tr b fams)
    (hnames : (b.types.take ud.types.length).map (·.name) = tys.map (·.name))
    (hadd : addNested cfg.km.prof tr b ud.types.length env = some env') (hnw : NestedWF cfg.km.prof tr b ud.types.length rec env ud fams)
    (hlet : SwInv cfg (nestedSt0 cfg st lps nps tys recs b) env)
    (hsb : cfg.srcBase ≤ (nestedSt0 cfg st lps nps tys recs b).ts.src.size)
    (hlitN : ∀ s, litName s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) ∧
      litNameQ s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) ∧ litNameV s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1)) :
    UDeclImage cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) env' rec lps nps tys ud ∧
    SwInv cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) env ∧
    cfg.srcBase ≤ (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.src.size ∧
    StPre (nestedSt0 cfg st lps nps tys recs b).ts.u (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.u ∧
    ((nestedSt0 cfg st lps nps tys recs b).ts.src.size = cfg.srcBase →
      SStore.Ext (nestedSt0 cfg st lps nps tys recs b).ts.src (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.src ∧
      (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.src.size = cfg.srcBase) := by
  obtain ⟨e1, e2, e3, hA1, hA2, hA3, henv'⟩ := Nested.addNested_spec hadd
  have hw₀ : (nUserBlk b ud.types.length).withTypes env = some e1 := by
    rw [BlockModel.withTypes_eq, nUserBlk_typeConsts]; exact hA1
  have hmemT : ∀ x ∈ (nTypeConsts b ud.types.length).map (·.1), x ∈ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) := fun x hx => by
    simp only [nConsts, List.map_append, List.mem_append]; exact .inl (.inl hx)
  have hnr : ∀ x ∈ (typeConsts (nUserBlk b ud.types.length)).map (·.1), NotRoot x := fun x hx => by
    rw [nUserBlk_typeConsts] at hx
    exact notRoot_of_litV K (List.mem_append_right _ (hmemT x hx))
  have hT : ∀ t ∈ (nUserBlk b ud.types.length).types, env.IsType (nUserBlk b ud.types.length).uvars [] t.type := fun t ht => by
    obtain ⟨u, hu⟩ := (hnw.2.1.types t (List.mem_of_mem_take ht)).2
    exact ⟨u, hu.hasType.1⟩
  have hCE : CheckEnvKR cfg.km e1 rec := Or.inr (Or.inl ⟨env, nUserBlk b ud.types.length, R.T, hT, hw₀⟩)
  have R0 : RowEnv cfg (nestedSt0 cfg st lps nps tys recs b) envP env E rec ds (.inductDecl lps nps tys false) :=
    R.setTs (ts := (nestedLetP cfg st lps nps tys recs b).2.1) hlet hsb
  obtain ⟨hT1, hT2, hinv1, hsb1, hpi, hxi⟩ := imgPhase_sound R0 hw₀ hnr (R.P.1 e1 ⟨rec, hCE⟩) (fun {r u fns} hp => R.PI e1 hCE hp) K.imgOk
  refine ⟨?_, hinv1, hsb1, hpi, hxi⟩
  have hud := (udOfK_monoT linkFuel st.ix.look (st.ix.kv cfg.km) (R.inv.le.tyLE (st.ix.kv cfg.km).small) st.rs lps nps tys).le ud (nestedTP_ud K.nt)
  rw [R.look, R.kv, R.rs] at hud
  have hpf : ∀ t ∈ tys, hasProjE t.type = false ∧ ∀ c ∈ t.ctors, hasProjE c.type = false := fun t ht => by
    have := List.all_eq_true.1 K.noProj t ht
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at this
    exact ⟨this.1, fun c hc => by simpa using this.2 c hc⟩
  have hnl : ∀ t ∈ tys, ∀ s, t.name ≠ litName s ∧ t.name ≠ litNameQ s ∧ t.name ≠ litNameV s := by
    intro t ht s
    have h1 : t.name ∈ (b.types.take ud.types.length).map (·.name) := by
      rw [hnames]; exact List.mem_map.2 ⟨t, ht, rfl⟩
    have h2 : t.name ∈ (nTypeConsts b ud.types.length).map (·.1) := by
      simpa [nTypeConsts, List.map_map, Function.comp_def] using h1
    exact nested_litN K (hmemT _ h2) s
  have hfind : ∀ c, (∀ t ∈ tys, t.name ≠ c) → tys.find? (·.name == c) = none := fun c h =>
    List.find?_eq_none.2 fun t ht hh => h t ht (by simpa using hh)
  have hudTO : ∀ c, (∀ t ∈ tys, t.name ≠ c) → ∀ tO, udTO lps tys tO c = tO c := fun c h tO => by
    unfold udTO; rw [hfind c h]
  have hfr0 : ∀ c, c ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) → e1.constants c = env.constants c := fun c hc =>
    addFold_frame hA1 (fun h => hc (hmemT c h))
  have hfr1 : ∀ c, c ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) → env'.constants c = env.constants c := fun c hc => by
    have := nested_frame rec hadd (c := c) (by rw [nestedNames_eq]; exact hc)
    rwa [addCertified_nil] at this
  have hle1 : env ≤ env' := addNested_le' hadd
  have hle2 : e1 ≤ env' := by
    rw [henv']
    exact ((addFold_spec hA2).2.2.1.trans (addFold_spec hA3).2.2.1).trans (Nested.le_foldl_addDefEq _ _)
  refine udImage_of hud hpf hT1 hT2 (fun s => ?_) (fun s => ?_) hle1 hle2 (fun s => ?_) (fun s => ?_)
  · refine ⟨?_, ?_, ?_⟩
    · rw [hudTO (litName s) (fun t ht => (hnl t ht s).1)]
    · rw [hudTO (litNameQ s) (fun t ht => (hnl t ht s).2.1)]
    · rw [hudTO (litNameV s) (fun t ht => (hnl t ht s).2.2)]
  · refine ⟨?_, ?_, ?_⟩
    · rw [hudTO (litName s) (fun t ht => (hnl t ht s).1)]
      simp only [typeOfEnvV, Option.isSome_map]; rw [hfr0 _ (hlitN s).1]
    · rw [hudTO (litNameQ s) (fun t ht => (hnl t ht s).2.1)]
      simp only [typeOfEnvV, Option.isSome_map]; rw [hfr0 _ (hlitN s).2.1]
    · rw [hudTO (litNameV s) (fun t ht => (hnl t ht s).2.2)]
      simp only [typeOfEnvV, Option.isSome_map]; rw [hfr0 _ (hlitN s).2.2]
  · exact ⟨(hfr1 _ (hlitN s).1).symm, (hfr1 _ (hlitN s).2.1).symm, (hfr1 _ (hlitN s).2.2).symm⟩
  · exact ⟨by rw [hfr0 _ (hlitN s).1, hfr1 _ (hlitN s).1], by rw [hfr0 _ (hlitN s).2.1, hfr1 _ (hlitN s).2.1],
      by rw [hfr0 _ (hlitN s).2.2, hfr1 _ (hlitN s).2.2]⟩

theorem nestedGen_prefix {kp : Soulgem.Spec.KProfile} (tys : List InductiveType) (tr : Translated) (b : SBlock) (nu : Nat) (rec : List RBlock)
    (fams : List Fam) : constGens (nConsts kp tr b nu) <+: nestedGen kp tys tr b nu rec fams := by
  unfold nestedGen nConsts
  simp only [List.append_assoc]
  exact List.prefix_append _ _

theorem addFold_append (env : VEnv) (l1 l2 : List (Name × VConstant)) :
    addFold env (l1 ++ l2) = (addFold env l1).bind (fun e => addFold e l2) := by
  simp only [addFold, List.foldlM_append]
  rfl

theorem nested_typed {ax : List Name} {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {t' : LT} {ud : UDecl}
    {tr : Translated} {b : SBlock} {fams : List Fam} {env' : VEnv}
    (R : RowEnv cfg st envP env E rec ds (.inductDecl lps nps tys false))
    (K : NestedOk cfg st spP lps nps tys recs t' ud tr b fams)
    (hA : AdmitsKT cfg.km ax (baseU cfg.km.prof) E envP rec)
    (hPrem : NestedPrem cfg.km (baseU cfg.km.prof) E envP env env' env' rec lps nps tys recs linkFuel ud b tr fams)
    (hadd : addNested cfg.km.prof tr b ud.types.length env = some env')
    (hRef : Lean4Lean.VEnv.Glued.NestedRefused cfg.km.prof tys tr b ud.types.length rec fams)
    (hExt : Lean4Lean.VEnv.Glued.NestedExtra cfg.km.prof tr b ud.types.length rec env)
    (hinv1 : SwInv cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) env) :
    Typed env (nestedGen cfg.km.prof tys tr b ud.types.length rec fams) env' ∧
    CxOK env' ((nestedSt1 cfg st lps nps tys recs b ud.types.length).cx cfg)
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.u ∧
    SOk (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.u ∧
    (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.src.Inv ∧
    StPre (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.u
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.u ∧
    (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.src =
      (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.src := by
  obtain ⟨e1, e2, e3, h1, h2, h3, henv'⟩ := Nested.addNested_spec hadd
  have hall : addFold env (nConsts cfg.km.prof tr b ud.types.length) = some e3 := by
    simp only [nConsts, addFold_append, h1, h2, h3, Option.bind_some]
  have hSt : ∀ done envX, done <+: nestedGen cfg.km.prof tys tr b ud.types.length rec fams → Typed env done envX → CheckEnvKR cfg.km envX rec :=
    fun done envX hp hT => Or.inr (Or.inr (Or.inr ⟨_, E, envP, env, env', env', lps, nps, tys, recs, linkFuel, ud, b, tr,
      fams, done, hA, hPrem, hp, hT, K.data, hRef, hExt⟩))
  have hcxL : CxOK env ((nestedSt1 cfg st lps nps tys recs b ud.types.length).cxL cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length).cty (nShapesNo cfg.km.prof (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length) (nestedSt1 cfg st lps nps tys recs b ud.types.length).rules (nestedSt1 cfg st lps nps tys recs b ud.types.length).etas) (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.u :=
    hinv1.cx.congr rfl rfl rfl rfl
  have hT1 := genConsts_sound (st := (nestedSt1 cfg st lps nps tys recs b ud.types.length)) R.P R.PI (shapes := nShapesNo cfg.km.prof (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length) (kind := "nconst")
    (gensAll := nestedGen cfg.km.prof tys tr b ud.types.length rec fams) (env₂ := env) hSt (nConsts cfg.km.prof tr b ud.types.length)
    { ts := (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts, cty := (nestedSt1 cfg st lps nps tys recs b ud.types.length).cty, ok := true, tr := #[] } [] Typed.nil
    (by simpa using nestedGen_prefix tys tr b ud.types.length rec fams) hall hcxL hinv1.su hinv1.src K.g1ok
  obtain ⟨hTc, hcx3, hso3, hsrc3, hpre3, hsrceq3⟩ := hT1
  have pf1 := nestedGen_prefix (kp := cfg.km.prof) tys tr b ud.types.length rec fams
  have hE3 : CheckEnvKR cfg.km e3 rec := hSt _ _ pf1 hTc
  have hT2 := genRules_sound (cx := (nestedSt1 cfg st lps nps tys recs b ud.types.length).cxL cfg (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).cty (nShapesNo cfg.km.prof (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length) (nestedSt1 cfg st lps nps tys recs b ud.types.length).rules (nestedSt1 cfg st lps nps tys recs b ud.types.length).etas)
    (ts := (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts) (kind := "niota") R.P hE3 (fun {r u fns} hp => R.PI e3 hE3 hp) hcx3 hso3
    (dqs := nestedIotas cfg.km.prof tr b ud.types.length) K.ioOk
  have henv'' : env' = (nestedIotas cfg.km.prof tr b ud.types.length).foldl VEnv.addDefEq e3 := by rw [henv']; rfl
  have hT2' : Typed e3 (ruleGens (nestedIotas cfg.km.prof tr b ud.types.length)) env' := by rw [henv'']; exact hT2
  have hcert : ruleGens (certTypings cfg.km.prof tr b ud.types.length rec fams) = [] := by
    have : certTypings cfg.km.prof tr b ud.types.length st.rs fams = [] := List.isEmpty_iff.1 K.certE
    rw [R.rs] at this; rw [this]; rfl
  have hpg : piGen cfg.km.prof tys { b := b, nuser := ud.types.length, tr := tr } = [] := List.isEmpty_iff.1 K.piE
  have hTall : Typed env (nestedGen cfg.km.prof tys tr b ud.types.length rec fams) env' := by
    unfold nestedGen
    rw [hcert, hpg, List.append_nil, List.append_nil]
    exact hTc.append hT2'
  have hle3 : e3 ≤ env' := by rw [henv'']; exact Nested.le_foldl_addDefEq _ _
  have hle : env ≤ env' := addNested_le' hadd
  refine ⟨hTall, ?_, hso3, hsrc3, hpre3, hsrceq3⟩
  exact (hinv1.cx.mono hle).pre hpre3

theorem nested_get {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nu : Nat} {env env' : VEnv}
    (h : addNested kp tr b nu env = some env') : ∀ x ∈ nConsts kp tr b nu, env'.constants x.1 = some x.2 := by
  obtain ⟨e1, e2, e3, h1, h2, h3, henv'⟩ := Nested.addNested_spec h
  have hall : addFold env (nConsts kp tr b nu) = some e3 := by
    simp only [nConsts, addFold_append, h1, h2, h3, Option.bind_some]
  intro x hx
  rw [henv']
  show (Nested.nIotaFold kp tr b nu e3).constants x.1 = some x.2
  rw [nIotaFold_constants]
  exact addFold_get _ hall x hx

theorem conAdd_congr (e1 e2 : VEnv) : ∀ (ns : List Name) (con : NT VConstant),
    (∀ n ∈ ns, e1.constants n = e2.constants n) → conAdd con e1 ns = conAdd con e2 ns := by
  intro ns
  induction ns with
  | nil => intro con _; rfl
  | cons n ns ih =>
    intro con h
    unfold conAdd at ih ⊢
    simp only [List.foldl_cons]
    rw [h n (List.mem_cons_self ..)]
    exact ih _ (fun m hm => h m (List.mem_cons_of_mem _ hm))

theorem nested_t' {cfg : Cfg} {st : SwSt} {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} {t' : LT} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (K : NestedOk cfg st spP lps nps tys recs t' ud tr b fams) :
    ∃ env₁s, addNested cfg.km.prof tr b ud.types.length st.env = some env₁s ∧
      (b.types.take ud.types.length).map (·.name) = tys.map (·.name) ∧
      t'.ix = nestedIx cfg.km.prof st.ix ⟨.inductDecl lps nps tys false, recs⟩ { b := b, nuser := ud.types.length, tr := tr } tr b
        ud.types.length env₁s ∧
      t'.s.env = reix cfg.base t'.ix.con env₁s ∧
      t'.s.rs = st.rs ++ [{ b := b, nuser := ud.types.length, tr := tr }] ∧
      t'.s.ds = nestedIotas cfg.km.prof tr b ud.types.length := by
  obtain ⟨ud', tr', b', fams', env₁s, hn', hax, hnn, hnames, hadd, ht'⟩ := stepNestedTP_some K.step
  have hu : ud = ud' ∧ tr = tr' ∧ b = b' ∧ fams = fams' := by
    have := hn'.symm.trans K.nt
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hu
  subst hu1 hu2 hu3 hu4
  refine ⟨env₁s, hadd, hnames, ?_, ?_, ?_, ?_⟩ <;> subst ht' <;> simp only [addCertified_nil] <;> rfl

theorem nested_post {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {t' : LT} {ud : UDecl}
    {tr : Translated} {b : SBlock} {fams : List Fam} {env' : VEnv}
    (R : RowEnv cfg st envP env E rec ds (.inductDecl lps nps tys false))
    (K : NestedOk cfg st spP lps nps tys recs t' ud tr b fams)
    (hadd : addNested cfg.km.prof tr b ud.types.length env = some env')
    (hinv1 : SwInv cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) env)
    (hsb1 : cfg.srcBase ≤ (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.src.size)
    (hx0 : CxOK env' ((nestedSt1 cfg st lps nps tys recs b ud.types.length).cx cfg)
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.u)
    (hso : SOk (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.u)
    (hsrceq : (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.src =
      (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.src)
    (hpre : StPre (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.u
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.u)
    (hO' : env'.Ordered) (sn' : Snap t'.ix.con t'.ix.dv st.lz) :
    SwInv cfg (nestedSt2 cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts sn').1 env' ∧
    cfg.srcBase ≤ (nestedSt2 cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts sn').1.ts.src.size ∧
    StPre (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.u (nestedSt2 cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts sn').1.ts.u ∧
    (nestedSt2 cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts sn').1.ts.src =
      (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.src := by
  obtain ⟨env₁s, hadds, hnames, hix, henv, hrs, hds⟩ := nested_t' K
  have hle : env ≤ env' := addNested_le' hadd
  have hnones : ∀ c ∈ (nConsts cfg.km.prof tr b ud.types.length).map (·.1), env.constants c = none := fun c hc =>
    absent_of_check R.inv.dom K.abs c (List.mem_append_right _ hc)
  have hfrN : ∀ c, c ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) → env'.constants c = env.constants c := fun c hc => by
    have := nested_frame rec hadd (c := c) (by rw [nestedNames_eq]; exact hc)
    rwa [addCertified_nil] at this
  have hconFind : ∀ c, t'.ix.con.find? c = if c ∈ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) then
      (env₁s.constants c).or (st.ix.con.find? c) else st.ix.con.find? c := by
    intro c
    rw [hix]; unfold nestedIx; dsimp only
    rw [conAdd_find?, nestedNames_eq]
    rfl
  have hconN : ∀ c, c ∈ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) → ∃ v, t'.ix.con.find? c = some v ∧
      env'.constants c = some v := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    refine ⟨x.2, ?_, nested_get hadd x hx⟩
    rw [hconFind, ite_eq_left hc, nested_get hadds x hx]; rfl
  have hconF : ∀ c, c ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) → t'.ix.con.find? c = st.ix.con.find? c := by
    intro c hc; rw [hconFind, ite_eq_right hc]
  have hlitN : ∀ s, litName s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) ∧
      litNameQ s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) ∧ litNameV s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) :=
    fun s => ⟨fun h => (nested_litN K h s).1 rfl, fun h => (nested_litN K h s).2.1 rfl, fun h => (nested_litN K h s).2.2 rfl⟩
  have hdf : ∀ dq ∈ nestedIotas cfg.km.prof tr b ud.types.length, env'.defeqs dq := by
    obtain ⟨e1, e2, e3, h1, h2, h3, henv'⟩ := Nested.addNested_spec hadd
    intro dq hdq
    rw [henv']
    exact foldl_addDefEq_new _ hdq
  have hsame : ∀ c, c ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) →
      (nestedEnv cfg st t').constants c = st.env.constants c := by
    intro c hc
    rw [nestedEnv, R.inv.envEq, withLazy_constants, withLazy_constants, reix_constants, reix_constants, hconF c hc]
  have hstN : ∀ c, c ∈ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) → st.env.constants c = none := by
    intro c hc
    cases h : st.env.constants c with
    | none => rfl
    | some ci => have := R.inv.le.cons h; rw [hnones c hc] at this; cases this
  have hcons : ∀ c ci, (nestedEnv cfg st t').constants c = some ci → env'.constants c = some ci := by
    intro nm v hv
    by_cases hN : nm ∈ (nConsts cfg.km.prof tr b ud.types.length).map (·.1)
    · obtain ⟨w, hw1, hw2⟩ := hconN nm hN
      cases hl : st.lz.find? nm with
      | some p =>
        have hv' := hv
        rw [nestedEnv, withLazy_constants, hl] at hv'
        have : st.env.constants nm = some v := by rw [R.inv.envEq, withLazy_constants, hl]; exact hv'
        rw [hstN nm hN] at this; cases this
      | none =>
        rw [nestedEnv, withLazy_constants, hl, reix_constants, hw1] at hv
        cases hv; exact hw2
    · have hv' : st.env.constants nm = some v := by rw [← hsame nm hN]; exact hv
      have := R.inv.le.cons hv'
      rw [hfrN nm hN]; exact this
  have hcs : ∀ c ∈ ((declNamesK ⟨.inductDecl lps nps tys false, recs⟩).filterMap fun nm =>
      ((nestedEnv cfg st t').constants nm).map (nm, ·)), env'.constants c.1 = some c.2 := by
    intro c hc
    obtain ⟨nm, -, hnm⟩ := List.mem_filterMap.1 hc
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hnm
    exact hcons nm v hv
  have hx0' : CxOK env' (cxOf st.cty st.defs st.rules st.etas st.kenv st.shapes st.famL cfg.cap st.projs)
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts.u := hx0
  obtain ⟨hcxA, hsoA, hpreA, hsrcA⟩ := cxOK_addTyAll VEnv.LE.rfl _ _ st.cty hx0' hso hcs
  have hT3 := iotaSlots_sound (envR := nestedEnv cfg st t') (envF := env') (cty := (nestedAdd cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
    (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts).2) (defs := st.defs)
    (etas := st.etas) (kenv := st.kenv) (shapes := st.shapes) (fams := st.famL) (cap := cfg.cap) (projs := st.projs)
    (dqs := t'.s.ds) (by rw [hds]; exact hdf) (fun dq _ hd => detB_det hO' hcons hd)
    ((nestedAdd cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts).1, st.rules, #[])
    hcxA hsoA
  obtain ⟨hcx4, hso4, hpre4, hsrc4⟩ := hT3
  have hsrcF : (nestedSt2 cfg st ⟨.inductDecl lps nps tys false, recs⟩ t'
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts sn').1.ts.src =
      (nestedSt1 cfg st lps nps tys recs b ud.types.length).ts.src := hsrc4.trans (hsrcA.trans hsrceq)
  refine ⟨blockTables_inv (st := nestedSt1 cfg st lps nps tys recs b ud.types.length) _ hinv1 hle hcx4 hso4
    (by rw [hsrcF]; exact hinv1.src) rfl rfl rfl rfl hconF hconN hfrN hnones hlitN ?_ ?_ ?_ ?_, by rw [hsrcF]; exact hsb1,
    hpre.trans (hpreA.trans hpre4), hsrcF⟩
  · intro r i df h
    rcases rulesVAdd_get _ _ r i df h with h | h
    · exact hle.2 (hinv1.rul r i df h)
    · rw [hds] at h; exact hdf df h
  · intro k df h; exact hle.2 (hinv1.eta k df h)
  · intro k hk
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 (hinv1.etaKeys k hk)
    exact Option.isSome_iff_exists.2 ⟨ci, hle.1 hci⟩
  · exact dsNow_grow (fun r i df h => rulesVAdd_pres _ _ r i df h) (fun k df h => h) rfl

theorem nestedRow_pass {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec}
    (R : RowEnv cfg st envP env E rec ds (.inductDecl lps nps tys false)) (hsp : spP.Inv E)
    (hrow : (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).1 = true) :
    ∃ ud tr b fams env', (∃ ax, AdmitsKT cfg.km ax (baseU cfg.km.prof) E envP rec) ∧
      NestedPrem cfg.km (baseU cfg.km.prof) E envP env env' env' rec lps nps tys recs linkFuel ud b tr fams ∧
      Typed env (nestedGen cfg.km.prof tys tr b ud.types.length rec fams) env' ∧ nestedDataB cfg.km.prof tr b ud.types.length = true ∧
      Lean4Lean.VEnv.Glued.NestedRefused cfg.km.prof tys tr b ud.types.length rec fams ∧
      Lean4Lean.VEnv.Glued.NestedExtra cfg.km.prof tr b ud.types.length rec env ∧
      ((nTypeConsts b ud.types.length ++ nCtorConsts tr b ud.types.length ++ nRecConsts cfg.km.prof tr b ud.types.length).map (·.1)).all
        (!isLitVB ·) = true ∧
      (st.litOn = true → nestFreeB cfg.km.prof tr b ud.types.length = true) ∧
      SwInv cfg (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1 env' ∧
      env ≤ env' ∧
      (∀ c, c ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) → env'.constants c = env.constants c) ∧
      (∀ s, litName s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) ∧ litNameQ s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) ∧
        litNameV s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1)) ∧
      StPre st.ts.u (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.ts.u ∧
      (st.ts.src.size = cfg.srcBase →
        SStore.Ext st.ts.src (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.ts.src ∧
        (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.ts.src.size = cfg.srcBase) ∧
      (∃ r, (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.ix =
        { (((st.ix.addE ⟨.inductDecl lps nps tys false, recs⟩).addR { b := b, nuser := ud.types.length, tr := tr }).addQ
          (nestedIotas cfg.km.prof tr b ud.types.length)) with con := r } ∧
        (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.rs =
          rec ++ [{ b := b, nuser := ud.types.length, tr := tr }]) := by
  obtain ⟨t', sn', ud, tr, b, fams, K, hst⟩ := nestedRow_ok hrow
  obtain ⟨ax, hA⟩ := R.A.1
  have hLP := R.A.2
  obtain ⟨env', env₁, envA, hadd, hw1, hw2, hnw, hCE, hnE, haux, hnn, hlev, hpin, huni, hstg, hnames⟩ :=
    nested_prem1 R hsp K
  obtain ⟨env₁s, hadds, hnm, hix, henv, hrs, hds⟩ := nested_t' K
  obtain ⟨hlet, hinv0, hsb0, hpl, hxl⟩ := nested_let R K hw1 hCE
  have hlitN : ∀ s, litName s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) ∧
      litNameQ s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) ∧ litNameV s ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) :=
    fun s => ⟨fun h => (nested_litN K h s).1 rfl, fun h => (nested_litN K h s).2.1 rfl, fun h => (nested_litN K h s).2.2 rfl⟩
  obtain ⟨himg, hinv1, hsb1, hpi, hxi⟩ := nested_img R K hnm hadd hnw hinv0 hsb0 hlitN
  have hcert := certTypings_nil K.certE
  have hpg : piGen cfg.km.prof tys { b := b, nuser := ud.types.length, tr := tr } = [] := List.isEmpty_iff.1 K.piE
  have hRef : Lean4Lean.VEnv.Glued.NestedRefused cfg.km.prof tys tr b ud.types.length rec fams := ⟨hpg, by rw [← R.rs]; exact List.isEmpty_iff.1 K.certE⟩
  have hExt : Lean4Lean.VEnv.Glued.NestedExtra cfg.km.prof tr b ud.types.length rec env := by
    intro hl
    have hax : Lean4Lean.VEnv.Glued.nestedAuxB cfg.km.prof tr b ud.types.length (Lean4Lean.VEnv.Glued.allConts rec) = true := by
      have := K.aux; rw [R.rs] at this; simpa [hl] using this
    refine ⟨hax, userFacts_chain R K.abs K.nodC hnw (Nat.le_of_lt (nestedData_of_B K.data).1.2) ?_⟩
    have := K.uv; simpa [hl] using this
  have hbU := R.bU
  have hPrem : NestedPrem cfg.km (baseU cfg.km.prof) E envP env env' env' rec lps nps tys recs linkFuel ud b tr fams := by
    rw [← hbU]
    refine ⟨hnE, haux, hnn, hnw, hadd, ?_, hlev, hlet, hpin, huni, hstg, hLP, hnames, ?_⟩
    · rw [R.rs] at hcert; rw [hcert]; exact himg
    · rw [R.rs] at hcert; rw [hcert]; exact piEnvK_nil hpg env'
  obtain ⟨hTy, hx0, hso, hsrc, hpre, hsrceq⟩ := nested_typed R K hA hPrem hadd hRef hExt hinv1
  have hO' : env'.Ordered := (R.P.1 env' ⟨rec, Or.inr (Or.inr (Or.inr ⟨_, E, envP, env, env', env', lps, nps, tys, recs,
    linkFuel, ud, b, tr, fams, _, hA, hPrem, List.prefix_refl _, hTy, K.data, hRef, hExt⟩))⟩).ordered
  obtain ⟨hinv2, hsb2, hpre2, hsrc2⟩ := nested_post R K hadd hinv1 hsb1 hx0 hso hsrceq hpre hO' sn'
  have hfrN : ∀ c, c ∉ (nConsts cfg.km.prof tr b ud.types.length).map (·.1) → env'.constants c = env.constants c := fun c hc => by
    have := nested_frame rec hadd (c := c) (by rw [nestedNames_eq]; exact hc)
    rwa [addCertified_nil] at this
  have hgen : (nestedGenRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys ud tr b fams).2.1 =
      (nestedG1 cfg (nestedSt1 cfg st lps nps tys recs b ud.types.length) tr b ud.types.length).ts := rfl
  rw [hgen] at hst
  refine ⟨ud, tr, b, fams, env', ⟨ax, hA⟩, hPrem, hTy, K.data, hRef, hExt, ?_, ?_, ?_, addNested_le' hadd, hfrN, hlitN, ?_, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    have h1 := List.all_eq_true.1 K.litV x (List.mem_append_right _ (by simpa [nConsts] using hx))
    simpa using (by simpa using h1 : _ ∧ _).1
  · intro h; simpa [h] using K.free
  · rw [hst]; exact hinv2
  · rw [hst]; exact hpl.trans (hpi.trans hpre2)
  · intro hz
    obtain ⟨e0, z0⟩ := hxl hz
    obtain ⟨e1, z1⟩ := hxi z0
    rw [hst]
    exact ⟨e0.trans (by rw [hsrc2]; exact e1), by rw [hsrc2]; exact z1⟩
  · refine ⟨conAdd (((st.ix.addE ⟨.inductDecl lps nps tys false, recs⟩).addR { b := b, nuser := ud.types.length, tr := tr }).addQ
      (nestedIotas cfg.km.prof tr b ud.types.length)).con env₁s (nestedNames cfg.km.prof tr b ud.types.length), ?_, ?_⟩
    · rw [hst]; show t'.ix = _; rw [hix]; rfl
    · rw [hst]; show ((t'.s.rs.drop st.rs.length).reverse ++ st.rsRev).reverse = _
      rw [List.reverse_append, List.reverse_reverse]
      show st.rs ++ t'.s.rs.drop st.rs.length = _; rw [hrs, List.drop_left, R.rs]
theorem nestedRow_fields {cfg : Cfg} {st : SwSt} {spP : SpS} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec}
    (h : (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).1 = true) :
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.litIn = st.litIn ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.litPend = st.litPend ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.lz = st.lz ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.dfsV = st.dfsV ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.natIn = st.natIn ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.sp = st.sp ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.litOn = st.litOn ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.Erev =
      ⟨.inductDecl lps nps tys false, recs⟩ :: st.Erev ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.projs = st.projs ∧
    (nestedRow cfg st ⟨.inductDecl lps nps tys false, recs⟩ spP lps nps tys).2.1.chr = st.chr := by
  obtain ⟨t', sn', ud, tr, b, fams, K, hst⟩ := nestedRow_ok h
  rw [hst]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Sgcheck.U.Sweep
