module

public import Sgcheck.U.SweepPlain
public import Sgcheck.U.SweepMonoWF
public import Sgcheck.U.NestedUserB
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

@[expose] public section

/-! # The nested row against the chain -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested


/-! ## `SpecPass`'s index lemmas at any environment -/

theorem _root_.Soulgem.SpecK.Transfer.IxInv.nestedR_env {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (env₂ : VEnv)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    nestedT km ix env₂ s.rs lps nps tys recs = nestedE km (fun _ => true) linkFuel s.E env₂ s.rs lps nps tys recs := by
  unfold nestedT nestedE elimE
  simp only [recViewG_open]
  rw [hI.look, hI.kv, hI.indK]
  simp only [hI.findR]
  rfl

theorem nestedPinT_eq_env {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (env₂ : VEnv)
    (hc : coreAt base = fun _ => true)
    (n : Nat) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) (tr : Translated)
    (b : SBlock) (nuser : Nat) :
    nestedPinT km n ix env₂ s.rs lps nps tys recs tr b nuser =
      nestedPin km (coreAt base) n s.E env₂ s.rs lps nps tys recs tr b nuser := by
  have hI' := (hI.addE ⟨.inductDecl lps nps tys false, recs⟩).addR ({ b, nuser, tr } : RBlock)
  have hk := hI'.kv (km := km)
  unfold nestedPinT nestedPin trClosed
  simp only [hI.look, hc, recViewG_open]
  rw [hk]

theorem stagesNestedB_eq_env {base : VEnv} {ix : Ix} {s : LS} {sp : SpS} (hI : IxInv base ix s) (env₂ : VEnv)
    (hS : sp.Inv s.E) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    stagesNestedB sp ix env₂ lps nps tys recs = stagesNestedK s.E env₂ lps nps tys recs := by
  unfold stagesNestedK elimE
  unfold stagesNestedB
  rw [hI.indK, hS.ok]
  rfl

theorem levelPinT_sound_env {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (env₂ : VEnv)
    (hc : coreAt base = fun _ => true)
    {n : Nat} {lps : List Name} {tys : List InductiveType} {level : VLevel}
    (h : levelPinT km n ix env₂ s.rs lps tys level = true) : LevelPin km (coreAt base) n s.E env₂ s.rs lps tys level := by
  unfold levelPinT at h
  unfold LevelPin
  simp only [hc, recViewG_open, ← hI.kv, ← hI.look]
  cases ht : tys.head? with
  | none => simp [ht] at h
  | some t =>
    simp only [ht] at h
    split at h
    · next Γ l hl =>
      refine ⟨t, rfl, Γ, l, hl, ?_⟩
      simpa using h
    · cases h

theorem nestedSpecB_sound_env {base : VEnv} {ix : Ix} {s : LS} {sp : SpS} (hI : IxInv base ix s) (env₂ : VEnv)
    (hS : sp.Inv s.E) (hc : coreAt base = fun _ => true) {n : Nat} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {tr : Translated} {b : SBlock} {nuser : Nat}
    (h : nestedSpecB km n ix sp env₂ s.rs lps nps tys recs tr b nuser = true) :
    LevelPin km (coreAt base) n s.E env₂ s.rs lps tys b.level ∧
    nestedPin km (coreAt base) n s.E env₂ s.rs lps nps tys recs tr b nuser = true ∧
    uniformK lps nps tys = true ∧ stagesNestedK s.E env₂ lps nps tys recs = true ∧
    ∀ x ∈ (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts km.prof tr b nuser).map (·.1),
      IsLitNameG x = false := by
  unfold nestedSpecB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨levelPinT_sound_env hI env₂ hc h1, by rw [← nestedPinT_eq_env hI env₂ hc]; exact h2, h3,
    by rw [← stagesNestedB_eq_env hI env₂ hS]; exact h4, blockNamesNestedB_sound h5⟩

theorem nestedTP_monoT {km : Soulgem.SpecK.KMode} (p : Name → Bool) (ix : Ix) {env env' : VEnv} (rec : List RBlock)
    (hT : TyLE (typeOfEnvV (ix.kv km).small env) (typeOfEnvV (ix.kv km).small env'))
    (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    OLe (nestedTP km p ix env rec lps nps tys recs) (nestedTP km p ix env' rec lps nps tys recs) := by
  have hm1 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') (tys' : List InductiveType) =>
    buildK_monoT (kp := km.prof) linkFuel ix.look (ix.kv km) h rec lps nps tys'
  have hm2 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') =>
    udOfK_monoT (kp := km.prof) linkFuel ix.look (ix.kv km) h rec lps nps tys
  have hm3 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') Γ' =>
    trF_monoT (kp := km.prof) (look := ix.look) (kv := ix.kv km) (rec := rec) (Us := lps) h.le h.lit linkFuel Γ'
  have hm4 := fun (g g' : Name → Option (List Name × Expr)) (h : TyLE g g') Γ' tys' tr b nuser k =>
    certK_monoT (kp := km.prof) (look := ix.look) (kv := ix.kv km) (rec := rec) (lps := lps) h linkFuel Γ' tys' tr b nuser k
  unfold nestedTP; dsimp only
  omono
  all_goals first | exact hT | exact hT.ext _ _

theorem idxP_eq {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq} {d : Declaration}
    (R : RowEnv cfg st envP env E rec ds d) : st.idxP cfg = fun c => (env.constants c).isSome := by
  funext c
  have h := R.inv.dom c
  show ((st.ix.con.find? c).isSome || (cfg.base.constants c).isSome) = (env.constants c).isSome
  rw [Bool.eq_iff_iff, Bool.or_eq_true]
  exact or_comm.trans h.symm

theorem nestedTP_chain {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq} {d : Declaration}
    (R : RowEnv cfg st envP env E rec ds d) {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec}
    {X : UDecl × Translated × SBlock × List Fam}
    (h : nestedTP cfg.km (st.idxP cfg) st.ix st.env st.rs lps nps tys recs = some X) :
    nestedE cfg.km (coreAt cfg.base) linkFuel E env rec lps nps tys recs = some X := by
  have h1 := nestedTP_monoT (st.idxP cfg) st.ix st.rs (R.inv.le.tyLE (st.ix.kv cfg.km).small) lps nps tys recs |>.le X h
  rw [idxP_eq R, ← nestedTP_eq, R.rs] at h1
  rw [R.c, ← IxInv.nestedR_env R.Ix env]
  exact h1


/-! ## The Spec checks of a nested step, at the chain's environment -/

theorem nestedPinB_mono {m : KMode} {tk tk' : List Name → Expr → Option VExpr} (h : ∀ Us x, OLe (tk Us x) (tk' Us x))
    {recs : List KRec} {tr : Translated} {b : SBlock} {nuser : Nat} (hb : nestedPinB m tk recs tr b nuser hd = true) :
    nestedPinB m tk' recs tr b nuser hd = true := by
  unfold nestedPinB at hb ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hb ⊢
  obtain ⟨hh, h3⟩ := hb
  refine ⟨hh, fun r hr => ?_⟩
  have h4 := h3 r hr
  split at h4
  · exact absurd h4 (by simp)
  · rename_i d hd
    split at h4
    · exact absurd h4 (by simp)
    · rename_i o ho
      simp only [Bool.and_eq_true, List.all_eq_true] at h4 ⊢
      obtain ⟨⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h8'⟩, h9⟩ := h4
      refine ⟨⟨⟨⟨⟨h5, h6⟩, OLe.pinEq (OLe.map _ (h _ _)) h7⟩, h8⟩, h8'⟩, fun q hq => ?_⟩
      have := h9 q hq
      split at this
      · rename_i cn nf rhs cn' rhs' hq1 hq2
        simp only [Bool.and_eq_true] at this ⊢
        exact ⟨this.1, OLe.pinEq (OLe.map _ (h _ _)) this.2⟩
      · exact absurd this (by simp)

theorem levelPinT_mono {km : Soulgem.SpecK.KMode} {n : Nat} {ix : Ix} {env env' : VEnv} (hle : EnvLE env env') {rs : List RBlock}
    {lps : List Name} {tys : List InductiveType} {level : VLevel}
    (h : levelPinT km n ix env rs lps tys level = true) : levelPinT km n ix env' rs lps tys level = true := by
  unfold levelPinT at h ⊢
  cases ht : tys.head? with
  | none => rw [ht] at h; exact h
  | some t =>
    rw [ht] at h
    dsimp only at h ⊢
    have hm := teleK_mono (fun Γ e => whnfK_monoT (look := ix.look) (kv := ix.kv km)
      (hle.tyLE (ix.kv km).small).le (site := siteInfo km.prof (fun _ => true) rs) n Γ e) (Nat.le_refl n) [] t.type
    cases hq : teleK (whnfK ix.look (ix.kv km) (typeOfEnvV (ix.kv km).small env) (siteInfo km.prof (fun _ => true) rs) n) n [] t.type with
    | none => rw [hq] at h; exact absurd h (by simp)
    | some pr =>
      rw [hq] at h
      rw [hm.le pr hq]
      exact h

theorem nestedPinT_mono {km : Soulgem.SpecK.KMode} {n : Nat} {ix : Ix} {env env' : VEnv} (hle : EnvLE env env') {rs : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {tr : Translated} {b : SBlock}
    {nuser : Nat} (h : nestedPinT km n ix env rs lps nps tys recs tr b nuser = true) :
    nestedPinT km n ix env' rs lps nps tys recs tr b nuser = true := by
  unfold nestedPinT at h ⊢
  dsimp only at h ⊢
  exact nestedPinB_mono (fun Us x => trF_monoT (look := ix.look)
    (kv := ((ix.addE ⟨.inductDecl lps nps tys false, recs⟩).addR ({ b, nuser, tr } : RBlock)).kv km) (rec := rs) (Us := Us)
    (hle.tyLE _).le (hle.tyLE _).lit n [] x) h

theorem nestedSpecBP_mono {km : Soulgem.SpecK.KMode} {p : Name → Bool} {n : Nat} {ix : Ix} {sp : SpS} {env env' : VEnv} (hle : EnvLE env env')
    {rs : List RBlock} {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec}
    {tr : Translated} {b : SBlock} {nuser : Nat}
    (h : nestedSpecBP km p n ix sp env rs lps nps tys recs tr b nuser = true) :
    nestedSpecBP km p n ix sp env' rs lps nps tys recs tr b nuser = true := by
  unfold nestedSpecBP at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨levelPinT_mono hle h1, nestedPinT_mono hle h2⟩, h3⟩, h4⟩, h5⟩


theorem nestedSpec_chain {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq} {d : Declaration}
    (R : RowEnv cfg st envP env E rec ds d) {spP : SpS} (hsp : spP.Inv E) {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {tr : Translated} {b : SBlock} {nu : Nat}
    (h : nestedSpecBP cfg.km (st.idxP cfg) linkFuel st.ix spP st.env st.rs lps nps tys recs tr b nu = true) :
    nestedSpecB cfg.km linkFuel st.ix spP env rec lps nps tys recs tr b nu = true ∧
    LevelPin cfg.km (coreAt cfg.base) linkFuel E env rec lps tys b.level ∧
    nestedPin cfg.km (coreAt cfg.base) linkFuel E env rec lps nps tys recs tr b nu = true ∧
    uniformK lps nps tys = true ∧ stagesNestedK E env lps nps tys recs = true ∧
    ∀ x ∈ (nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts cfg.km.prof tr b nu).map (·.1), IsLitNameG x = false := by
  have h1 := nestedSpecBP_mono R.inv.le h
  rw [idxP_eq R, R.rs, ← nestedSpecBP_eq] at h1
  exact ⟨h1, nestedSpecB_sound_env (s := ⟨E, reix cfg.base st.ix.con cfg.base, rec, ds⟩) R.Ix env hsp R.c h1⟩


/-! ## The step's shape -/

/-- The index after a nested step (`stepNestedT`'s `ix'`). -/
def nestedIx (kp : Soulgem.Spec.KProfile) (ix : Ix) (k : KDecl) (r : RBlock) (tr : Translated) (b : SBlock) (nu : Nat) (env' : VEnv) : Ix :=
  let ix₀ := ((ix.addE k).addR r).addQ (nestedIotas kp tr b nu)
  { ix₀ with con := conAdd ix₀.con env' (nestedNames kp tr b nu) }

theorem stepNestedTP_some {km : Soulgem.SpecK.KMode} {p : Name → Bool} {base : VEnv} {zI : NT Unit} {t t' : LT} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} (h : stepNestedTP km p base zI t lps nps tys recs = some t') :
    ∃ ud tr b fams env₁, nestedTP km p t.ix t.s.env t.s.rs lps nps tys recs = some (ud, tr, b, fams) ∧
      tr.aux.isEmpty = false ∧ notNestedP t.ix.np nps tys = false ∧
      (b.types.take ud.types.length).map (·.name) = tys.map (·.name) ∧ addNested km.prof tr b ud.types.length t.s.env = some env₁ ∧
      t' = ⟨⟨t.s.E ++ [⟨.inductDecl lps nps tys false, recs⟩],
        reix base (nestedIx km.prof t.ix ⟨.inductDecl lps nps tys false, recs⟩ { b := b, nuser := ud.types.length, tr := tr } tr b
          ud.types.length (addCertified km.prof tr b ud.types.length t.s.rs [] env₁)).con
          (addCertified km.prof tr b ud.types.length t.s.rs [] env₁),
        t.s.rs ++ [{ b := b, nuser := ud.types.length, tr := tr }], t.s.ds ++ nestedIotas km.prof tr b ud.types.length⟩,
        nestedIx km.prof t.ix ⟨.inductDecl lps nps tys false, recs⟩ { b := b, nuser := ud.types.length, tr := tr } tr b
          ud.types.length (addCertified km.prof tr b ud.types.length t.s.rs [] env₁)⟩ := by
  unfold stepNestedTP at h
  split at h
  · rename_i ud tr b fams hn
    split at h
    · rename_i hc
      split at h
      · rename_i env₁ hadd
        dsimp only at h
        split at h
        · rename_i hck
          simp only [Option.some.injEq] at h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          refine ⟨ud, tr, b, fams, env₁, hn, ?_, ?_, ?_, hadd, ?_⟩
          · exact hc.1.1.1.1.1.1
          · exact hc.1.1.1.1.1.2
          · exact beq_iff_eq.1 hc.1.1.1.1.2
          · rw [← h]; rfl
        · cases h
      · cases h
    · cases h
  · cases h


/-! ## `nestedWFU` at the chain's environment (monotone in the constants) -/

open Soulgem.Checks in
theorem typedAsB_mono {a b : VEnv} (h : CLe a b) {U : Nat} {Γ : List VExpr} {e A : VExpr}
    (hh : typedAsB a U Γ e A = true) : typedAsB b U Γ e A = true := by
  unfold typedAsB at hh ⊢
  split at hh
  · rename_i T hT
    rw [infer_mono h _ _ _ hT]
    rcases Bool.or_eq_true_iff.mp hh with h1 | h1
    · exact Bool.or_eq_true_iff.mpr (.inl h1)
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      split at h1
      · rename_i T' hT'
        rw [infer_mono h _ _ _ hT']; exact h1
      · cases h1
  · cases hh

theorem constsAllB_mono {p p' : Name → Bool} (h : ∀ c, p c = true → p' c = true) :
    ∀ {e : VExpr}, constsAllB p e = true → constsAllB p' e = true
  | .const c _, hh => h c hh
  | .app f a, hh => by
    simp only [constsAllB, Bool.and_eq_true] at hh ⊢; exact ⟨constsAllB_mono h hh.1, constsAllB_mono h hh.2⟩
  | .lam f a, hh => by
    simp only [constsAllB, Bool.and_eq_true] at hh ⊢; exact ⟨constsAllB_mono h hh.1, constsAllB_mono h hh.2⟩
  | .forallE f a, hh => by
    simp only [constsAllB, Bool.and_eq_true] at hh ⊢; exact ⟨constsAllB_mono h hh.1, constsAllB_mono h hh.2⟩
  | .bvar _, _ => rfl
  | .sort _, _ => rfl

open Soulgem.Checks in
theorem addRestored_cle (tr : Translated) (b : SBlock) (nu : Nat) (cs : List SCtor) {e1 e2 r1 r2 : VEnv} (h : CLe e1 e2)
    (h1 : addRestored tr b nu cs e1 = some r1) (h2 : addRestored tr b nu cs e2 = some r2) : CLe r1 r2 := by
  unfold addRestored at h1 h2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
  obtain ⟨a1, ha1, h1'⟩ := h1
  obtain ⟨a2, ha2, h2'⟩ := h2
  have hc1 := foldlM_addConst_cle (fun t : SType => (t.name, ({ uvars := b.uvars, type := t.type } : VConstant)))
    (b.types.take nu) h ha1 ha2
  exact foldlM_addConst_cle (fun c : SCtor => (c.name, ({ uvars := b.uvars, type := tr.restore [] b.nparams c.type } : VConstant)))
    cs hc1 h1' h2'

open Soulgem.Checks in
theorem argTypedB_mono (tr : Translated) (b : SBlock) (nu : Nat) {env env' envT envT' : VEnv} (hE : CLe env env')
    (hT : CLe envT envT')
    (hR : ∀ cs : List SCtor, cs.Sublist ((b.types.take nu).flatMap (·.ctors)) → ∃ y, addRestored tr b nu cs env' = some y)
    {earlier : Nat → Bool} {D A : VExpr} (hh : argTypedB tr b nu env envT earlier D A = true) :
    argTypedB tr b nu env' envT' earlier D A = true := by
  unfold argTypedB at hh ⊢
  rcases Bool.or_eq_true_iff.mp hh with h1 | h1
  · exact Bool.or_eq_true_iff.mpr (.inl (typedAsB_mono hT h1))
  · refine Bool.or_eq_true_iff.mpr (.inr ?_)
    split at h1
    · rename_i envR hRs
      obtain ⟨y, hy⟩ := hR _ (List.filter_sublist)
      rw [hy]
      have hcl := addRestored_cle tr b nu _ hE hRs hy
      simp only [Bool.and_eq_true] at h1 ⊢
      refine ⟨⟨typedAsB_mono hcl h1.1.1, h1.1.2⟩, constsAllB_mono (fun c hc => ?_) h1.2⟩
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
      rw [hcl c ci hci]; rfl
    · cases h1

theorem argTypedU_mono (tr : Translated) (b : SBlock) (nu : Nat) {o : Oracle} {env env' envT envT' : VEnv}
    (hE : Checks.CLe env env') (hT : Checks.CLe envT envT')
    (hR : ∀ cs : List SCtor, cs.Sublist ((b.types.take nu).flatMap (·.ctors)) → ∃ y, addRestored tr b nu cs env' = some y)
    {earlier : Nat → Bool} {D A : VExpr} (hh : argTypedU tr b nu o env envT earlier D A = true) :
    argTypedU tr b nu o env' envT' earlier D A = true := by
  unfold argTypedU at hh ⊢
  rcases Bool.or_eq_true_iff.mp hh with h1 | h1
  · exact Bool.or_eq_true_iff.mpr (.inl (argTypedB_mono tr b nu hE hT hR h1))
  · exact Bool.or_eq_true_iff.mpr (.inr h1)

theorem argsTypedU_mono (tr : Translated) (b : SBlock) (nu : Nat) {o : Oracle} {env env' envT envT' : VEnv}
    (hE : Checks.CLe env env') (hT : Checks.CLe envT envT')
    (hR : ∀ cs : List SCtor, cs.Sublist ((b.types.take nu).flatMap (·.ctors)) → ∃ y, addRestored tr b nu cs env' = some y)
    {earlier : Nat → Bool} {r : RBlock} {F : Fam} (hh : argsTypedU tr b nu o env envT earlier r F = true) :
    argsTypedU tr b nu o env' envT' earlier r F = true := by
  unfold argsTypedU at hh ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
  refine ⟨hh.1, fun i hi => ?_⟩
  have := hh.2 i hi
  split at this
  · rename_i D P hD hP

    exact argTypedU_mono tr b nu hE hT hR this
  · cases this

theorem famsOKU_mono {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nu : Nat) {o : Oracle} {rec : List RBlock} {env env' envT envT' : VEnv}
    {fams : List Fam} (hE : Checks.CLe env env') (hT : Checks.CLe envT envT')
    (hR : ∀ cs : List SCtor, cs.Sublist ((b.types.take nu).flatMap (·.ctors)) → ∃ y, addRestored tr b nu cs env' = some y)
    (hh : famsOKU kp tr b nu o rec env envT fams = true) : famsOKU kp tr b nu o rec env' envT' fams = true := by
  unfold famsOKU at hh ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
  refine ⟨fun j hj => ?_, hh.2⟩
  have := hh.1 j hj
  split at this
  · rename_i F hF
    split at this
    · rename_i r hr
      simp only [Bool.and_eq_true] at this ⊢
      exact ⟨this.1, argsTypedU_mono tr b nu hE hT hR this.2⟩
    · cases this
  · cases this


open Soulgem.Checks in
theorem addFold_cle {e1 e2 r1 r2 : VEnv} {cs : List (Name × VConstant)} (h : CLe e1 e2) (h1 : addFold e1 cs = some r1)
    (h2 : addFold e2 cs = some r2) : CLe r1 r2 :=
  foldlM_addConst_cle (fun p : Name × VConstant => p) cs h h1 h2

open Soulgem.Checks in
theorem add_cle {kp : Soulgem.Spec.KProfile} (b : SBlock) {e1 e2 r1 r2 : VEnv} (h : CLe e1 e2) (h1 : b.add kp e1 = some r1) (h2 : b.add kp e2 = some r2) :
    CLe r1 r2 := by
  obtain ⟨a1, a2, a3, w1, w2, w3, rfl⟩ := BlockModel.add_spec h1
  obtain ⟨c1, c2, c3, v1, v2, v3, rfl⟩ := BlockModel.add_spec h2
  have k1 := withTypes_cle b h w1 v1
  have k2 := addFold_cle k1 w2 v2
  have k3 := addFold_cle k2 w3 v3
  intro c ci hc
  rw [iotaFold_constants] at hc ⊢
  exact k3 c ci hc

theorem nestedWFU_mono {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nu : Nat) (rec : List RBlock) {env env' : VEnv} (u : UDecl)
    (fams : List Fam) (cx : Cx) (st : St) {r2 envT' : VEnv} (hle : Checks.CLe env env') (hw2 : b.withTypes env' = some r2)
    (hf1 : ((b.types.drop nu).all fun t => t.ctors.all fun c => (env'.constants c.name).isNone) = true)
    (hf2 : ((List.range (b.ntypes - nu)).all fun i => (env'.constants (b.recName (nu + i))).isNone) = true)
    (hadd2 : b.add kp env' = some envT')
    (hR : ∀ cs : List SCtor, cs.Sublist ((b.types.take nu).flatMap (·.ctors)) → ∃ y, addRestored tr b nu cs env' = some y)
    (hh : nestedWFU kp tr b nu rec env u fams cx st = true) : nestedWFU kp tr b nu rec env' u fams cx st = true := by
  unfold nestedWFU at hh ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hs⟩, ha1⟩, ha2⟩, hm⟩, hr⟩, hk⟩, hy⟩ := hh
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hc, checkWFU_mono b hle cx _ hw2 hw⟩, hs⟩, hf1⟩, hf2⟩, hm⟩, hr⟩, hk⟩, ?_⟩
  rw [hadd2]
  cases hadd1 : b.add kp env with
  | none => rw [hadd1] at hy; exact absurd hy (by simp)
  | some envT =>
    rw [hadd1] at hy
    exact famsOKU_mono tr b nu hle (add_cle b hle hadd1 hadd2) hR hy


/-! ## The nested block at the chain: names, the block's environments, well-formedness -/

theorem addRestored_exists (tr : Translated) (b : SBlock) (nu : Nat) {env : VEnv} (cs : List SCtor)
    (hcs : cs.Sublist ((b.types.take nu).flatMap (·.ctors)))
    (hnd : ((nTypeConsts b nu ++ nCtorConsts tr b nu).map (·.1)).Nodup)
    (habs : ∀ c ∈ (nTypeConsts b nu ++ nCtorConsts tr b nu).map (·.1), env.constants c = none) :
    ∃ y, addRestored tr b nu cs env = some y := by
  simp only [List.map_append] at hnd habs
  obtain ⟨hndT, hndC, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨e1, h1⟩ := addFold_exists (nTypeConsts b nu) env hndT (fun x hx => habs _ (by
    simp only [List.mem_append, List.mem_map]; exact .inl ⟨x, hx, rfl⟩))
  let g : SCtor → Name × VConstant := fun c => (c.name, ({ uvars := b.uvars, type := tr.restore [] b.nparams c.type } : VConstant))
  have hsub : (cs.map g).Sublist (nCtorConsts tr b nu) := hcs.map g
  obtain ⟨e2, h2⟩ := addFold_exists (cs.map g) e1 (hndC.sublist (hsub.map _)) (fun x hx => by
    have hx' := hsub.subset hx
    refine addFold_absent h1 (fun hm => hdisj _ hm _ (List.mem_map_of_mem hx') rfl) (habs _ ?_)
    simp only [List.mem_append, List.mem_map]; exact .inr ⟨x, hx', rfl⟩)
  unfold addRestored
  have h1' : (b.types.take nu).foldlM
      (fun e t => e.addConst t.name ({ uvars := b.uvars, type := t.type } : VConstant)) env = some e1 := by
    simp only [addFold, nTypeConsts] at h1
    rw [List.foldlM_map] at h1
    exact h1
  simp only [bind, Option.bind]
  rw [h1']
  simp only []
  have h2' : cs.foldlM
      (fun e c => e.addConst c.name ({ uvars := b.uvars, type := tr.restore [] b.nparams c.type } : VConstant)) e1 =
      some e2 := by
    simpa [addFold, List.foldlM_map, g] using h2
  rw [h2']
  exact ⟨e2, rfl⟩


open Soulgem.Checker in
theorem nestedWFU_sound' {tr : Translated} {b : SBlock} {nuser : Nat} {rec : List RBlock} {env : VEnv}
    {u : UDecl} {fams : List Fam} {cx : Cx} {st : St}
    (hP : PiInjK km) (hE : TypingEnvK km env) (hI : ProjInj env cx)
    (hI₁ : ∀ env₁, (typeConstsOf b).foldlM (fun e p => e.addConst p.1 p.2) env = some env₁ →
      (∀ t ∈ b.types, env.IsType b.uvars [] t.type) → ProjInj env₁ cx)
    (hx : CxOK env cx st) (hS : StOK env b.uvars st)
    (h : nestedWFU km.prof tr b nuser rec env u fams cx st = true) : NestedWF km.prof tr b nuser rec env u fams := by
  unfold nestedWFU at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hw⟩, hs⟩, ha1⟩, ha2⟩, hm⟩, hr⟩, hk⟩, hy⟩ := h
  have hnone : ∀ F ∈ fams, F.kernelDs = none := fun F hF => by simpa using List.all_eq_true.mp hk F hF
  have hW := checkWFU_sound' hP hE hI hI₁ hx hS hw
  refine ⟨hc, hW, hs, ⟨ha1, ha2⟩, hm, hr, ?_⟩
  split at hy
  · rename_i envT he
    obtain ⟨env₁, hw₁, hle⟩ := withTypes_le_add b he
    have hT : ∀ t ∈ b.types, env.IsType b.uvars [] t.type := fun t ht =>
      let ⟨u, hu⟩ := (hW.types t ht).2
      ⟨u, hu.hasType.1⟩
    have hw' : (typeConstsOf b).foldlM (fun e p => e.addConst p.1 p.2) env = some env₁ := by
      simpa [typeConstsOf, SBlock.withTypes, List.foldlM_map] using hw₁
    obtain ⟨hx₁, hS₁⟩ := withConsts_ok hw' hx hS
    have ho := uOracle_sound hP (hE.elim fun rec h => ⟨rec, .inr (.inl ⟨env, b, h, hT, hw₁⟩)⟩)
      (by unfold ProjInj withConsts; rw [withConsts_projs]; exact hI₁ env₁ hw' hT) hx₁ hS₁
    refine ⟨envT, he, ?_, fun j hj Ks hK => ?_⟩
    · rw [certTr_of_none tr hnone]
      exact famsOKU_sound tr b nuser ho hle hy
    · simp [hnone _ (List.getElem_mem hj)] at hK
  · cases hy


theorem ctorNames_mem {kp : Soulgem.Spec.KProfile} {b : SBlock} {nu : Nat} {c : SCtor} (hc : c ∈ (b.types.drop nu).flatMap (·.ctors)) :
    c.name ∈ (typeConsts b ++ ctorConsts b ++ recConsts kp b).map (·.1) := by
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.1 hc
  have : c ∈ b.ctors := List.mem_flatMap.2 ⟨t, List.mem_of_mem_drop ht, hct⟩
  simp only [List.map_append, List.mem_append, List.mem_map]
  exact .inl (.inr ⟨(c.name, _), List.mem_map.2 ⟨c, this, rfl⟩, rfl⟩)

theorem nested_chain {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {d : Declaration} (R : RowEnv cfg st envP env E rec ds d) {tr : Translated} {b : SBlock} {nu : Nat} {ud : UDecl}
    {fams : List Fam}
    (hN : namesAbsentB st.ix cfg.base ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1) ++
      (nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts cfg.km.prof tr b nu).map (·.1)) = true)
    (hD1 : namesNodupB ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)) = true)
    (hD2 : namesNodupB ((nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts cfg.km.prof tr b nu).map (·.1)) = true)
    (hW : nestedWFU cfg.km.prof tr b nu st.rs st.env ud fams (st.cx cfg) (fresh st.ts).u = true) :
    ∃ env' env₁ envA, addNested cfg.km.prof tr b nu env = some env' ∧ b.withTypes env = some env₁ ∧ b.add cfg.km.prof env = some envA ∧
      NestedWF cfg.km.prof tr b nu rec env ud fams ∧ CheckEnvKR cfg.km env₁ rec := by
  have hinv := R.inv
  have habs := absent_of_check hinv.dom hN
  have habsB : ∀ c ∈ (typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1), env.constants c = none :=
    fun c hc => habs c (List.mem_append_left _ hc)
  have habsC : ∀ c ∈ (nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts cfg.km.prof tr b nu).map (·.1), env.constants c = none :=
    fun c hc => habs c (List.mem_append_right _ hc)
  have hndB : ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1)).Nodup := by simpa [namesNodupB] using hD1
  have hndC : ((nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts cfg.km.prof tr b nu).map (·.1)).Nodup := by
    simpa [namesNodupB] using hD2
  obtain ⟨envA, hadd⟩ := plain_add_exists b env hndB habsB
  obtain ⟨env', hnadd⟩ := nested_add_exists tr b nu env hndC habsC
  obtain ⟨e1, e2, e3, h1, h2, h3, rfl⟩ := BlockModel.add_spec hadd
  have hE : TypingEnvK cfg.km env := ⟨rec, R.T⟩
  have hnw : NestedWF cfg.km.prof tr b nu rec env ud fams := by
    have hcx : CxOK env (st.cx cfg) (fresh st.ts).u := hinv.cx.pre ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    have hW' : nestedWFU cfg.km.prof tr b nu rec env ud fams (st.cx cfg) (fresh st.ts).u = true := by
      rw [R.rs] at hW
      refine nestedWFU_mono tr b nu rec ud fams _ _ hinv.le.cle h1 ?_ ?_ hadd ?_ hW
      · simp only [List.all_eq_true, Option.isNone_iff_eq_none]
        intro t ht c hc
        exact habsB _ (ctorNames_mem (List.mem_flatMap.2 ⟨t, ht, hc⟩))
      · simp only [List.all_eq_true, Option.isNone_iff_eq_none, List.mem_range]
        intro i hi
        refine habsB _ ?_
        simp only [List.map_append, List.mem_append, List.mem_map]
        exact .inr ⟨(b.recName (nu + i), _), List.mem_map.2 ⟨nu + i, List.mem_range.2 (by unfold SBlock.ntypes at hi ⊢; omega), rfl⟩, rfl⟩
      · intro cs hcs
        refine addRestored_exists tr b nu cs hcs ?_ ?_
        · simp only [List.map_append] at hndC ⊢
          exact hndC.sublist (List.sublist_append_left _ _)
        · intro c hc
          exact habsC c (by simp only [List.map_append, List.mem_append] at hc ⊢; exact .inl hc)
    refine nestedWFU_sound' R.P hE R.I (fun env₁ hw hT => ?_) hcx (hinv.su.fresh env b.uvars) hW'
    have hw' : b.withTypes env = some env₁ := by
      simpa [typeConstsOf, SBlock.withTypes, List.foldlM_map] using hw
    exact fun {r u fns} hp => R.PI env₁ (Or.inr (Or.inl ⟨env, b, R.T, hT, hw'⟩)) hp
  refine ⟨env', e1, _, hnadd, h1, hadd, hnw, Or.inr (Or.inl ⟨env, b, R.T, fun t ht => ?_, h1⟩)⟩
  let ⟨u, hu⟩ := (hnw.2.1.types t ht).2
  exact ⟨u, hu.hasType.1⟩


theorem typeConstsOf_userView (tr : Translated) (b : SBlock) (nu : Nat) (srt : Name → Nat → VLevel) :
    typeConstsOf (Lean4Lean.VEnv.Glued.userView tr b nu srt) = nTypeConsts b nu := by
  simp [typeConstsOf, Lean4Lean.VEnv.Glued.userView, nTypeConsts, List.map_map, Function.comp_def]

open Lean4Lean.VEnv.Glued in
theorem userFacts_chain {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {d : Declaration} (R : RowEnv cfg st envP env E rec ds d) {tr : Translated} {b : SBlock} {nu : Nat} {ud : UDecl}
    {fams : List Fam}
    (hN : namesAbsentB st.ix cfg.base ((typeConsts b ++ ctorConsts b ++ recConsts cfg.km.prof b).map (·.1) ++
      (nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts cfg.km.prof tr b nu).map (·.1)) = true)
    (hD2 : namesNodupB ((nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts cfg.km.prof tr b nu).map (·.1)) = true)
    (hnw : NestedWF cfg.km.prof tr b nu rec env ud fams) (hnu : nu ≤ b.ntypes)
    (hOk : userOkB tr b nu (st.cx cfg) (fresh st.ts).u = true) :
    ∃ env₁, addFold env (nTypeConsts b nu) = some env₁ ∧
      ∀ d q, d < nu → d < b.ntypes → q < (b.types[d]!).ctors.length →
        CtorFacts env₁ (userView tr b nu (srtB b)) d q := by
  have hinv := R.inv
  have habs := absent_of_check hinv.dom hN
  have habsT : ∀ x ∈ nTypeConsts b nu, env.constants x.1 = none := fun x hx =>
    habs x.1 (List.mem_append_right _ (by
      simp only [List.map_append, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨x, hx, rfl⟩)))
  have hndC : ((nTypeConsts b nu ++ nCtorConsts tr b nu ++ nRecConsts cfg.km.prof tr b nu).map (·.1)).Nodup := by
    simpa [namesNodupB] using hD2
  have hndT : ((nTypeConsts b nu).map (·.1)).Nodup := by
    refine hndC.sublist (List.Sublist.map _ ?_)
    exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
  obtain ⟨env₁, hf⟩ := addFold_exists (nTypeConsts b nu) env hndT habsT
  have hw : (userView tr b nu (srtB b)).withTypes env = some env₁ := by
    rw [BlockModel.withTypes_eq, userView_typeConsts]; exact hf
  have hT : ∀ t ∈ (userView tr b nu (srtB b)).types, env.IsType (userView tr b nu (srtB b)).uvars [] t.type := by
    intro t ht
    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.1 ht
    obtain ⟨u, hu⟩ := (hnw.2.1.types t0 (List.mem_of_mem_take ht0)).2
    exact ⟨u, hu.hasType.1⟩
  have hCE : CheckEnvKR cfg.km env₁ rec := Or.inr (Or.inl ⟨env, userView tr b nu (srtB b), R.T, hT, hw⟩)
  have hw' : (typeConstsOf (userView tr b nu (srtB b))).foldlM (fun e p => e.addConst p.1 p.2) env = some env₁ := by
    simpa [typeConstsOf, SBlock.withTypes, List.foldlM_map] using hw
  have hcx : CxOK env (st.cx cfg) (fresh st.ts).u := hinv.cx.pre ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hx₁, hS₁⟩ := withConsts_ok hw' hcx (hinv.su.fresh env b.uvars)
  rw [typeConstsOf_userView] at hx₁ hS₁
  have hI₁ : ProjInj env₁ (withConsts (st.cx cfg) (fresh st.ts).u (nTypeConsts b nu)).1 := by
    intro r u fns hp
    rw [show (withConsts (st.cx cfg) (fresh st.ts).u (nTypeConsts b nu)).1.projs = (st.cx cfg).projs from
      withConsts_projs _ _ _] at hp
    exact R.PI env₁ hCE hp
  have ho := uOracle_sound R.P ⟨rec, hCE⟩ hI₁ hx₁ hS₁
  exact ⟨env₁, hf, fun d q hd hdb hq => userFacts_of_B hnw.2.1 (addFold_spec hf).2.2.1 hnu ho hOk hd hdb hq⟩

/-! ## `UDeclImage`'s typed images (`imgPhase`), as `letPhase_sound` -/

theorem imgPhase_sound {cfg : Cfg} {st : SwSt} {envP env : VEnv} {E : List KDecl} {rec : List RBlock} {ds : List VDefEq}
    {d : Declaration} (R : RowEnv cfg st envP env E rec ds d) {lps : List Name} {tys : List InductiveType} {blk : SBlock}
    {envC : VEnv} (hw : blk.withTypes env = some envC) (hnr : ∀ x ∈ (typeConsts blk).map (·.1), NotRoot x)
    (hMC : MetaK envC) (hI₁ : ProjInj envC (st.cx cfg)) (h : (imgPhase cfg st lps tys blk).1 = true) :
    (∀ t ∈ tys, ∃ img, TrK cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) env rec lps lps.length [] [] t.type img) ∧
    (∀ t ∈ tys, ∀ c ∈ t.ctors, ∃ img, TrK cfg.km.prof (defValOf E) (recViewG cfg.km (coreAt cfg.base) E rec) envC rec lps lps.length [] []
      c.type img) ∧
    SwInv cfg { st with ts := (imgPhase cfg st lps tys blk).2.1 } env ∧
    cfg.srcBase ≤ (imgPhase cfg st lps tys blk).2.1.src.size ∧ StPre st.ts.u (imgPhase cfg st lps tys blk).2.1.u ∧
    (st.ts.src.size = cfg.srcBase → SStore.Ext st.ts.src (imgPhase cfg st lps tys blk).2.1.src ∧
      (imgPhase cfg st lps tys blk).2.1.src.size = cfg.srcBase) := by
  have hinv := R.inv
  unfold imgPhase at h ⊢
  obtain ⟨envS, hwS⟩ := withTypes_exists_of_le hinv.le hw
  generalize hf1 : trFold cfg.km.prof cfg.srcBase "ud-image" "UDIMAGE" (imgItems1 cfg st lps tys) st.ts = r1 at h ⊢
  obtain ⟨ok1, ts1, tr1⟩ := r1
  simp only [hwS] at h ⊢
  generalize hA : addTyAll ts1 st.cty (typeConsts blk) = rA at h ⊢
  obtain ⟨tsA, ctyA⟩ := rA
  simp only [] at h ⊢
  generalize hf2 : trFold cfg.km.prof cfg.srcBase "ud-image" "UDIMAGE" (imgItems2 (letTcxC cfg st lps envS ctyA) tys) tsA = r2 at h ⊢
  obtain ⟨ok2, ts2, tr2⟩ := r2
  simp only [Bool.and_eq_true] at h
  obtain ⟨hok1, hok2⟩ := h
  have hit1 : ∀ it ∈ imgItems1 cfg st lps tys, ProjInj env it.2.1.u ∧ (it.2.1.natRec = true → NatRec it.2.1.recs) ∧
      CxOK env it.2.1.u st.ts.u ∧ EnvLE it.2.1.env env ∧ it.2.1.cl = false := by
    intro it hit
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hit
    exact ⟨R.I, fun h => by show NatRec st.rs; rw [R.rs]; exact R.N h, hinv.cx, hinv.le, rfl⟩
  unfold trFold at hf1
  have hf1' : (List.foldl (trStep cfg.km.prof cfg.srcBase "ud-image" "UDIMAGE") (true, st.ts, #[]) (imgItems1 cfg st lps tys)).1 = true := by
    rw [hf1]; exact hok1
  obtain ⟨hTr1, hso1, hs1, hsb1, hp1, hxs1⟩ := trFold_sound R.M (sb := cfg.srcBase) (key := "ud-image") (tag := "UDIMAGE")
    (ts0 := st.ts) _ (true, st.ts, #[]) hit1 hinv.su hinv.src R.sb (StPre.refl _) hf1'
  rw [hf1] at hso1 hs1 hsb1 hp1 hxs1
  simp only [] at hso1 hs1 hsb1 hp1 hxs1
  have hx1 : CxOK env (cxOf st.cty st.defs st.rules st.etas st.kenv st.shapes st.famL cfg.cap st.projs) ts1.u := hinv.cx.pre hp1
  have hle : env ≤ envC := (addFold_spec (by rwa [BlockModel.withTypes_eq] at hw)).2.2.1
  obtain ⟨hcx2, hso2, hp2, hsrc2⟩ := cxOK_addTyAll hle (typeConsts blk) ts1 st.cty hx1 hso1 (withTypes_get hw)
  rw [hA] at hcx2 hso2 hp2 hsrc2
  have hit2 : ∀ it ∈ imgItems2 (letTcxC cfg st lps envS ctyA) tys, ProjInj envC it.2.1.u ∧
      (it.2.1.natRec = true → NatRec it.2.1.recs) ∧ CxOK envC it.2.1.u tsA.u ∧ EnvLE it.2.1.env envC ∧ it.2.1.cl = false := by
    intro it hit
    obtain ⟨t, -, hh⟩ := List.mem_flatMap.1 hit
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨fun {r u fns} hp => hI₁ hp, fun h => by show NatRec st.rs; rw [R.rs]; exact R.N h, hcx2,
      envLE_withTypes hinv.le hwS hw hnr, rfl⟩
  unfold trFold at hf2
  have hf2' : (List.foldl (trStep cfg.km.prof cfg.srcBase "ud-image" "UDIMAGE") (true, tsA, #[])
      (imgItems2 (letTcxC cfg st lps envS ctyA) tys)).1 = true := by rw [hf2]; exact hok2
  have hsA : tsA.src.Inv := by rw [hsrc2]; exact hs1
  have hsbA : cfg.srcBase ≤ tsA.src.size := by rw [hsrc2]; exact hsb1
  obtain ⟨hTr2, hso3, hs3, hsb3, hp3, hxs3⟩ := trFold_sound hMC (sb := cfg.srcBase) (key := "ud-image") (tag := "UDIMAGE")
    (ts0 := tsA) _ (true, tsA, #[]) hit2 hso2 hsA hsbA (StPre.refl _) hf2'
  rw [hf2] at hso3 hs3 hsb3 hp3 hxs3
  simp only [] at hso3 hs3 hsb3 hp3 hxs3
  refine ⟨fun t ht => ?_, fun t ht c hc => ?_, hinv.of_ts hso3 hs3 (hp1.trans (hp2.trans hp3)), hsb3,
    hp1.trans (hp2.trans hp3), fun hz => ?_⟩
  · obtain ⟨img, hk⟩ := hTr1 (t.name, st.tcx cfg lps, t.type) (List.mem_map.2 ⟨t, ht, rfl⟩)
    have hk' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) env st.rs lps lps.length [] [] t.type img := hk
    rw [R.look, R.kv, R.rs] at hk'
    exact ⟨img, hk'⟩
  · obtain ⟨img, hk⟩ := hTr2 (c.name, letTcxC cfg st lps envS ctyA, c.type)
      (List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨c, hc, rfl⟩⟩)
    have hk' : TrK cfg.km.prof st.ix.look (st.ix.kv cfg.km) envC st.rs lps lps.length [] [] c.type img := hk
    rw [R.look, R.kv, R.rs] at hk'
    exact ⟨img, hk'⟩
  · have e1 := hxs1 (SStore.Ext.refl _) hz
    have e3 := hxs3 (SStore.Ext.refl _) (by rw [hsrc2]; exact e1.2)
    exact ⟨e1.1.trans (by rw [← hsrc2]; exact e3.1), e3.2⟩

/-! ## `TrK` of a projection-free term moves to a larger environment -/

theorem hasProjE_liftE (n : Nat) : ∀ (e : Expr) (k : Nat), hasProjE e = false → hasProjE (liftE n e k) = false := by
  intro e
  induction e <;> intro k h <;> simp_all [liftE, hasProjE]

theorem hasProjE_instE (v : Expr) (hv : hasProjE v = false) : ∀ (e : Expr) (k : Nat), hasProjE e = false →
    hasProjE (instE e v k) = false := by
  intro e
  induction e <;> intro k h
  case bvar i =>
    simp only [instE, instE.go]
    by_cases h1 : i < k
    · simp [h1, hasProjE]
    · by_cases h2 : i = k
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl]
        exact hasProjE_liftE _ v 0 hv
      · simp [h1, h2, hasProjE]
  all_goals simp_all [instE, instE.go, hasProjE]

theorem trK_lift_projFree {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView} {rec : List RBlock} {Us : List Name}
    {U : Nat} {env env' : VEnv} (hle : env ≤ env')
    (hlit : ∀ s, env.constants (litName s) = env'.constants (litName s) ∧
      env.constants (litNameQ s) = env'.constants (litNameQ s) ∧ env.constants (litNameV s) = env'.constants (litNameV s))
    {Γk : List Expr} {Γ : List VExpr} {e : Expr} {e' : VExpr} (h : TrK kp look kv env rec Us U Γk Γ e e') :
    hasProjE e = false → TrK kp look kv env' rec Us U Γk Γ e e' := by
  induction h with
  | bvar hi => intro _; exact .bvar hi
  | sort hu => intro _; exact .sort hu
  | @const Γk Γ c us us' hc hus hsm =>
    intro _
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hc
    refine .const (by rw [VEnv.LE.constants hle hci]; rfl) hus (fun hk => ?_)
    obtain ⟨ci', hc', hu'⟩ := hsm hk
    exact ⟨ci', VEnv.LE.constants hle hc', hu'⟩
  | app h1 h2 _ _ ihf iha =>
    intro hp
    simp only [hasProjE, Bool.or_eq_false_iff] at hp
    exact .app (VEnv.HasType.mono hle h1) (VEnv.HasType.mono hle h2) (ihf hp.1) (iha hp.2)
  | lam h1 _ _ iht ihb =>
    intro hp
    simp only [hasProjE, Bool.or_eq_false_iff] at hp
    exact .lam (VEnv.IsType.mono hle h1) (iht hp.1) (ihb hp.2)
  | forallE h1 h2 _ _ iht ihb =>
    intro hp
    simp only [hasProjE, Bool.or_eq_false_iff] at hp
    exact .forallE (VEnv.IsType.mono hle h1) (VEnv.IsType.mono hle h2) (iht hp.1) (ihb hp.2)
  | letE h1 h2 _ _ _ iht ihv ihb =>
    intro hp
    simp only [hasProjE, Bool.or_eq_false_iff] at hp
    exact .letE (VEnv.IsType.mono hle h1) (VEnv.HasType.mono hle h2) (iht hp.1.1) (ihv hp.1.2)
      (ihb (hasProjE_instE _ hp.1.2 _ _ hp.2))
  | litNat hn => intro _; exact .litNat hn
  | litStr hs => intro _; exact .litStr (by rw [← (hlit _).1]; exact hs)
  | litStrQ h0 h1 =>
    intro _; exact .litStrQ (by rw [← (hlit _).1]; exact h0) (by rw [← (hlit _).2.1]; exact h1)
  | litStrV h0 h1 h2 =>
    intro _
    exact .litStrV (by rw [← (hlit _).1]; exact h0) (by rw [← (hlit _).2.1]; exact h1) (by rw [← (hlit _).2.2]; exact h2)
  | mdata _ ih => intro hp; exact .mdata (ih hp)
  | proj => intro hp; simp [hasProjE] at hp
  | projM => intro hp; simp [hasProjE] at hp
  | projPi => intro hp; simp [hasProjE] at hp

/-! ## `trF` of a projection-free term does not read `typeOf` beyond the literal names -/

theorem trGo_projFree {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf2 : Name → Option (List Name × Expr)} {rec : List RBlock} {Us : List Name}
    (hl : ∀ s, (typeOf (litName s)).isSome = (typeOf2 (litName s)).isSome ∧
      (typeOf (litNameQ s)).isSome = (typeOf2 (litNameQ s)).isSome ∧
      (typeOf (litNameV s)).isSome = (typeOf2 (litNameV s)).isSome)
    (n : Nat) {tr tr' : List Expr → Expr → Option VExpr} (htr : ∀ Γ e, hasProjE e = false → tr Γ e = tr' Γ e) :
    ∀ (e : Expr) (Γk : List Expr), hasProjE e = false →
      trGo kp look kv typeOf rec Us n tr Γk e = trGo kp look kv typeOf2 rec Us n tr' Γk e := by
  intro e
  induction e with
  | lit l =>
    intro Γk _
    cases l with
    | natVal k => simp [trGo, litImage]
    | byteArrayVal _ => simp [trGo]
    | strVal s' =>
      obtain ⟨h1, h2, h3⟩ := hl s'
      simp only [trGo, litImage, litRoot, h1, h2, h3]
  | proj => intro Γk hp; simp [hasProjE] at hp
  | letE x t v b nd iht ihv ihb =>
    intro Γk hp
    simp only [hasProjE, Bool.or_eq_false_iff] at hp
    simp only [trGo]
    rw [iht Γk hp.1.1, ihv Γk hp.1.2, htr _ _ (hasProjE_instE _ hp.1.2 _ _ hp.2)]
  | _ => intro Γk hp; simp_all [trGo, hasProjE]

theorem trF_projFree {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf2 : Name → Option (List Name × Expr)} {rec : List RBlock} {Us : List Name}
    (hl : ∀ s, (typeOf (litName s)).isSome = (typeOf2 (litName s)).isSome ∧
      (typeOf (litNameQ s)).isSome = (typeOf2 (litNameQ s)).isSome ∧
      (typeOf (litNameV s)).isSome = (typeOf2 (litNameV s)).isSome) :
    ∀ (n : Nat) (Γ : List Expr) (e : Expr), hasProjE e = false →
      trF kp look kv typeOf rec Us n Γ e = trF kp look kv typeOf2 rec Us n Γ e := by
  intro n
  induction n with
  | zero => intro Γ e _; rfl
  | succ n ih => intro Γ e hp; exact trGo_projFree hl n (fun Γ e hp => ih Γ e hp) e Γ hp

theorem nestedTP_ud {km : Soulgem.SpecK.KMode} {p : Name → Bool} {ix : Ix} {env : VEnv} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {recs : List KRec} {ud : UDecl} {tr : Translated} {b : SBlock} {fams : List Fam}
    (h : nestedTP km p ix env rec lps nps tys recs = some (ud, tr, b, fams)) :
    udOfK km.prof linkFuel ix.look (ix.kv km) (typeOfEnvV (ix.kv km).small env) rec lps nps tys = some ud := by
  unfold nestedTP at h
  simp at h
  obtain ⟨a, hu, a1, -, a2, -, -, a3, -, a4, -, -, a5, -, hau, -⟩ := h
  rw [hu, hau]

/-! ## `UDeclImage` from the typed images -/

theorem mapM_some_get {α β : Type} (f : α → Option β) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' →
      ∃ h : l'.length = l.length, ∀ k (hk : k < l.length), f l[k] = some (l'[k]'(h ▸ hk))
  | [], l', e => by
    simp [List.mapM_nil, pure] at e; subst e; exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | a :: l, l', e => by
    rw [List.mapM_cons] at e
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨b, hb, rest, hr, rfl⟩ := e
    obtain ⟨hl, hk⟩ := mapM_some_get f hr
    refine ⟨by simp [hl], fun k hk' => ?_⟩
    cases k with
    | zero => simpa using hb
    | succ k => simpa using hk k (by simpa using hk')

/-- `udOfK`'s `typeOf` with the block's own kernel types visible. -/
def udTO (lps : List Name) (tys : List InductiveType) (typeOf : Name → Option (List Name × Expr)) :
    Name → Option (List Name × Expr) := fun c =>
  match tys.find? (·.name == c) with | some t => some (lps, t.type) | none => typeOf c

theorem udOfK_struct {kp : Soulgem.Spec.KProfile} {n : Nat} {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf : Name → Option (List Name × Expr)} {rec : List RBlock} {lps : List Name} {nps : Nat}
    {tys : List InductiveType} {ud : UDecl} (h : udOfK kp n look kv typeOf rec lps nps tys = some ud) :
    ud.uvars = lps.length ∧ ud.nparams = nps ∧ ud.types.length = tys.length ∧
    ∀ k (hk : k < tys.length), ∃ v ∈ ud.types[k]?, v.name = tys[k].name ∧
      trF kp look kv (udTO lps tys typeOf)
        rec lps n [] tys[k].type = some v.type ∧ v.ctors.length = tys[k].ctors.length ∧
      ∀ m (hm : m < tys[k].ctors.length), ∃ vc ∈ v.ctors[m]?, vc.1 = tys[k].ctors[m].name ∧
        trF kp look kv (udTO lps tys typeOf)
          rec lps n [] tys[k].ctors[m].type = some vc.2 := by
  unfold udOfK at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨types, hty, rfl⟩ := h
  obtain ⟨hl, hk⟩ := mapM_some_get _ hty
  refine ⟨rfl, rfl, hl.trans rfl, fun k hk' => ?_⟩
  have h1 := hk k hk'
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h1
  obtain ⟨ty, hty1, cs, hcs, he⟩ := h1
  obtain ⟨hcl, hcm⟩ := mapM_some_get _ hcs
  refine ⟨types[k]'(hl ▸ hk'), by simp, ?_⟩
  rw [← he]
  refine ⟨rfl, hty1, hcl, fun m hm => ?_⟩
  have h2 := hcm m hm
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h2
  obtain ⟨cty, hc1, he2⟩ := h2
  refine ⟨cs[m]'(hcl ▸ hm), by simp, ?_, ?_⟩
  · rw [← he2]
  · rw [← he2]; exact hc1

theorem udImage_of {kp : Soulgem.Spec.KProfile} {look : Name → Option (List Name × Expr)} {kv : RecView} {rec : List RBlock} {lps : List Name}
    {nps : Nat} {tys : List InductiveType} {ud : UDecl} {env envC envI : VEnv}
    (hud : udOfK kp linkFuel look kv (typeOfEnvV kv.small env) rec lps nps tys = some ud)
    (hpf : ∀ t ∈ tys, hasProjE t.type = false ∧ ∀ c ∈ t.ctors, hasProjE c.type = false)
    (hT1 : ∀ t ∈ tys, ∃ img, TrK kp look kv env rec lps lps.length [] [] t.type img)
    (hT2 : ∀ t ∈ tys, ∀ c ∈ t.ctors, ∃ img, TrK kp look kv envC rec lps lps.length [] [] c.type img)
    (hl1 : ∀ s, ((udTO lps tys (typeOfEnvV kv.small env)) (litName s)).isSome = (typeOfEnvV kv.small env (litName s)).isSome ∧
      ((udTO lps tys (typeOfEnvV kv.small env)) (litNameQ s)).isSome = (typeOfEnvV kv.small env (litNameQ s)).isSome ∧
      ((udTO lps tys (typeOfEnvV kv.small env)) (litNameV s)).isSome = (typeOfEnvV kv.small env (litNameV s)).isSome)
    (hl2 : ∀ s, ((udTO lps tys (typeOfEnvV kv.small env)) (litName s)).isSome = (typeOfEnvV kv.small envC (litName s)).isSome ∧
      ((udTO lps tys (typeOfEnvV kv.small env)) (litNameQ s)).isSome = (typeOfEnvV kv.small envC (litNameQ s)).isSome ∧
      ((udTO lps tys (typeOfEnvV kv.small env)) (litNameV s)).isSome = (typeOfEnvV kv.small envC (litNameV s)).isSome)
    (hle1 : env ≤ envI) (hle2 : envC ≤ envI)
    (hli1 : ∀ s, env.constants (litName s) = envI.constants (litName s) ∧
      env.constants (litNameQ s) = envI.constants (litNameQ s) ∧ env.constants (litNameV s) = envI.constants (litNameV s))
    (hli2 : ∀ s, envC.constants (litName s) = envI.constants (litName s) ∧
      envC.constants (litNameQ s) = envI.constants (litNameQ s) ∧ envC.constants (litNameV s) = envI.constants (litNameV s)) :
    UDeclImage kp look kv envI rec lps nps tys ud := by
  obtain ⟨hu, hn, hlen, hk⟩ := udOfK_struct hud
  refine ⟨hu, hn, hlen, fun k hk' => ?_⟩
  obtain ⟨v, hv, hname, htrf, hcl, hcm⟩ := hk k hk'
  have hmem : tys[k] ∈ tys := List.getElem_mem hk'
  refine ⟨tys[k], by simp [List.getElem?_eq_getElem hk'], v, hv, hname, ?_, hcl, fun m hm => ?_⟩
  · obtain ⟨img, hTr⟩ := hT1 _ hmem
    rw [trF_projFree (hl1) linkFuel [] _ (hpf _ hmem).1] at htrf
    have := trF_trK_eq hTr htrf
    rw [this]
    exact trK_lift_projFree hle1 hli1 hTr (hpf _ hmem).1
  · refine ⟨tys[k].ctors[m], by simp [List.getElem?_eq_getElem hm], (v.ctors[m]'(hcl ▸ hm)), by simp, ?_, ?_⟩
    · obtain ⟨vc, hvc, h1, -⟩ := hcm m hm
      have : vc = v.ctors[m]'(hcl ▸ hm) := by simpa [List.getElem?_eq_getElem (hcl ▸ hm)] using hvc.symm
      rw [← this]; exact h1
    · have hcmem : tys[k].ctors[m] ∈ tys[k].ctors := List.getElem_mem hm
      obtain ⟨vc, hvc, -, h2⟩ := hcm m hm
      have : vc = v.ctors[m]'(hcl ▸ hm) := by simpa [List.getElem?_eq_getElem (hcl ▸ hm)] using hvc.symm
      subst this
      obtain ⟨img, hTr⟩ := hT2 _ hmem _ hcmem
      rw [trF_projFree (hl2) linkFuel [] _ ((hpf _ hmem).2 _ hcmem)] at h2
      have := trF_trK_eq hTr h2
      rw [this]
      exact trK_lift_projFree hle2 hli2 hTr ((hpf _ hmem).2 _ hcmem)

end Sgcheck.U.Sweep
