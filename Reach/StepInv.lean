module

public import Reach.Chain
public import Soulgem.SpecK.Templ
public import Soulgem.Model.CoreBase438
public meta import Soulgem.Model.Admits
import all Init.Control.State
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Order.Factories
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
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
public import Soulgem.CoreModel

@[expose] public section

/-! # The literal invariant along a whole log, and the per-item theorem with it -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-- Every `_lit` constant has the literal type. -/
def LitTy (env : VEnv) : Prop := ∀ s c, env.constants (litName s) = some c → c = ⟨0, strTy⟩

/-- The literal invariant: no constant under `_litq` or `_litv`, every `_lit` constant typed `String`. -/
structure LitInvK (env : VEnv) : Prop where
  nnr : NoNewRoots env
  ty : LitTy env

/-- A `_litv` literal name (`litNameV`), which `IsLitNameG` does not reserve. -/
def isLitVB : Name → Bool
  | .str (.str .anonymous "_litv") _ => true
  | _ => false

def NotRoot (x : Name) : Prop := IsLitNameG x = false ∧ isLitVB x = false

theorem NotRoot.ne {x : Name} (h : NotRoot x) (s : String) :
    x ≠ litName s ∧ x ≠ litNameQ s ∧ x ≠ litNameV s := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact absurd h.1 (by rw [isLitNameG_litName]; decide)
  · exact absurd h.1 (by rw [isLitNameG_litNameQ]; decide)
  · exact Bool.false_ne_true (h.2.symm.trans rfl)

theorem LitInvK.grow {e e' : VEnv} (h : LitInvK e) (hle : e ≤ e')
    (hn : ∀ c, e'.constants c ≠ none → e.constants c = none → NotRoot c) : LitInvK e' := by
  refine ⟨fun s => ⟨?_, ?_⟩, fun s c hc => ?_⟩
  · cases hq : e'.constants (litNameQ s) with
    | none => rfl
    | some c =>
      exact absurd rfl ((hn _ (by rw [hq]; exact Option.some_ne_none _) (h.nnr s).1).ne s).2.1
  · cases hq : e'.constants (litNameV s) with
    | none => rfl
    | some c =>
      exact absurd rfl ((hn _ (by rw [hq]; exact Option.some_ne_none _) (h.nnr s).2).ne s).2.2
  · cases he : e.constants (litName s) with
    | none => exact absurd rfl ((hn _ (by rw [hc]; exact Option.some_ne_none _) he).ne s).1
    | some c0 =>
      have h1 := hle.1 he
      rw [hc] at h1; cases h1
      exact h.ty s c he

theorem LitInvK.addDefEq {e : VEnv} (h : LitInvK e) (d : VDefEq) : LitInvK (e.addDefEq d) := ⟨h.nnr, h.ty⟩

theorem LitInvK.foldl_addDefEq {e : VEnv} (h : LitInvK e) (ds : List VDefEq) : LitInvK (ds.foldl VEnv.addDefEq e) :=
  h.grow (Nested.le_foldl_addDefEq _ _) fun c hc hn => by rw [foldl_addDefEq_constants] at hc; exact absurd hn hc

theorem LitInvK.addConst {e e' : VEnv} {n : Name} {ci : VConstant} (h : LitInvK e)
    (ha : e.addConst n ci = some e') (hn : NotRoot n) : LitInvK e' :=
  h.grow (VEnv.addConst_le ha) fun c hc he => by rw [addConst_new ha he hc]; exact hn

/-! ### The literal relations -/

theorem LitInvK.addLit {e e' : VEnv} {s : String} (h : LitInvK e)
    (ha : e.addConst (litVal s).name (litVal s).toVConstant = some e') : LitInvK e' := by
  refine ⟨h.nnr.addLit ha, fun t c hc => ?_⟩
  rw [addConst_constants ha] at hc
  dsimp only at hc
  split at hc
  · cases hc; rfl
  · exact h.ty t c hc

theorem litsIntroP_litInv {env env' : VEnv} {ss : List String} (h : LitsIntroP env ss env') (hI : LitInvK env) :
    LitInvK env' ∧ env ≤ env' ∧ ∀ s ∈ ss, env'.constants (litName s) ≠ none := by
  induction h with
  | nil => exact ⟨hI, .rfl, fun _ h => nomatch h⟩
  | @old env _ s _ ho _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih hI
    refine ⟨h1, h2, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ho
      rw [h2.1 hc]; exact Option.some_ne_none _
    · exact h3 t ht
  | @new env env₁ _ s _ _ _ ha _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (hI.addLit ha)
    have hle := VEnv.addConst_le ha
    refine ⟨h1, hle.trans h2, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · have : env₁.constants (litName t) = some (litVal t).toVConstant := by
        rw [addConst_constants ha]; exact ite_eq_left rfl
      rw [h2.1 this]; exact Option.some_ne_none _
    · exact h3 t ht

theorem litsEqP_litInv {env env' : VEnv} {ss : List String} (h : LitsEqP env ss env') (hI : LitInvK env) :
    LitInvK env' ∧ env ≤ env' := by
  induction h with
  | nil => exact ⟨hI, .rfl⟩
  | cons _ _ _ ih =>
    obtain ⟨h1, h2⟩ := ih (hI.addDefEq _)
    exact ⟨h1, VEnv.addDefEq_le.trans h2⟩

theorem LitInvK.litsEq {env env' : VEnv} {ss : List String} (hI : LitInvK env) (h : LitsEq env ss env') :
    LitInvK env' ∧ env ≤ env' :=
  litsEqP_litInv (h.toP hI.nnr).1 hI

theorem litVal_typed_of_templ {env : VEnv} (hT : TemplCore0 env) : ∀ s, DefWF env (litVal s) := templ_hasType hT

theorem LitInvK.litsPre {E : List KDecl} {d : Declaration} {envP env : VEnv} (hI : LitInvK envP)
    (h : LitsPre E d envP env) (hT : declLits d = [] ∨ ∀ s, DefWF envP (litVal s)) :
    LitInvK env ∧ envP ≤ env ∧ ∀ s ∈ declLits d, env.constants (litName s) = some ⟨0, strTy⟩ := by
  obtain ⟨envI, hIn, hEq⟩ := h
  have hIP : LitsIntroP envP (declLits d) envI ∧ NoNewRoots envI := by
    rcases hT with hd | hT
    · rw [hd] at hIn ⊢; cases hIn; exact ⟨.nil, hI.nnr⟩
    · exact hIn.toP hT hI.nnr
  obtain ⟨hI1, hle1, hpres⟩ := litsIntroP_litInv hIP.1 hI
  obtain ⟨hI2, hle2⟩ := hI1.litsEq hEq
  refine ⟨hI2, hle1.trans hle2, fun s hs => ?_⟩
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hpres s hs)
  have hc' := hle2.1 hc
  rw [hc', hI2.ty s c hc']

/-! ### Block steps: the names they add -/

def GrowRoot (r : String) (e e' : VEnv) : Prop :=
  e ≤ e' ∧ ∀ x, e'.constants x ≠ none → e.constants x = none → rootP x = some r

theorem GrowRoot.refl (r : String) (e : VEnv) : GrowRoot r e e := ⟨.rfl, fun _ h h' => absurd h' h⟩

theorem GrowRoot.trans {r : String} {a b c : VEnv} (h1 : GrowRoot r a b) (h2 : GrowRoot r b c) : GrowRoot r a c := by
  refine ⟨h1.1.trans h2.1, fun x hc ha => ?_⟩
  cases hb : b.constants x with
  | none => exact h2.2 x hc hb
  | some _ => exact h1.2 x (by rw [hb]; exact Option.some_ne_none _) ha

theorem GrowRoot.addDefEq (r : String) (e : VEnv) (d : VDefEq) : GrowRoot r e (e.addDefEq d) :=
  ⟨VEnv.addDefEq_le, fun _ hc ha => absurd ha hc⟩

theorem addPiProj_root {r : RBlock} {j : Nat} {c : SCtor} {env env' : VEnv}
    (h : r.addPiProj (piNames r j) j c env = some env') : GrowRoot "_litj" env env' := by
  obtain ⟨e, he, rfl⟩ := Nested.addPiProj_spec h
  obtain ⟨-, -, hle, hcs, -, -⟩ := addFold_spec he
  refine ⟨hle.trans (Nested.le_foldl_addDefEq _ _), fun x hx hn => ?_⟩
  rw [foldl_addDefEq_constants] at hx
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx
  rcases hcs x ci hci with ⟨p, hp, hpx, -⟩ | h0
  · subst hpx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact rootS_prefixRoot _ _
  · rw [hn] at h0; cases h0

theorem piEnvK_root {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {r : RBlock} {env env' : VEnv} (h : piEnvK kp tys r env = some env') :
    GrowRoot "_litj" env env' := by
  unfold piEnvK at h
  refine foldlM_inv (P := GrowRoot "_litj" env) _ (fun j _ e e' he hs => he.trans ?_) (GrowRoot.refl _ env) h
  split at hs
  · obtain rfl := Option.some.inj hs
    exact GrowRoot.refl _ _
  · split at hs
    · cases hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨e₁, h₁, h₂⟩ := hs
    refine (addPiProj_root h₁).trans ?_
    split at h₂
    · obtain rfl := Option.some.inj h₂
      exact GrowRoot.addDefEq _ _ _
    · obtain rfl := Option.some.inj h₂
      exact GrowRoot.refl _ _

theorem notRoot_of_litj {x : Name} (h : rootP x = some "_litj") : NotRoot x := by
  refine ⟨?_, ?_⟩
  · unfold IsLitNameG; split
    · simp [rootP, rootS] at h
    · simp [rootP, rootS] at h
    · rfl
  · unfold isLitVB; split
    · simp [rootP, rootS] at h
    · rfl

theorem LitInvK.pi {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {r : RBlock} {env env' : VEnv} (hI : LitInvK env)
    (h : piEnvK kp tys r env = some env') : LitInvK env' :=
  let hg := piEnvK_root h
  hI.grow hg.1 fun c hc hn => notRoot_of_litj (hg.2 c hc hn)

theorem notRoot_of_list {l : List Name} (hl : ∀ x ∈ l, IsLitNameG x = false) (hv : l.all (!isLitVB ·) = true) :
    ∀ x ∈ l, NotRoot x := fun x hx =>
  ⟨hl x hx, by simpa using List.all_eq_true.mp hv x hx⟩

theorem LitInvK.plain {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {b : SBlock} {env env' envπ : VEnv} (hI : LitInvK env)
    (hadd : b.add kp env = some env')
    (hn : ∀ x ∈ (BlockModel.typeConsts b ++ BlockModel.ctorConsts b ++ BlockModel.recConsts kp b).map (·.1), IsLitNameG x = false)
    (hv : ((BlockModel.typeConsts b ++ BlockModel.ctorConsts b ++ BlockModel.recConsts kp b).map (·.1)).all (!isLitVB ·) = true)
    (hπ : piEnvK kp tys (RBlock.plain b) (plainEnvK kp tys b env') = some envπ) : LitInvK envπ := by
  have hle : env ≤ plainEnvK kp tys b env' :=
    (Nested.add_le hadd).trans (plainEnvK_le tys b env')
  have h1 : LitInvK (plainEnvK kp tys b env') := hI.grow hle fun c hc hnone => by
    rw [plainEnvK_constants] at hc
    have hd : Dom (b.addEta kp env') c := by
      unfold Dom; rw [addEta_constants]; exact hc
    exact notRoot_of_list hn hv c (Nested.plain_new_names hadd hd fun hd' => hd' hnone)
  exact h1.pi hπ

theorem LitInvK.nested {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {tr : Translated} {b : SBlock} {nuser : Nat}
    {rec : List RBlock} {fams : List Fam} {env env' envπ : VEnv} (hI : LitInvK env)
    (hadd : addNested kp tr b nuser env = some env')
    (hn : ∀ x ∈ (Nested.nTypeConsts b nuser ++ Nested.nCtorConsts tr b nuser ++ Nested.nRecConsts kp tr b nuser).map (·.1),
      IsLitNameG x = false)
    (hv : ((Nested.nTypeConsts b nuser ++ Nested.nCtorConsts tr b nuser ++ Nested.nRecConsts kp tr b nuser).map (·.1)).all
      (!isLitVB ·) = true)
    (hπ : piEnvK kp tys { b, nuser, tr } (addCertified kp tr b nuser rec fams env') = some envπ) :
    LitInvK envπ := by
  have hle : env ≤ addCertified kp tr b nuser rec fams env' :=
    (show env ≤ env' by
        obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec hadd
        exact (((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1).trans (addFold_spec h3).2.2.1).trans
          (by unfold Nested.nIotaFold; exact Nested.le_foldl_addDefEq _ _)).trans
      (Nested.le_foldl_addDefEq _ _)
  have h1 : LitInvK (addCertified kp tr b nuser rec fams env') := hI.grow hle fun c hc hnone =>
    notRoot_of_list hn hv c (Nested.nested_new_names hadd hc fun hd' => hd' hnone)
  exact h1.pi hπ

theorem quotNames_notRoot : ∀ c ∈ QuotId.quotNames, NotRoot c := by
  intro c hc
  simp only [QuotId.quotNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem LitInvK.quot {kp : Soulgem.Spec.KProfile} {env env' : VEnv} (hI : LitInvK env) (h : Soulgem.Spec.addQuotK kp env = some env') : LitInvK env' :=
  hI.grow (QuotId.addQuot_le h) fun c hc hn =>
    quotNames_notRoot c (QuotId.addQuot_new h c hc fun hd => hd hn)

/-! ### One lemma per `AdmitsK` constructor -/

theorem LitInvK.defn {E : List KDecl} {d : Declaration} {envP env env' envQ : VEnv} {ci : VDefVal}
    {ss : List String} (hI : LitInvK envP) (hP : LitsPre E d envP env) (hT : declLits d = [] ∨ ∀ s, DefWF envP (litVal s))
    (hadd : env.addConst ci.name ci.toVConstant = some env') (hn : IsLitNameG ci.name = false)
    (hv : isLitVB ci.name = false) (hQ : LitsEq (env'.addDefEq ci.toDefEq) ss envQ) : LitInvK envQ :=
  (((hI.litsPre hP hT).1.addConst hadd ⟨hn, hv⟩).addDefEq _).litsEq hQ |>.1

theorem LitInvK.opaq {E : List KDecl} {d : Declaration} {envP env env' envQ : VEnv} {ci : VDefVal}
    {ss : List String} (hI : LitInvK envP) (hP : LitsPre E d envP env) (hT : declLits d = [] ∨ ∀ s, DefWF envP (litVal s))
    (hadd : env.addConst ci.name ci.toVConstant = some env') (hn : IsLitNameG ci.name = false)
    (hv : isLitVB ci.name = false) (hQ : LitsEq env' ss envQ) : LitInvK envQ :=
  ((hI.litsPre hP hT).1.addConst hadd ⟨hn, hv⟩).litsEq hQ |>.1

theorem LitInvK.plainStep {kp : Soulgem.Spec.KProfile} {E : List KDecl} {d : Declaration} {tys : List InductiveType} {b : SBlock}
    {envP env env' envπ envQ : VEnv} {ss : List String} (hI : LitInvK envP) (hP : LitsPre E d envP env)
    (hT : declLits d = [] ∨ ∀ s, DefWF envP (litVal s)) (hadd : b.add kp env = some env')
    (hn : ∀ x ∈ (BlockModel.typeConsts b ++ BlockModel.ctorConsts b ++ BlockModel.recConsts kp b).map (·.1),
      IsLitNameG x = false)
    (hv : ((BlockModel.typeConsts b ++ BlockModel.ctorConsts b ++ BlockModel.recConsts kp b).map (·.1)).all
      (!isLitVB ·) = true)
    (hπ : piEnvK kp tys (RBlock.plain b) (plainEnvK kp tys b env') = some envπ) (hQ : LitsEq envπ ss envQ) :
    LitInvK envQ :=
  ((hI.litsPre hP hT).1.plain hadd hn hv hπ).litsEq hQ |>.1

theorem LitInvK.nestedStep {kp : Soulgem.Spec.KProfile} {E : List KDecl} {d : Declaration} {tys : List InductiveType} {tr : Translated}
    {b : SBlock} {nuser : Nat} {rec : List RBlock} {fams : List Fam} {envP env env' envπ envQ : VEnv}
    {ss : List String} (hI : LitInvK envP) (hP : LitsPre E d envP env) (hT : declLits d = [] ∨ ∀ s, DefWF envP (litVal s))
    (hadd : addNested kp tr b nuser env = some env')
    (hn : ∀ x ∈ (Nested.nTypeConsts b nuser ++ Nested.nCtorConsts tr b nuser ++
      Nested.nRecConsts kp tr b nuser).map (·.1), IsLitNameG x = false)
    (hv : ((Nested.nTypeConsts b nuser ++ Nested.nCtorConsts tr b nuser ++
      Nested.nRecConsts kp tr b nuser).map (·.1)).all (!isLitVB ·) = true)
    (hπ : piEnvK kp tys { b, nuser, tr } (addCertified kp tr b nuser rec fams env') = some envπ)
    (hQ : LitsEq envπ ss envQ) : LitInvK envQ :=
  ((hI.litsPre hP hT).1.nested hadd hn hv hπ).litsEq hQ |>.1

/-! ### The base -/

theorem coreConsts_notRoot :
    (Core.coreConsts.map (·.1)).all (fun n => !IsLitNameG n && !isLitVB n) = true := by decide

theorem litInvK_coreEnvOf (S : List Core.CoreGroup) : LitInvK (Core.coreEnvOf S) := by
  have hnr : ∀ n c, (Core.coreEnvOf S).constants n = some c → NotRoot n := by
    intro n c h
    have hm := (List.mem_filter.mp (Core.lookupC_mem h)).1
    have := List.all_eq_true.mp coreConsts_notRoot n (List.mem_map.mpr ⟨_, hm, rfl⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this
  refine ⟨fun s => ⟨?_, ?_⟩, fun s c hc => absurd rfl ((hnr _ _ hc).ne s).1⟩
  · cases h : (Core.coreEnvOf S).constants (litNameQ s) with
    | none => rfl
    | some c => exact absurd rfl ((hnr _ _ h).ne s).2.1
  · cases h : (Core.coreEnvOf S).constants (litNameV s) with
    | none => rfl
    | some c => exact absurd rfl ((hnr _ _ h).ne s).2.2

theorem coreConsts438_notRoot :
    (Core.coreConsts438.map (·.1)).all (fun n => !IsLitNameG n && !isLitVB n) = true := by decide

theorem litInvK_coreEnvOf438 (S : List Core.CoreGroup) : LitInvK (Core.coreEnvOf438 S) := by
  have hnr : ∀ n c, (Core.coreEnvOf438 S).constants n = some c → NotRoot n := by
    intro n c h
    have hm := (List.mem_filter.mp (Core.lookupC_mem h)).1
    have := List.all_eq_true.mp coreConsts438_notRoot n (List.mem_map.mpr ⟨_, hm, rfl⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this
  refine ⟨fun s => ⟨?_, ?_⟩, fun s c hc => absurd rfl ((hnr _ _ hc).ne s).1⟩
  · cases h : (Core.coreEnvOf438 S).constants (litNameQ s) with
    | none => rfl
    | some c => exact absurd rfl ((hnr _ _ h).ne s).2.1
  · cases h : (Core.coreEnvOf438 S).constants (litNameV s) with
    | none => rfl
    | some c => exact absurd rfl ((hnr _ _ h).ne s).2.2

theorem litInvK_coreEnvOfK (p : Soulgem.Spec.KProfile) (S : List Core.CoreGroup) :
    LitInvK (Core.coreEnvOfK p S) := by
  unfold Core.coreEnvOfK
  cases p.quotMax1
  · exact litInvK_coreEnvOf S
  · exact litInvK_coreEnvOf438 S

/-! ### The per-item theorem: `item_image_at_prefix` with the invariant in place of its root, literal and cover
hypotheses -/

theorem all_of_sublist {α : Type} {p : α → Bool} {l l' : List α} (hs : l.Sublist l') (h : l'.all p = true) :
    l.all p = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (hs.subset hx)

theorem item_image_step {base : VEnv} (hbase : HBase base) {zE : List KDecl}
    {zConsts : List (Name × VConstant)} {zDefs : List (Name × VDefEq)} {zRcs : List RBlock}
    (hlink : linkB km base zE zConsts zDefs zRcs = true) {n : Name} {lps : List Name} {ty val : Expr} {ci : VDefVal}
    (hgood : CheckerReach.GoodB.closureGoodB km.prof (zConsts.map Prod.fst) zE zRcs (recView km zE zRcs) zConsts ty val = true)
    {zLits : List String}
    (hz : DefImage km.prof (defValOf zE) (recView km zE zRcs) (zEnvOf (zConsts ++ litConsts zLits) zDefs) zRcs n lps ty val ci)
    {Ef E : List KDecl} {d : Declaration} {envP env : VEnv} {rec : List RBlock} (hA : AdmitsK km base E envP rec)
    (hI : LitInvK envP) (hP : LitsPre E d envP env) (hT : declLits d = [] ∨ ∀ s, DefWF envP (litVal s))
    (hsub : zE.Sublist E) (hpre : E <+: Ef) (hfree : Ef.all auxFreeB = true) (hzl : ∀ s ∈ zLits, s ∈ declLits d) :
    DefImage km.prof (defValOf E) (recView km E rec) env rec n lps ty val ci ∧
      zEnvOf (zConsts ++ litConsts zLits) zDefs ≤ env ∧ LitInvK env := by
  obtain ⟨hI', -, hL⟩ := hI.litsPre hP hT
  have hcov : NestedIn km zRcs → AuxCover zE E := fun _ =>
    auxCover_of_free (all_of_sublist hpre.sublist hfree) zE
  obtain ⟨h1, h2⟩ := item_image_at_prefix hbase hlink hgood hz hA hP hsub hcov hI'.nnr
    (fun s hs => hL s (hzl s hs))
  exact ⟨h1, h2, hI'⟩

/-! ### Composition over a whole log -/

def PK (km : Soulgem.SpecK.KMode) (Inv : Nat → VEnv → List RBlock → Prop) (base : VEnv) (E : List KDecl) (k : Nat) : Prop :=
  ∃ env rec, AdmitsK km base (E.take k) env rec ∧ LitInvK env ∧ Inv k env rec

theorem pk_zero {Inv : Nat → VEnv → List RBlock → Prop} {S : List Core.CoreGroup} (E : List KDecl)
    (h0 : Inv 0 (Core.coreEnvOfK km.prof S) []) : PK km Inv (Core.coreEnvOfK km.prof S) E 0 :=
  ⟨_, _, by rw [List.take_zero]; exact .base, litInvK_coreEnvOfK km.prof S, h0⟩

theorem pk_chain {Inv : Nat → VEnv → List RBlock → Prop} {base : VEnv} {E : List KDecl}
    (h0 : PK km Inv base E 0) (hs : ∀ k < E.length, PK km Inv base E k → PK km Inv base E (k + 1)) :
    ∀ k ≤ E.length, PK km Inv base E k
  | 0, _ => h0
  | k + 1, hk => hs k hk (pk_chain h0 hs k (Nat.le_of_succ_le hk))

theorem acceptsK_of_steps {S : List Core.CoreGroup} (hS : Core.Closed S) {E : List KDecl}
    {Inv : Nat → VEnv → List RBlock → Prop} (h0 : Inv 0 (Core.coreEnvOfK km.prof S) [])
    (hs : ∀ k < E.length, PK km Inv (Core.coreEnvOfK km.prof S) E k → PK km Inv (Core.coreEnvOfK km.prof S) E (k + 1)) :
    AcceptsK km E := by
  obtain ⟨env, rec, hA, -, -⟩ := pk_chain (pk_zero E h0) hs E.length (Nat.le_refl _)
  rw [List.take_length] at hA
  exact ⟨S, hS, env, rec, hA⟩

theorem acceptsK_of_steps_nil : AcceptsK km [] :=
  acceptsK_of_steps (S := []) (fun _ h => nomatch h) (Inv := fun _ _ _ => True) trivial
    (fun _ hk => absurd hk (Nat.not_lt_zero _))

end Soulgem.SpecK.Transfer
