module

public import Sgcheck.U.SpecPass
public import Reach.TabInd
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
import all Lean.Expr
import all Lean.Level
public import Soulgem.SpecK.NatOps.NatCoreData

@[expose] public section

/-! # Literal phase and step frame for `AdmitsKT` -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.SpecK.NatOps Soulgem.BlockModel

def LitPhase (E : List KDecl) (d : Declaration) (envP env : VEnv) : Prop :=
  LitsPre E d envP env ∧ envP ≤ env ∧
    (∀ c, (∀ s ∈ declLits d, c ≠ litName s) → env.constants c = envP.constants c) ∧
    (∀ s ∈ declLits d, envP.constants (litName s) = none →
      env.constants (litName s) = some ⟨0, strTy⟩ ∧ env.defeqs (litRule s)) ∧
    ∀ dd, env.defeqs dd ↔ envP.defeqs dd ∨ ∃ s ∈ declLits d, envP.constants (litName s) = none ∧ dd = litRule s

/-- The literal part of the chain invariant at the log `E` and its environment. -/
structure Frame (kL : Nat) (E : List KDecl) (env : VEnv) : Prop where
  lit : LitInvK env
  nolit : E.length ≤ kL → ((E.map KDecl.decl).flatMap declLits) = []
  templ : kL ≤ E.length → TemplAny env

/-- An entry's literal condition: before `kL` it has no literal, from `kL` on its names are template-free. -/
def LitCond (kL : Nat) (E : List KDecl) (d : Declaration) (names : List Name) : Prop :=
  E.length < kL ∧ declLits d = [] ∨ kL ≤ E.length ∧ ∀ n ∈ names, templFreeB n = true

theorem litPhase_exists {kL : Nat} {E : List KDecl} {envP : VEnv} (d : Declaration) (hF : Frame kL E envP)
    (hc : E.length < kL ∧ declLits d = [] ∨ kL ≤ E.length) : ∃ env, LitPhase E d envP env := by
  rcases hc with ⟨-, hl⟩ | hk
  · refine ⟨envP, litsPre_of_nil hl, .rfl, fun _ _ => rfl, fun s hs => by simp [hl] at hs, fun dd => by simp [hl]⟩
  · obtain ⟨env, h1, h2, h3, h4, h5⟩ := litsPre_templ (E := E) (d := d) (hF.templ hk) hF.lit
    exact ⟨env, h1, h2, h3, h4, h5⟩

theorem lit_close_val_Q {kL : Nat} {E : List KDecl} {envP env env' : VEnv} {d : Declaration}
    {n : Name} {ci : VConstant} {dq : Option VDefEq} (hF : Frame kL E envP)
    (hadd : env.addConst n ci = some env')
    (hlit : E.length < kL ∧ declLits d = [] ∨ kL ≤ E.length ∧ templFreeB n = true) :
    LitsEq (addDq env' dq) (litsNew E d env (addDq env' dq)) (addDq env' dq) := by
  have hnil : litsNew E d env (addDq env' dq) = [] := by
    rcases hlit with ⟨hkL, hl⟩ | ⟨-, hfree⟩
    · unfold litsNew; rw [hF.nolit (Nat.le_of_lt hkL), hl]; rfl
    · exact litsNew_nil_of_ready fun s =>
        (litReadyG_addDq env' dq s).trans (litReadyG_addConst hadd hfree s)
  exact hnil ▸ .nil

theorem lit_close_val {kL : Nat} {E : List KDecl} {envP env env' : VEnv} {d : Declaration} {recs : List KRec}
    {n : Name} {ci : VConstant} {dq : Option VDefEq} (hF : Frame kL E envP) (hL : LitPhase E d envP env)
    (hadd : env.addConst n ci = some env') (hnG : IsLitNameG n = false) (hv : isLitVB n = false)
    (hlit : E.length < kL ∧ declLits d = [] ∨ kL ≤ E.length ∧ templFreeB n = true)
    (hTk : E.length + 1 = kL → TemplAny (addDq env' dq)) :
    LitsEq (addDq env' dq) (litsNew E d env (addDq env' dq)) (addDq env' dq) ∧
      Frame kL (E ++ [⟨d, recs⟩]) (addDq env' dq) := by
  have hnil : litsNew E d env (addDq env' dq) = [] := by
    rcases hlit with ⟨hkL, hl⟩ | ⟨-, hfree⟩
    · unfold litsNew; rw [hF.nolit (Nat.le_of_lt hkL), hl]; rfl
    · exact litsNew_nil_of_ready fun s =>
        (litReadyG_addDq env' dq s).trans (litReadyG_addConst hadd hfree s)
  have hTW : declLits d = [] ∨ ∀ s, DefWF envP (litVal s) := by
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · exact Or.inl hl
    · exact Or.inr (TemplAny.hasType (hF.templ hkL))
  have hle : envP ≤ addDq env' dq := hL.2.1.trans ((VEnv.addConst_le hadd).trans (le_addDq env' dq))
  refine ⟨hnil ▸ .nil, ?_, ?_, ?_⟩
  · exact ((hF.lit.litsPre hL.1 hTW).1.addConst hadd ⟨hnG, hv⟩).addDq dq
  · intro hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · rw [List.map_append, List.flatMap_append, hF.nolit (by omega)]; simp [hl]
    · omega
  · intro hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hkk : kL ≤ E.length
    · exact TemplAny.mono (hF.templ hkk) hle
    · exact hTk (by omega)


/-! ## Blocks: the same bookkeeping from an `Adds` description of the step's environment -/

theorem consts_of_adds {env env' : VEnv} {cs : List (Name × VConstant)} {ds : List VDefEq}
    (hAd : Adds env env' cs ds) (hfree : ∀ x ∈ cs, templFreeB x.1 = true) :
    ∀ c, templFreeB c = false → env'.constants c = env.constants c := by
  intro c hc
  rw [hAd.consts c, lookC_none]
  · rfl
  · intro hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    rw [hfree x hx] at hc; cases hc

theorem lit_close_blk {kL : Nat} {E : List KDecl} {envP env envπ : VEnv} {d : Declaration} {recs : List KRec}
    (hF : Frame kL E envP) (hL : LitPhase E d envP env) (hle : env ≤ envπ) (hI : LitInvK envπ)
    (hlit : E.length < kL ∧ declLits d = [] ∨ kL ≤ E.length ∧ ∀ c, templFreeB c = false → envπ.constants c = env.constants c)
    (hTk : E.length + 1 = kL → TemplAny envπ) :
    LitsEq envπ (litsNew E d env envπ) envπ ∧ Frame kL (E ++ [⟨d, recs⟩]) envπ := by
  have hnil : litsNew E d env envπ = [] := by
    rcases hlit with ⟨hkL, hl⟩ | ⟨-, hc⟩
    · unfold litsNew; rw [hF.nolit (Nat.le_of_lt hkL), hl]; rfl
    · exact litsNew_nil_of_ready fun s => litReadyG_congr hc s
  refine ⟨hnil ▸ .nil, hI, ?_, ?_⟩
  · intro hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · rw [List.map_append, List.flatMap_append, hF.nolit (by omega)]; simp [hl]
    · omega
  · intro hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hkk : kL ≤ E.length
    · exact TemplAny.mono (hF.templ hkk) (hL.2.1.trans hle)
    · exact hTk (by omega)


/-! ## The template pins as a Bool over the sweep's exact constants and equations -/

def pinsB (cs : List (Name × VConstant)) (ds : List (Name × VDefEq)) (env : VEnv)
    (avail : VDefEq → List VDefEq) : Bool :=
  cs.all (Soulgem.SpecK.constB env) && ds.all fun p => (avail p.2).any fun q => Soulgem.SpecK.Transfer.defEqB q p.2

def templCoreB (env : VEnv) (avail : VDefEq → List VDefEq) : Bool :=
  pinsB (natCoreConsts ++ templConsts) (natCoreDefs ++ templDefs) env avail

def templCoreB438 (env : VEnv) (avail : VDefEq → List VDefEq) : Bool :=
  pinsB (Soulgem.SpecK.Pin438.NatOps.natCoreConsts ++ Soulgem.SpecK.Pin438.templConsts)
    (Soulgem.SpecK.Pin438.NatOps.natCoreDefs ++ Soulgem.SpecK.Pin438.templDefs) env avail

/-! ## The plain step -/

theorem litsNew_nil_cond {kL : Nat} {E : List KDecl} {envP env envB : VEnv} {d : Declaration}
    (hF : Frame kL E envP)
    (hlit : E.length < kL ∧ declLits d = [] ∨ kL ≤ E.length ∧
      ∀ c, templFreeB c = false → envB.constants c = env.constants c) : litsNew E d env envB = [] := by
  rcases hlit with ⟨hkL, hl⟩ | ⟨-, hc⟩
  · unfold litsNew; rw [hF.nolit (Nat.le_of_lt hkL), hl]; rfl
  · exact litsNew_nil_of_ready fun s => litReadyG_congr hc s

theorem Frame.succ {kL : Nat} {E : List KDecl} {envP env envQ : VEnv} {d : Declaration} {recs : List KRec}
    (hF : Frame kL E envP) (hL : LitPhase E d envP env) (hle : env ≤ envQ) (hI : LitInvK envQ)
    (hl0 : E.length < kL → declLits d = []) (hTk : E.length + 1 = kL → TemplAny envQ) :
    Frame kL (E ++ [⟨d, recs⟩]) envQ := by
  refine ⟨hI, ?_, ?_⟩
  · intro hk
    simp only [List.length_append, List.length_singleton] at hk
    rw [List.map_append, List.flatMap_append, hF.nolit (by omega)]
    simp [hl0 (by omega)]
  · intro hk
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hkk : kL ≤ E.length
    · exact TemplAny.mono (hF.templ hkk) (hL.2.1.trans hle)
    · exact hTk (by omega)

theorem plain_step {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} {envP env env' envπ : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {b : SBlock}
    (hA : AdmitsKT km ax base E envP rec) (hF : Frame kL E envP)
    (hL : LitPhase E (.inductDecl lps nps tys false) envP env)
    (hPrem : PlainPrem km base E envP env env' envπ rec lps nps tys recs n b)
    (hRef : plainRefusedB km.prof tys b = true)
    (hTy : ∃ env₁ env₂, b.withTypes env = some env₁ ∧ addFold env₁ (ctorConsts b) = some env₂ ∧
      Typed env₂ (plainGen km.prof tys b) envπ)
    (hv : ((typeConsts b ++ ctorConsts b ++ recConsts km.prof b).map (·.1)).all (!isLitVB ·) = true)
    (hlit : E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨
      kL ≤ E.length ∧ (blockCs km.prof b).all (fun x => templFreeB x.1) = true)
    (hTk : E.length + 1 = kL → TemplAny envπ) :
    AdmitsKT km ax base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ (rec ++ [RBlock.plain b]) ∧
      Frame kL (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hPrem
  have hAd := ((adds_add h4).trans (adds_plainEnvK tys b env')).trans (adds_piEnvK h11)
  simp only [List.nil_append] at hAd
  have hlit' : E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨ kL ≤ E.length ∧
      ∀ c, templFreeB c = false → envπ.constants c = env.constants c := by
    rcases hlit with h | ⟨hk, hfree⟩
    · exact .inl h
    · refine .inr ⟨hk, consts_of_adds hAd (fun x hx => ?_)⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact piCs_templFree tys _ x hx
      · exact List.all_eq_true.mp hfree x hx
  have hnil := litsNew_nil_cond hF hlit'
  have hQ : LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envπ := hnil ▸ .nil
  have hTW : declLits (.inductDecl lps nps tys false) = [] ∨ ∀ s, DefWF envP (litVal s) := by
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · exact Or.inl hl
    · exact Or.inr (TemplAny.hasType (hF.templ hkL))
  have hI := LitInvK.plainStep hF.lit hL.1 hTW h4 h10 hv h11 hQ
  refine ⟨AdmitsKT.plain hA ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hRef hTy hQ, ?_⟩
  refine Frame.succ hF hL ?_ hI (fun hk => ?_) hTk
  · exact (Nested.add_le h4).trans ((plainEnvK_le tys b env').trans (piEnvK_le h11))
  · rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · exact hl
    · omega


/-! ## The nested step -/

open Soulgem.Nested in
/-- What `addNested` adds: the recursors, the constructors, the types (the last added first), then the iota rules. -/
def nestCs (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) : List (Name × VConstant) :=
  (nRecConsts kp tr b nuser).reverse ++ (nCtorConsts tr b nuser).reverse ++ (nTypeConsts b nuser).reverse

/-- The equations the nested step adds before the hidden projections. -/
def nestDs (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (fams : List Fam) : List VDefEq :=
  (nestedRecs kp tr b nuser).flatMap (·.iota) ++ certTypings kp tr b nuser rec fams

theorem adds_addNested {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} {env env' : VEnv}
    (h : addNested kp tr b nuser env = some env') :
    Adds env env' (nestCs kp tr b nuser) ((nestedRecs kp tr b nuser).flatMap (·.iota)) := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec h
  have := (((adds_addFold h1).trans (adds_addFold h2)).trans (adds_addFold h3)).trans
    (adds_foldl_addDefEq ((nestedRecs kp tr b nuser).flatMap (·.iota)) e₃)
  simpa [nestCs, Nested.nIotaFold, List.append_assoc] using this

theorem adds_addCertified {kp : Soulgem.Spec.KProfile} (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock) (fams : List Fam)
    (env : VEnv) : Adds env (addCertified kp tr b nuser rec fams env) [] (certTypings kp tr b nuser rec fams) :=
  adds_foldl_addDefEq _ env

theorem addNested_le' {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} {env env' : VEnv}
    (h : addNested kp tr b nuser env = some env') : env ≤ env' := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := Nested.addNested_spec h
  exact ((addFold_spec h1).2.2.1.trans (addFold_spec h2).2.2.1 |>.trans (addFold_spec h3).2.2.1).trans
    (Nested.le_foldl_addDefEq _ _)

def blockFreeB (kp : Soulgem.Spec.KProfile) (b : SBlock) : Bool := (blockCs kp b).all fun x => templFreeB x.1
def nestFreeB (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool := (nestCs kp tr b nuser).all fun x => templFreeB x.1

theorem nested_step {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} {envP env env' envπ : VEnv} {rec : List RBlock}
    {lps : List Name} {nps : Nat} {tys : List InductiveType} {recs : List KRec} {n : Nat} {ud : UDecl} {b : SBlock}
    {tr : Translated} {fams : List Fam}
    (hA : AdmitsKT km ax base E envP rec) (hF : Frame kL E envP)
    (hL : LitPhase E (.inductDecl lps nps tys false) envP env)
    (hPrem : NestedPrem km base E envP env env' envπ rec lps nps tys recs n ud b tr fams)
    (hTy : Typed env (nestedGen km.prof tys tr b ud.types.length rec fams) envπ)
    (hData : nestedDataB km.prof tr b ud.types.length = true)
    (hRef : Lean4Lean.VEnv.Glued.NestedRefused km.prof tys tr b ud.types.length rec fams)
    (hExt : Lean4Lean.VEnv.Glued.NestedExtra km.prof tr b ud.types.length rec env)
    (hv : ((Nested.nTypeConsts b ud.types.length ++ Nested.nCtorConsts tr b ud.types.length ++
      Nested.nRecConsts km.prof tr b ud.types.length).map (·.1)).all (!isLitVB ·) = true)
    (hlit : E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨
      kL ≤ E.length ∧ nestFreeB km.prof tr b ud.types.length = true)
    (hTk : E.length + 1 = kL → TemplAny envπ) :
    AdmitsKT km ax base (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ
        (rec ++ [{ b, nuser := ud.types.length, tr }]) ∧
      Frame kL (E ++ [⟨.inductDecl lps nps tys false, recs⟩]) envπ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hPrem
  have hAd := ((adds_addNested h5).trans (adds_addCertified tr b ud.types.length rec fams env')).trans
    (adds_piEnvK h14)
  have hlit' : E.length < kL ∧ declLits (.inductDecl lps nps tys false) = [] ∨ kL ≤ E.length ∧
      ∀ c, templFreeB c = false → envπ.constants c = env.constants c := by
    rcases hlit with h | ⟨hk, hfree⟩
    · exact .inl h
    · refine .inr ⟨hk, consts_of_adds hAd (fun x hx => ?_)⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact piCs_templFree tys _ x hx
      · simp only [List.nil_append] at hx
        exact List.all_eq_true.mp hfree x hx
  have hnil := litsNew_nil_cond hF hlit'
  have hQ : LitsEq envπ (litsNew E (.inductDecl lps nps tys false) env envπ) envπ := hnil ▸ .nil
  have hTW : declLits (.inductDecl lps nps tys false) = [] ∨ ∀ s, DefWF envP (litVal s) := by
    rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · exact Or.inl hl
    · exact Or.inr (TemplAny.hasType (hF.templ hkL))
  have hI := LitInvK.nestedStep hF.lit hL.1 hTW h5 h13 hv h14 hQ
  refine ⟨AdmitsKT.nested hA ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ hTy hData hRef hExt hQ, ?_⟩
  refine Frame.succ hF hL ?_ hI (fun hk => ?_) hTk
  · exact (addNested_le' h5).trans (addCertified_le.trans (piEnvK_le h14))
  · rcases hlit with ⟨-, hl⟩ | ⟨hkL, -⟩
    · exact hl
    · omega


/-! ## Definitions, theorems, opaques, and the quotient -/

theorem defn_step {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} {envP env env' : VEnv} {rec : List RBlock}
    {dv : DefinitionVal} {ci : VDefVal}
    (hA : AdmitsKT km ax base E envP rec) (hF : Frame kL E envP) (hL : LitPhase E (.defnDecl dv) envP env)
    (hsafe : dv.safety = .safe)
    (himg : DefImage km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec dv.name dv.levelParams dv.type dv.value ci)
    (hwf : DefWF env ci) (hadd : env.addConst ci.name ci.toVConstant = some env') (hname : ci.name = dv.name)
    (hst : stagesK E (.defnDecl dv) = true) (hnG : IsLitNameG dv.name = false) (hv : isLitVB dv.name = false)
    (hlit : E.length < kL ∧ declLits (.defnDecl dv) = [] ∨ kL ≤ E.length ∧ templFreeB dv.name = true)
    (hTk : E.length + 1 = kL → TemplAny (addDq env' (some ci.toDefEq))) :
    AdmitsKT km ax base (E ++ [⟨.defnDecl dv, []⟩]) (addDq env' (some ci.toDefEq)) rec ∧
      Frame kL (E ++ [⟨.defnDecl dv, []⟩]) (addDq env' (some ci.toDefEq)) := by
  obtain ⟨hQ, hFr⟩ := lit_close_val (recs := []) (dq := some ci.toDefEq) hF hL hadd (hname ▸ hnG) (hname ▸ hv)
    (hlit.imp id (fun ⟨h, h'⟩ => ⟨h, hname ▸ h'⟩)) hTk
  exact ⟨AdmitsKT.defn hA hsafe himg hwf hadd hst hL.1 hnG hQ, hFr⟩

theorem thm_step {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} {envP env env' : VEnv} {rec : List RBlock}
    {tv : TheoremVal} {ci : VDefVal}
    (hA : AdmitsKT km ax base E envP rec) (hF : Frame kL E envP) (hL : LitPhase E (.thmDecl tv) envP env)
    (himg : DefImage km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec tv.name tv.levelParams tv.type tv.value ci)
    (hwf : DefWF env ci) (hadd : env.addConst ci.name ci.toVConstant = some env') (hname : ci.name = tv.name)
    (hst : stagesK E (.thmDecl tv) = true) (hnG : IsLitNameG tv.name = false) (hv : isLitVB tv.name = false)
    (hlit : E.length < kL ∧ declLits (.thmDecl tv) = [] ∨ kL ≤ E.length ∧ templFreeB tv.name = true)
    (hTk : E.length + 1 = kL → TemplAny (addDq env' (some ci.toDefEq))) :
    AdmitsKT km ax base (E ++ [⟨.thmDecl tv, []⟩]) (addDq env' (some ci.toDefEq)) rec ∧
      Frame kL (E ++ [⟨.thmDecl tv, []⟩]) (addDq env' (some ci.toDefEq)) := by
  obtain ⟨hQ, hFr⟩ := lit_close_val (recs := []) (dq := some ci.toDefEq) hF hL hadd (hname ▸ hnG) (hname ▸ hv)
    (hlit.imp id (fun ⟨h, h'⟩ => ⟨h, hname ▸ h'⟩)) hTk
  exact ⟨AdmitsKT.thm hA himg hwf hadd hst hL.1 hnG hQ, hFr⟩

theorem opaq_step {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} {envP env env' : VEnv} {rec : List RBlock}
    {ov : OpaqueVal} {ci : VDefVal}
    (hA : AdmitsKT km ax base E envP rec) (hF : Frame kL E envP) (hL : LitPhase E (.opaqueDecl ov) envP env)
    (hu : ov.isUnsafe = false)
    (himg : DefImage km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec ov.name ov.levelParams ov.type ov.value ci)
    (hwf : DefWF env ci ∨ AxWF ax ov env ci) (hadd : env.addConst ci.name ci.toVConstant = some env')
    (hname : ci.name = ov.name)
    (hst : stagesK E (.opaqueDecl ov) = true) (hnG : IsLitNameG ov.name = false) (hv : isLitVB ov.name = false)
    (hlit : E.length < kL ∧ declLits (.opaqueDecl ov) = [] ∨ kL ≤ E.length ∧ templFreeB ov.name = true)
    (hTk : E.length + 1 = kL → TemplAny env') :
    AdmitsKT km ax base (E ++ [⟨.opaqueDecl ov, []⟩]) env' rec ∧ Frame kL (E ++ [⟨.opaqueDecl ov, []⟩]) env' := by
  obtain ⟨hQ, hFr⟩ := lit_close_val (recs := []) (dq := none) hF hL hadd (hname ▸ hnG) (hname ▸ hv)
    (hlit.imp id (fun ⟨h, h'⟩ => ⟨h, hname ▸ h'⟩)) hTk
  exact ⟨AdmitsKT.opaq hA hu himg hwf hadd hst hL.1 hnG hQ, hFr⟩

theorem core_step {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock} {k : KDecl} {n : Nat}
    (hA : AdmitsKT km ax base E env rec) (hF : Frame kL E env)
    (h1 : CoreMatches km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec base k.decl)
    (h2 : coreRecPinB km (trClosed km.prof n E (recViewG km (coreAt base) E rec) env rec) base k.decl k.recs = true)
    (h3 : coreLogK E k = true) (h4 : isNonemptyDecl k.decl = true → Core.NonemptyIn km.prof base ∧ recNamedK rec `Nonempty = false)
    (hl0 : E.length < kL → declLits k.decl = [])
    (hTk : E.length + 1 = kL → TemplAny env) :
    AdmitsKT km ax base (E ++ [k]) env (coreRecK k.decl rec) ∧ Frame kL (E ++ [k]) env := by
  refine ⟨AdmitsKT.core hA h1 h2 h3 h4, hF.lit, fun hk => ?_, fun hk => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hk
    rw [List.map_append, List.flatMap_append, hF.nolit (by omega)]
    simp [hl0 (by omega)]
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hkk : kL ≤ E.length
    · exact hF.templ hkk
    · exact hTk (by omega)


theorem quotU_step {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} {env env' : VEnv} {rec : List RBlock}
    (hA : AdmitsKT km ax base E env rec) (hF : Frame kL E env) (h1 : ∀ c ∈ quotNamesK, base.constants c = none)
    (h2 : base.constants `Eq = none) (h3 : quotInK E = false) (h4 : quotK E = true) (h5 : env.QuotReady)
    (hadd : Spec.addQuotK km.prof env = some env') (hTk : E.length + 1 = kL → TemplAny env') :
    AdmitsKT km ax base (E ++ [⟨.quotDecl, []⟩]) env' rec ∧ Frame kL (E ++ [⟨.quotDecl, []⟩]) env' := by
  refine ⟨AdmitsKT.quotU hA h1 h2 h3 h4 h5 hadd, hF.lit.quot hadd, fun hk => ?_, fun hk => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hk
    rw [List.map_append, List.flatMap_append, hF.nolit (by omega)]
    simp [declLits, declTerms]
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hkk : kL ≤ E.length
    · exact TemplAny.mono (hF.templ hkk) (QuotId.addQuot_le hadd)
    · exact hTk (by omega)

theorem quotAgain_step {ax : List Name} {base : VEnv} {kL : Nat} {E : List KDecl} {env : VEnv} {rec : List RBlock}
    (hA : AdmitsKT km ax base E env rec) (hF : Frame kL E env) (h1 : ∀ c ∈ quotNamesK, base.constants c = none)
    (h2 : quotInK E = true) (hTk : E.length + 1 = kL → TemplAny env) :
    AdmitsKT km ax base (E ++ [⟨.quotDecl, []⟩]) env rec ∧ Frame kL (E ++ [⟨.quotDecl, []⟩]) env := by
  refine ⟨AdmitsKT.quotAgain hA h1 h2, hF.lit, fun hk => ?_, fun hk => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hk
    rw [List.map_append, List.flatMap_append, hF.nolit (by omega)]
    simp [declLits, declTerms]
  · simp only [List.length_append, List.length_singleton] at hk
    by_cases hkk : kL ≤ E.length
    · exact hF.templ hkk
    · exact hTk (by omega)

end Sgcheck.U
