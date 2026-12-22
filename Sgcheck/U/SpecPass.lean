module

public meta import Sgcheck.U.GenAdm
public import Reach.LinkTN
public import Reach.StepInv
public import Sgcheck.U.Src
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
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
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Sgcheck.U.Infer
public import Soulgem.Model.BlockTypes

@[expose] public section

/-! # The Spec-premise checks of `AdmitsKT` that read only the log -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.BlockModel Soulgem.Nested

structure SpS where
  dn : NT Unit
  qin : Bool
  eqd : Option Declaration

def SpS.empty : SpS := ⟨.nil, false, none⟩

def eqDeclP (k : KDecl) : Bool := (declNamesK k).contains `Eq

def SpS.add (s : SpS) (k : KDecl) : SpS :=
  { dn := (declNamesK k).foldl (fun t n => t.insert n ()) s.dn
    qin := s.qin || (k.decl matches .quotDecl)
    eqd := match s.eqd with
      | some d => some d
      | none => if eqDeclP k then some k.decl else none }

structure SpS.Inv (s : SpS) (E : List KDecl) : Prop where
  dn : ∀ c, (s.dn.find? c).isSome = declaredK E c
  qin : s.qin = quotInK E
  eqd : s.eqd = (E.find? eqDeclP).map KDecl.decl

theorem SpS.Inv.empty : SpS.Inv SpS.empty [] :=
  ⟨fun c => by simp [SpS.empty, NT.find?, NT.findK, declaredK], rfl, rfl⟩

theorem SpS.Inv.add {s : SpS} {E : List KDecl} (h : s.Inv E) (k : KDecl) : (s.add k).Inv (E ++ [k]) := by
  refine ⟨fun c => ?_, ?_, ?_⟩
  · show ((((declNamesK k).foldl (fun t n => t.insert n ()) s.dn)).find? c).isSome = _
    rw [foldl_insert_find?, h.dn c]
    simp [declaredK, List.any_append]
  · show (s.qin || (k.decl matches .quotDecl)) = _
    rw [h.qin]
    unfold quotInK
    rw [List.map_append, List.any_append]
    simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rfl
  · show (match s.eqd with | some d => some d | none => if eqDeclP k then some k.decl else none) = _
    rw [h.eqd, List.find?_append]
    cases hf : E.find? eqDeclP with
    | some x => simp
    | none => cases hp : eqDeclP k <;> simp [hp, List.find?]

/-- `declaredK E` as the set's predicate. -/
def SpS.ok (s : SpS) (c : Name) : Bool := (s.dn.find? c).isSome

theorem SpS.Inv.ok {s : SpS} {E : List KDecl} (h : s.Inv E) : s.ok = declaredK E := funext h.dn

def stagesB (s : SpS) (d : Declaration) : Bool := stagesKP s.ok d

theorem stagesB_eq {s : SpS} {E : List KDecl} (h : s.Inv E) (d : Declaration) : stagesB s d = stagesK E d := by
  unfold stagesB stagesK; rw [h.ok]

def freshB (s : SpS) (k : KDecl) : Bool := freshKP s.ok k

theorem freshB_eq {s : SpS} {E : List KDecl} (h : s.Inv E) (k : KDecl) : freshB s k = freshK E k := by
  unfold freshB freshK; rw [h.ok]

def quotB (s : SpS) : Bool := s.qin || (eqShapeOf s.eqd && quotNamesK.all fun c => !s.ok c)

theorem quotB_eq {s : SpS} {E : List KDecl} (h : s.Inv E) : quotB s = quotK E := by
  unfold quotB quotK eqShapeK
  rw [h.qin, h.eqd, h.ok]
  rfl

/-- `coreLogK` with the index's route test `np` (`IxInv.np`). -/
def coreLogB (np : Name → Option Nat) (s : SpS) (k : KDecl) : Bool :=
  match k.decl with
  | .quotDecl => quotB s
  | .inductDecl lps nps tys _ => freshB s k && stagesB s k.decl && notNestedP np nps tys && uniformK lps nps tys
  | .axiomDecl _ => freshB s k && stagesB s k.decl
  | _ => false

theorem coreLogB_eq {s : SpS} {E : List KDecl} {np : Name → Option Nat} (h : s.Inv E)
    (hnp : np = indParamsOf (E.map KDecl.decl)) (k : KDecl) : coreLogB np s k = coreLogK E k := by
  unfold coreLogB coreLogK
  cases hk : k.decl <;> simp only [quotB_eq h, freshB_eq h, stagesB_eq h, notNested, hnp]

/-! ## The plain step's Bool premises over the index -/

/-- The block's constants are not literal names (`AdmitsK.plain`'s `IsLitNameG` premise). -/
def blockNamesPlainB (kp : Soulgem.Spec.KProfile) (b : SBlock) : Bool :=
  ((typeConsts b ++ ctorConsts b ++ recConsts kp b).map (·.1)).all fun x => !IsLitNameG x

theorem blockNamesPlainB_sound {kp : Soulgem.Spec.KProfile} {b : SBlock} (h : blockNamesPlainB kp b = true) :
    ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts kp b).map (·.1), IsLitNameG x = false := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

/-- `plainPin` over the index extended by the block (the view `AdmitsK.plain` reads has the block added). -/
def plainPinT (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (env : VEnv) (rs : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) (b : SBlock) : Bool :=
  let ixR := (ix.addE ⟨.inductDecl lps nps tys false, recs⟩).addR (RBlock.plain b)
  recPinB km (fun Us x => trF km.prof ix.look (ixR.kv km) (typeOfEnvV (ixR.kv km).small env) rs Us n [] x) tys nps b recs

/-- The plain step's Spec premises that are Bool reads of the log, the records and the environment. -/
def plainSpecB (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (sp : SpS) (env : VEnv) (rs : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) (b : SBlock) : Bool :=
  notNestedP ix.np nps tys && plainPinT km n ix env rs lps nps tys recs b && uniformK lps nps tys &&
    stagesB sp (.inductDecl lps nps tys false) && blockNamesPlainB km.prof b

theorem plainPinT_eq {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (hc : coreAt base = fun _ => true)
    (n : Nat) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) (b : SBlock) :
    plainPinT km n ix s.env s.rs lps nps tys recs b = plainPin km (coreAt base) n s.E s.env s.rs lps nps tys recs b := by
  have hI' := (hI.addE ⟨.inductDecl lps nps tys false, recs⟩).addR (RBlock.plain b)
  have hk := hI'.kv (km := km)
  unfold plainPinT plainPin trClosed
  simp only [hI.look, hc, recViewG_open]
  rw [hk]

theorem plainSpecB_sound {base : VEnv} {ix : Ix} {s : LS} {sp : SpS} (hI : IxInv base ix s) (hS : sp.Inv s.E)
    (hc : coreAt base = fun _ => true) {n : Nat} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} {b : SBlock} (h : plainSpecB km n ix sp s.env s.rs lps nps tys recs b = true) :
    notNested s.E nps tys = true ∧ plainPin km (coreAt base) n s.E s.env s.rs lps nps tys recs b = true ∧
    uniformK lps nps tys = true ∧ stagesK s.E (.inductDecl lps nps tys false) = true ∧
    ∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts km.prof b).map (·.1), IsLitNameG x = false := by
  unfold plainSpecB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, ?_, h3, ?_, blockNamesPlainB_sound h5⟩
  · unfold notNested; rw [← hI.np]; exact h1
  · rw [← plainPinT_eq hI hc]; exact h2
  · rw [← stagesB_eq hS]; exact h4


/-! ## The nested step's Bool premises over the index -/

def blockNamesNestedB (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  ((nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts kp tr b nuser).map (·.1)).all fun x => !IsLitNameG x

theorem blockNamesNestedB_sound {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat}
    (h : blockNamesNestedB kp tr b nuser = true) :
    ∀ x ∈ (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts kp tr b nuser).map (·.1),
      IsLitNameG x = false := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simpa using this

def nestedPinT (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (env : VEnv) (rs : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  let ixR := (ix.addE ⟨.inductDecl lps nps tys false, recs⟩).addR { b, nuser, tr }
  nestedPinB km (fun Us x => trF km.prof ix.look (ixR.kv km) (typeOfEnvV (ixR.kv km).small env) rs Us n [] x) recs tr b nuser
    ((tys.head?.map (·.name)).getD .anonymous)

theorem nestedPinT_eq {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (hc : coreAt base = fun _ => true)
    (n : Nat) (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) (tr : Translated)
    (b : SBlock) (nuser : Nat) :
    nestedPinT km n ix s.env s.rs lps nps tys recs tr b nuser =
      nestedPin km (coreAt base) n s.E s.env s.rs lps nps tys recs tr b nuser := by
  have hI' := (hI.addE ⟨.inductDecl lps nps tys false, recs⟩).addR ({ b, nuser, tr } : RBlock)
  have hk := hI'.kv (km := km)
  unfold nestedPinT nestedPin trClosed
  simp only [hI.look, hc, recViewG_open]
  rw [hk]

def stagesNestedB (sp : SpS) (ix : Ix) (env : VEnv) (lps : List Name) (nps : Nat) (tys : List InductiveType)
    (recs : List KRec) : Bool :=
  match (elimK ix.ik.find? (fun c => (env.constants c).isSome) lps nps tys (recOvK recs tys nps)).toOption with
  | some et => stagesNestedKP sp.ok et
  | none => false

theorem stagesNestedB_eq {base : VEnv} {ix : Ix} {s : LS} {sp : SpS} (hI : IxInv base ix s) (hS : sp.Inv s.E)
    (lps : List Name) (nps : Nat) (tys : List InductiveType) (recs : List KRec) :
    stagesNestedB sp ix s.env lps nps tys recs = stagesNestedK s.E s.env lps nps tys recs := by
  unfold stagesNestedK elimE
  unfold stagesNestedB
  rw [hI.indK, hS.ok]
  rfl

/-- `LevelPin` decided: the head type's telescope ends in a sort whose level image is `level`. -/
def levelPinT (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (env : VEnv) (rs : List RBlock) (lps : List Name) (tys : List InductiveType)
    (level : VLevel) : Bool :=
  match tys.head? with
  | some t =>
    match teleK (whnfK ix.look (ix.kv km) (typeOfEnvV (ix.kv km).small env) (siteInfo km.prof (fun _ => true) rs) n) n [] t.type with
    | some (_, l) => decide (VLevel.ofLevel lps l = some level)
    | none => false
  | none => false

theorem levelPinT_sound {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (hc : coreAt base = fun _ => true)
    {n : Nat} {lps : List Name} {tys : List InductiveType} {level : VLevel}
    (h : levelPinT km n ix s.env s.rs lps tys level = true) : LevelPin km (coreAt base) n s.E s.env s.rs lps tys level := by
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

def nestedSpecB (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (sp : SpS) (env : VEnv) (rs : List RBlock) (lps : List Name) (nps : Nat)
    (tys : List InductiveType) (recs : List KRec) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  levelPinT km n ix env rs lps tys b.level && nestedPinT km n ix env rs lps nps tys recs tr b nuser &&
    uniformK lps nps tys && stagesNestedB sp ix env lps nps tys recs && blockNamesNestedB km.prof tr b nuser

theorem nestedSpecB_sound {base : VEnv} {ix : Ix} {s : LS} {sp : SpS} (hI : IxInv base ix s) (hS : sp.Inv s.E)
    (hc : coreAt base = fun _ => true) {n : Nat} {lps : List Name} {nps : Nat} {tys : List InductiveType}
    {recs : List KRec} {tr : Translated} {b : SBlock} {nuser : Nat}
    (h : nestedSpecB km n ix sp s.env s.rs lps nps tys recs tr b nuser = true) :
    LevelPin km (coreAt base) n s.E s.env s.rs lps tys b.level ∧
    nestedPin km (coreAt base) n s.E s.env s.rs lps nps tys recs tr b nuser = true ∧
    uniformK lps nps tys = true ∧ stagesNestedK s.E s.env lps nps tys recs = true ∧
    ∀ x ∈ (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts km.prof tr b nuser).map (·.1),
      IsLitNameG x = false := by
  unfold nestedSpecB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨levelPinT_sound hI hc h1, by rw [← nestedPinT_eq hI hc]; exact h2, h3,
    by rw [← stagesNestedB_eq hI hS]; exact h4, blockNamesNestedB_sound h5⟩


/-! ## The core step's Bool premises over the index -/

def coreImgB (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (env : VEnv) (rs : List RBlock) (base : VEnv) (c : Name × List Name × Expr) : Bool :=
  match base.constants c.1 with
  | some ci => ci.uvars == c.2.1.length &&
      (trF km.prof ix.look (ix.kv km) (typeOfEnvV (ix.kv km).small env) rs c.2.1 n [] c.2.2 == some ci.type)
  | none => false

def coreShapeB : Declaration → Bool
  | .axiomDecl v => !v.isUnsafe
  | .inductDecl _ nps [t] false => decide ((t.name, nps, t.ctors.map (·.name)) ∈ coreShape)
  | _ => false

def coreMatchB (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (env : VEnv) (rs : List RBlock) (base : VEnv) (d : Declaration) : Bool :=
  match d with
  | .quotDecl => quotNamesK.all fun c => (base.constants c).isSome
  | _ => !(declConsts d).isEmpty && (declConsts d).all (coreImgB km n ix env rs base) && coreShapeB d

theorem coreMatches_of_check {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s)
    (hc : coreAt base = fun _ => true) {n : Nat} {d : Declaration}
    (hT : ∀ c ∈ declConsts d, ∃ img, TrK km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) s.env s.rs c.2.1
      c.2.1.length [] [] c.2.2 img)
    (h : coreMatchB km n ix s.env s.rs base d = true) :
    CoreMatches km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) s.env s.rs base d := by
  have himg : ∀ c ∈ declConsts d, coreImgB km n ix s.env s.rs base c = true →
      ∃ ci, base.constants c.1 = some ci ∧ ci.uvars = c.2.1.length ∧
        TrK km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) s.env s.rs c.2.1 c.2.1.length [] [] c.2.2 ci.type := by
    intro c hcm hb
    unfold coreImgB at hb
    cases hbase : base.constants c.1 with
    | none => simp [hbase] at hb
    | some ci =>
      simp only [hbase, Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨hu, hf⟩ := hb
      obtain ⟨img, hk⟩ := hT c hcm
      have hf' : trF km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs)
          (typeOfEnvV (recViewG km (coreAt base) s.E s.rs).small s.env) s.rs c.2.1 n [] c.2.2 = some ci.type := by
        have := hI.kv (km := km); have := hI.look
        simp only [hc, recViewG_open, ← hI.kv, ← hI.look]
        simpa using hf
      have := trF_trK_eq hk hf'
      subst this
      exact ⟨ci, rfl, hu, hk⟩
  unfold coreMatchB at h
  cases d with
  | quotDecl =>
    left
    refine ⟨rfl, fun c hc' hn => ?_⟩
    have := List.all_eq_true.mp h c hc'
    simp [hn] at this
  | axiomDecl v =>
    right
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hne, hall⟩, hs⟩ := h
    refine ⟨by simpa using hne, fun c hcm => himg c hcm (List.all_eq_true.mp hall c hcm), ?_⟩
    simpa [coreShapeB] using hs
  | inductDecl lps nps tys u =>
    right
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hne, hall⟩, hs⟩ := h
    refine ⟨by simpa using hne, fun c hcm => himg c hcm (List.all_eq_true.mp hall c hcm), ?_⟩
    unfold coreShapeB at hs
    match tys, u, hs with
    | [t], false, hs => exact ⟨rfl, t, rfl, by simpa using hs⟩
  | defnDecl _ => simp [coreShapeB] at h
  | thmDecl _ => simp [coreShapeB] at h
  | opaqueDecl _ => simp [coreShapeB] at h
  | mutualDefnDecl _ => simp [coreShapeB] at h

/-- `coreRecPinB` over the index. -/
def coreRecPinT (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (env : VEnv) (rs : List RBlock) (base : VEnv) (d : Declaration)
    (recs : List KRec) : Bool :=
  coreRecPinB km (fun Us x => trF km.prof ix.look (ix.kv km) (typeOfEnvV (ix.kv km).small env) rs Us n [] x) base d recs

theorem coreRecPinT_eq {base : VEnv} {ix : Ix} {s : LS} (hI : IxInv base ix s) (hc : coreAt base = fun _ => true)
    (n : Nat) (d : Declaration) (recs : List KRec) :
    coreRecPinT km n ix s.env s.rs base d recs = coreRecPinB km (trClosed km.prof n s.E (recViewG km (coreAt base) s.E s.rs) s.env s.rs)
      base d recs := by
  unfold coreRecPinT trClosed
  simp only [hI.look, hc, recViewG_open, hI.kv]

/-- The core step's Spec premises that are Bool reads. `nonempty` is the record condition of `Nonempty`'s entry. -/
def coreSpecB (km : Soulgem.SpecK.KMode) (n : Nat) (ix : Ix) (sp : SpS) (env : VEnv) (rs : List RBlock) (base : VEnv) (k : KDecl) : Bool :=
  coreMatchB km n ix env rs base k.decl && coreRecPinT km n ix env rs base k.decl k.recs && coreLogB ix.np sp k &&
    (!isNonemptyDecl k.decl || !recNamedK rs `Nonempty)

theorem coreSpecB_sound {base : VEnv} {ix : Ix} {s : LS} {sp : SpS} (hI : IxInv base ix s) (hS : sp.Inv s.E)
    (hc : coreAt base = fun _ => true) (hN : Core.NonemptyIn km.prof base) {n : Nat} {k : KDecl}
    (hT : ∀ c ∈ declConsts k.decl, ∃ img, TrK km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) s.env s.rs c.2.1
      c.2.1.length [] [] c.2.2 img)
    (h : coreSpecB km n ix sp s.env s.rs base k = true) :
    CoreMatches km.prof (defValOf s.E) (recViewG km (coreAt base) s.E s.rs) s.env s.rs base k.decl ∧
    coreRecPinB km (trClosed km.prof n s.E (recViewG km (coreAt base) s.E s.rs) s.env s.rs) base k.decl k.recs = true ∧
    coreLogK s.E k = true ∧
    (isNonemptyDecl k.decl = true → Core.NonemptyIn km.prof base ∧ recNamedK s.rs `Nonempty = false) := by
  unfold coreSpecB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨coreMatches_of_check hI hc hT h1, by rw [← coreRecPinT_eq hI hc]; exact h2,
    by rw [← coreLogB_eq hS (hI.np) k]; exact h3, fun hn => ⟨hN, ?_⟩⟩
  simpa [hn] using h4


/-! ## Definitions, theorems and opaques -/

def valSpecB (sp : SpS) (d : Declaration) (n : Name) : Bool :=
  stagesB sp d && !IsLitNameG n && !isLitVB n &&
    match d with
    | .defnDecl v => v.safety == .safe
    | .opaqueDecl v => !v.isUnsafe
    | .thmDecl _ => true
    | _ => false

theorem valSpecB_stages {sp : SpS} {E : List KDecl} (h : sp.Inv E) {d : Declaration} {n : Name}
    (hb : valSpecB sp d n = true) : stagesK E d = true ∧ IsLitNameG n = false ∧ isLitVB n = false := by
  unfold valSpecB at hb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hb
  exact ⟨by rw [← stagesB_eq h]; exact h1, h2, h3⟩


/-! ## The stage check over the source store -/

/-- `r`, then `k` on its set. -/
def thenS (r : Option (Std.HashSet Nat)) (k : Std.HashSet Nat → Option (Std.HashSet Nat)) :
    Option (Std.HashSet Nat) :=
  match r with
  | none => none
  | some S => k S

def scopeS (s : SStore) (ok : Name → Bool) : Nat → Nat → Std.HashSet Nat → Option (Std.HashSet Nat)
  | 0, _, _ => none
  | fuel + 1, i, S =>
    if S.contains i then some S else
      match s.nodes[i]? with
      | none => none
      | some (.const c _) => if ok c then some (S.insert i) else none
      | some (.app f a) =>
        thenS (scopeS s ok fuel f S) fun S => thenS (scopeS s ok fuel a S) fun S => some (S.insert i)
      | some (.lam _ t b _) =>
        thenS (scopeS s ok fuel t S) fun S => thenS (scopeS s ok fuel b S) fun S => some (S.insert i)
      | some (.pi _ t b _) =>
        thenS (scopeS s ok fuel t S) fun S => thenS (scopeS s ok fuel b S) fun S => some (S.insert i)
      | some (.letE _ t v b _) =>
        thenS (scopeS s ok fuel t S) fun S => thenS (scopeS s ok fuel v S) fun S =>
          thenS (scopeS s ok fuel b S) fun S => some (S.insert i)
      | some (.proj st _ e) =>
        if ok st then thenS (scopeS s ok fuel e S) fun S => some (S.insert i) else none
      | some _ => some (S.insert i)

/-- A visited set holds ids whose denoted term passes the stage check. -/
def ScopeClosed (s : SStore) (ok : Name → Bool) (S : Std.HashSet Nat) : Prop :=
  ∀ x, S.contains x = true → scopeKP ok [] (s.tm x) = true

theorem ScopeClosed.insert {s : SStore} {ok : Name → Bool} {S : Std.HashSet Nat} (h : ScopeClosed s ok S) {i : Nat}
    (hi : scopeKP ok [] (s.tm i) = true) : ScopeClosed s ok (S.insert i) := by
  intro x hx
  rw [Std.HashSet.contains_insert] at hx
  simp only [Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with rfl | hx
  · exact hi
  · exact h x hx

theorem thenS_some {r : Option (Std.HashSet Nat)} {k : Std.HashSet Nat → Option (Std.HashSet Nat)}
    {S' : Std.HashSet Nat} (h : thenS r k = some S') : ∃ S, r = some S ∧ k S = some S' := by
  cases r with
  | none => cases h
  | some S => exact ⟨S, rfl, h⟩

theorem scopeS_sound {s : SStore} (hs : SStore.Inv s) {ok : Name → Bool} :
    ∀ (fuel i : Nat) {S S' : Std.HashSet Nat}, ScopeClosed s ok S → scopeS s ok fuel i S = some S' →
      scopeKP ok [] (s.tm i) = true ∧ ScopeClosed s ok S' := by
  intro fuel
  induction fuel with
  | zero => intro i S S' _ h; simp [scopeS] at h
  | succ fuel ih =>
    intro i S S' hS h
    unfold scopeS at h
    by_cases hc : S.contains i = true
    · rw [ite_eq_left hc] at h; cases h; exact ⟨hS i hc, hS⟩
    · rw [ite_eq_right hc] at h
      cases hn : s.nodes[i]? with
      | none => simp [hn] at h
      | some x =>
        simp only [hn] at h
        have htm := hs.tm_node hn
        have fin : ∀ {S'' : Std.HashSet Nat}, ScopeClosed s ok S'' → scopeKP ok [] (s.tm i) = true →
            ScopeClosed s ok (S''.insert i) := fun c t => c.insert t
        cases x with
        | const c us =>
          dsimp only at h
          by_cases hok : ok c = true
          · rw [ite_eq_left hok] at h
            cases h
            have : scopeKP ok [] (s.tm i) = true := by rw [htm]; simp [SNode.denote, scopeKP, hok]
            exact ⟨this, hS.insert this⟩
          · rw [ite_eq_right hok] at h; cases h
        | app f a =>
          dsimp only at h
          obtain ⟨S1, h1, h2⟩ := thenS_some h
          obtain ⟨S2, h3, h4⟩ := thenS_some h2
          obtain ⟨p1, c1⟩ := ih f hS h1
          obtain ⟨p2, c2⟩ := ih a c1 h3
          cases h4
          have : scopeKP ok [] (s.tm i) = true := by
            rw [htm]; simp only [SNode.denote, scopeKP, Bool.and_eq_true]; exact ⟨p1, p2⟩
          exact ⟨this, c2.insert this⟩
        | lam x t b bi =>
          dsimp only at h
          obtain ⟨S1, h1, h2⟩ := thenS_some h
          obtain ⟨S2, h3, h4⟩ := thenS_some h2
          obtain ⟨p1, c1⟩ := ih t hS h1
          obtain ⟨p2, c2⟩ := ih b c1 h3
          cases h4
          have : scopeKP ok [] (s.tm i) = true := by
            rw [htm]; simp only [SNode.denote, scopeKP, Bool.and_eq_true]; exact ⟨p1, p2⟩
          exact ⟨this, c2.insert this⟩
        | pi x t b bi =>
          dsimp only at h
          obtain ⟨S1, h1, h2⟩ := thenS_some h
          obtain ⟨S2, h3, h4⟩ := thenS_some h2
          obtain ⟨p1, c1⟩ := ih t hS h1
          obtain ⟨p2, c2⟩ := ih b c1 h3
          cases h4
          have : scopeKP ok [] (s.tm i) = true := by
            rw [htm]; simp only [SNode.denote, scopeKP, Bool.and_eq_true]; exact ⟨p1, p2⟩
          exact ⟨this, c2.insert this⟩
        | letE x t v b nd =>
          dsimp only at h
          obtain ⟨S1, h1, h2⟩ := thenS_some h
          obtain ⟨S2, h3, h4⟩ := thenS_some h2
          obtain ⟨S3, h5, h6⟩ := thenS_some h4
          obtain ⟨p1, c1⟩ := ih t hS h1
          obtain ⟨p2, c2⟩ := ih v c1 h3
          obtain ⟨p3, c3⟩ := ih b c2 h5
          cases h6
          have : scopeKP ok [] (s.tm i) = true := by
            rw [htm]; simp only [SNode.denote, scopeKP, Bool.and_eq_true]; exact ⟨⟨p1, p2⟩, p3⟩
          exact ⟨this, c3.insert this⟩
        | proj st idx e =>
          dsimp only at h
          by_cases hok : ok st = true
          · rw [ite_eq_left hok] at h
            obtain ⟨S1, h1, h2⟩ := thenS_some h
            obtain ⟨p1, c1⟩ := ih e hS h1
            cases h2
            have : scopeKP ok [] (s.tm i) = true := by
              rw [htm]; simp only [SNode.denote, scopeKP, Bool.and_eq_true]; exact ⟨hok, p1⟩
            exact ⟨this, c1.insert this⟩
          · rw [ite_eq_right hok] at h; cases h
        | bvar j =>
          dsimp only at h
          cases h
          have : scopeKP ok [] (s.tm i) = true := by rw [htm]; simp [SNode.denote, scopeKP]
          exact ⟨this, hS.insert this⟩
        | sort u =>
          dsimp only at h
          cases h
          have : scopeKP ok [] (s.tm i) = true := by rw [htm]; simp [SNode.denote, scopeKP]
          exact ⟨this, hS.insert this⟩
        | lit l =>
          dsimp only at h
          cases h
          have : scopeKP ok [] (s.tm i) = true := by rw [htm]; simp [SNode.denote, scopeKP]
          exact ⟨this, hS.insert this⟩


def valTV : Declaration → Option (Expr × Expr)
  | .defnDecl v => some (v.type, v.value)
  | .thmDecl v => some (v.type, v.value)
  | .opaqueDecl v => some (v.type, v.value)
  | _ => none

def valSpecS (s : SStore) (sp : SpS) (d : Declaration) (n : Name) (tyId valId : Nat) : Bool :=
  (match valTV d with
    | some _ => (thenS (scopeS s sp.ok s.size tyId {}) fun S => scopeS s sp.ok s.size valId S).isSome
    | none => false) &&
  !IsLitNameG n && !isLitVB n &&
    match d with
    | .defnDecl v => v.safety == .safe
    | .opaqueDecl v => !v.isUnsafe
    | .thmDecl _ => true
    | _ => false

theorem valSpecS_sound {s : SStore} (hs : SStore.Inv s) {sp : SpS} {E : List KDecl} (h : sp.Inv E)
    {d : Declaration} {n : Name} {tyId valId : Nat}
    (hty : ∀ tv, valTV d = some tv → s.tm tyId = tv.1 ∧ s.tm valId = tv.2)
    (hb : valSpecS s sp d n tyId valId = true) :
    stagesK E d = true ∧ IsLitNameG n = false ∧ isLitVB n = false := by
  unfold valSpecS at hb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hb
  refine ⟨?_, h2, h3⟩
  rw [← stagesB_eq h]
  unfold stagesB
  cases hv : valTV d with
  | none => simp [hv] at h1
  | some tv =>
    simp only [hv] at h1
    obtain ⟨S2, hS2⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨S1, hr, hk⟩ := thenS_some hS2
    obtain ⟨p1, c1⟩ := scopeS_sound hs s.size tyId (S := {}) (S' := S1) (fun x hx => by simp at hx) hr
    obtain ⟨p2, -⟩ := scopeS_sound hs s.size valId c1 hk
    obtain ⟨e1, e2⟩ := hty tv hv
    rw [e1] at p1; rw [e2] at p2
    cases d <;> simp only [valTV, Option.some.injEq] at hv <;> (try (subst hv; simp [stagesKP, p1, p2])) <;>
      (try cases hv)


/-! ## Freshness of the names a step adds -/

def namesAbsentB (ix : Ix) (base : VEnv) (ns : List Name) : Bool :=
  ns.all fun c => (ix.con.find? c).isNone && (base.constants c).isNone

def IxDom (base : VEnv) (ix : Ix) (env : VEnv) : Prop :=
  ∀ c, (env.constants c).isSome ↔ ((base.constants c).isSome ∨ (ix.con.find? c).isSome)

theorem absent_of_check {base : VEnv} {ix : Ix} {env : VEnv} (hd : IxDom base ix env) {ns : List Name}
    (h : namesAbsentB ix base ns = true) : ∀ c ∈ ns, env.constants c = none := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  refine Classical.byContradiction fun hne => ?_
  have hs : (env.constants c).isSome = true := by
    cases hx : env.constants c with
    | none => exact absurd hx hne
    | some _ => rfl
  rcases (hd c).mp hs with h1 | h1
  · rw [this.2] at h1; simp at h1
  · rw [this.1] at h1; simp at h1

end Sgcheck.U
