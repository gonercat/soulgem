module

public import Reach.Chain
public import Soulgem.Model.CoreBase438
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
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
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level
public import Soulgem.CoreModel

@[expose] public section

/-! # `AdmitsKT`: Spec_K's walk with the typing facts of every generated declaration -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.BlockModel Soulgem.Nested

/-- The base environment: the whole core. -/
abbrev baseU (p : Soulgem.Spec.KProfile) : VEnv := Core.coreEnvOfK p Core.CoreGroup.all

/-- A generated declaration: a constant or a rule. -/
inductive Gen where
  | const (n : Name) (ci : VConstant)
  | rule (df : VDefEq)

/-- Every item of the list is well formed at its stage, and the list takes `env` to `env'`. -/
inductive Typed : VEnv → List Gen → VEnv → Prop where
  | nil {e : VEnv} : Typed e [] e
  | const {e e' e'' : VEnv} {n : Name} {ci : VConstant} {gs : List Gen} :
      ci.WF e → e.addConst n ci = some e' → Typed e' gs e'' → Typed e (.const n ci :: gs) e''
  | rule {e e'' : VEnv} {df : VDefEq} {gs : List Gen} :
      df.WF e → Typed (e.addDefEq df) gs e'' → Typed e (.rule df :: gs) e''

def constGens (cs : List (Name × VConstant)) : List Gen := cs.map fun p => .const p.1 p.2
def ruleGens (ds : List VDefEq) : List Gen := ds.map .rule

def piGen (kp : Soulgem.Spec.KProfile) (tys : List InductiveType) (r : RBlock) : List Gen :=
  (List.range r.nuser).flatMap fun j => match r.b.piCtor? kp j with
    | none => []
    | some c =>
      constGens (r.piConsts (piNames r j) j c) ++
      ruleGens ((List.range c.fields.length).map (r.piIota (piNames r j) c)) ++
      (if !isRecTys tys && r.b.nonRec && (r.b.types[j]!).indices.isEmpty
        then [.rule (r.b.etaRulePM (piNames r j) j c)] else [])

def plainGen (kp : Soulgem.Spec.KProfile) (tys : List InductiveType) (b : SBlock) : List Gen :=
  constGens (recConsts kp b) ++ ruleGens (iotaList kp b) ++ ruleGens (plainEtas kp tys b) ++ piGen kp tys (RBlock.plain b)

def plainRefusedB (kp : Soulgem.Spec.KProfile) (tys : List InductiveType) (b : SBlock) : Bool :=
  if kp.statedFlags then
    (((List.range b.ntypes).filterMap (b.etaRuleM kp)).isEmpty || b.level.isAlwaysZero) &&
      (piGen kp tys (RBlock.plain b)).isEmpty
  else ((List.range b.ntypes).filterMap (b.etaRuleM kp)).isEmpty && (piGen kp tys (RBlock.plain b)).isEmpty

theorem plainRefusedB_k436 (tys : List InductiveType) (b : SBlock) : plainRefusedB .k436 tys b =
    (((List.range b.ntypes).filterMap (b.etaRuleM .k436)).isEmpty && (piGen .k436 tys (RBlock.plain b)).isEmpty) :=
  rfl

theorem plainRefusedB_sound {kp : Soulgem.Spec.KProfile} {tys : List InductiveType} {b : SBlock} (h : plainRefusedB kp tys b = true) :
    ((List.range b.ntypes).filterMap (b.etaRuleM kp) = [] ∨ (kp.statedFlags = true ∧ b.level.isAlwaysZero = true)) ∧
      piGen kp tys (RBlock.plain b) = [] := by
  unfold plainRefusedB at h
  by_cases hk : kp.statedFlags = true
  · rw [if_pos hk] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
    exact ⟨h.1.imp id fun hz => ⟨hk, hz⟩, h.2⟩
  · rw [if_neg hk] at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨.inl h.1, h.2⟩

def nestedGen (kp : Soulgem.Spec.KProfile) (tys : List InductiveType) (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock)
    (fams : List Fam) : List Gen :=
  constGens (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts kp tr b nuser) ++
  ruleGens (nestedIotas kp tr b nuser) ++ ruleGens (certTypings kp tr b nuser rec fams) ++
  piGen kp tys { b, nuser, tr }


def PlainPrem (km : Soulgem.SpecK.KMode) (base : VEnv) (E : List KDecl) (envP env env' envπ : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (n : Nat) (b : SBlock) : Prop :=
      buildE km (coreAt base) n E env rec lps nps tys = some b ∧ notNested E nps tys = true ∧ b.WF env ∧
      b.add km.prof env = some env' ∧
      plainPin km (coreAt base) n E env rec lps nps tys recs b = true ∧
      LetTyped km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec lps b tys ∧
      uniformK lps nps tys = true ∧ stagesK E (.inductDecl lps nps tys false) = true ∧
      LitsPre E (.inductDecl lps nps tys false) envP env ∧
      (∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts km.prof b).map (·.1), IsLitNameG x = false) ∧
      piEnvK km.prof tys (RBlock.plain b) (plainEnvK km.prof tys b env') = some envπ

def NestedPrem (km : Soulgem.SpecK.KMode) (base : VEnv) (E : List KDecl) (envP env env' envπ : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (n : Nat) (ud : UDecl) (b : SBlock) (tr : Translated)
    (fams : List Fam) : Prop :=
      nestedE km (coreAt base) n E env rec lps nps tys recs = some (ud, tr, b, fams) ∧ tr.aux ≠ [] ∧
      notNested E nps tys = false ∧
      NestedWF km.prof tr b ud.types.length rec env ud fams ∧ addNested km.prof tr b ud.types.length env = some env' ∧
      UDeclImage km.prof (defValOf E) (recViewG km (coreAt base) E rec) (addCertified km.prof tr b ud.types.length rec fams env') rec lps
        nps tys ud ∧
      LevelPin km (coreAt base) n E env rec lps tys b.level ∧
      (∀ et ∈ elimE E env lps nps tys recs, LetTyped km.prof (defValOf E) (recViewG km (coreAt base) E rec) env rec lps b et.types) ∧
      nestedPin km (coreAt base) n E env rec lps nps tys recs tr b ud.types.length = true ∧
      uniformK lps nps tys = true ∧ stagesNestedK E env lps nps tys recs = true ∧
      LitsPre E (.inductDecl lps nps tys false) envP env ∧
      (∀ x ∈ (nTypeConsts b ud.types.length ++ nCtorConsts tr b ud.types.length ++
        nRecConsts km.prof tr b ud.types.length).map (·.1), IsLitNameG x = false) ∧
      piEnvK km.prof tys { b, nuser := ud.types.length, tr } (addCertified km.prof tr b ud.types.length rec fams env') = some envπ

/-! ## `NestedData`: syntactic facts about a nested step's output -/

def closedNB : VExpr → Nat → Bool
  | .bvar i, k => decide (i < k)
  | .sort .., _ | .const .., _ => true
  | .app f a, k => closedNB f k && closedNB a k
  | .lam t b, k | .forallE t b, k => closedNB t k && closedNB b (k + 1)

theorem closedNB_sound : ∀ {e : VExpr} {k : Nat}, closedNB e k = true → e.ClosedN k
  | .bvar i, k, h => by simpa [closedNB, VExpr.ClosedN] using h
  | .sort .., _, _ | .const .., _, _ => trivial
  | .app f a, k, h => by
    simp only [closedNB, Bool.and_eq_true] at h; exact ⟨closedNB_sound h.1, closedNB_sound h.2⟩
  | .lam t b, k, h => by
    simp only [closedNB, Bool.and_eq_true] at h; exact ⟨closedNB_sound h.1, closedNB_sound h.2⟩
  | .forallE t b, k, h => by
    simp only [closedNB, Bool.and_eq_true] at h; exact ⟨closedNB_sound h.1, closedNB_sound h.2⟩

def cleanB (T : Translated) (ar : List (Name × Name)) (c : Name) : Bool :=
  (ar.find? (·.1 == c)).isNone && (T.aux.find? (·.name == c)).isNone && (T.auxOfCtor? c).isNone

def shTr (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) : Translated :=
  { tr with aux := tr.aux.map fun (a : Aux) => { a with key := b.sh kp a.key } }

def nestedDataB (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  let ar := auxRecTable b nuser
  decide (1 ≤ nuser ∧ nuser < b.ntypes) &&
  decide ((nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts kp tr b nuser).map (·.1)).Nodup &&
  tr.aux.all (fun a => closedNB a.key b.nparams) &&
  (List.range nuser).all fun d =>
    cleanB (shTr kp tr b) ar (b.recName d) &&
    (List.range (b.types[d]!).ctors.length).all fun q =>
      let c := (b.types[d]!).ctors[q]!
      cleanB (shTr kp tr b) ar c.name &&
      (List.range c.fields.length).all fun a =>
        let ty := (c.fields[a]!).ty
        decide ((shTr kp tr b).restoreBody ar b.nparams ty (b.nparams + a) =
          (shTr kp tr b).restoreBody [] b.nparams ty (b.nparams + a)) &&
        decide (tr.restoreBody ar b.nparams ty (b.nparams + a) = tr.restoreBody [] b.nparams ty (b.nparams + a))

def NestedData (kp : Soulgem.Spec.KProfile) (tr : Translated) (b : SBlock) (nuser : Nat) : Prop :=
  (1 ≤ nuser ∧ nuser < b.ntypes) ∧
  ((nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts kp tr b nuser).map (·.1)).Nodup ∧
  (∀ a ∈ tr.aux, a.key.ClosedN b.nparams) ∧
  ∀ d < nuser, ∀ q < (b.types[d]!).ctors.length,
    (let ar := auxRecTable b nuser; let nT := shTr kp tr b
      (ar.find? (·.1 == b.recName d) = none ∧ nT.aux.find? (·.name == b.recName d) = none ∧
        nT.auxOfCtor? (b.recName d) = none) ∧
      (ar.find? (·.1 == ((b.types[d]!).ctors[q]!).name) = none ∧
        nT.aux.find? (·.name == ((b.types[d]!).ctors[q]!).name) = none ∧
        nT.auxOfCtor? ((b.types[d]!).ctors[q]!).name = none) ∧
      ∀ a < ((b.types[d]!).ctors[q]!).fields.length,
        nT.restoreBody ar b.nparams ((((b.types[d]!).ctors[q]!).fields[a]!).ty) (b.nparams + a) =
          nT.restoreBody [] b.nparams ((((b.types[d]!).ctors[q]!).fields[a]!).ty) (b.nparams + a) ∧
        tr.restoreBody ar b.nparams ((((b.types[d]!).ctors[q]!).fields[a]!).ty) (b.nparams + a) =
          tr.restoreBody [] b.nparams ((((b.types[d]!).ctors[q]!).fields[a]!).ty) (b.nparams + a))

theorem nestedData_of_B {kp : Soulgem.Spec.KProfile} {tr : Translated} {b : SBlock} {nuser : Nat} (h : nestedDataB kp tr b nuser = true) :
    NestedData kp tr b nuser := by
  simp only [nestedDataB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm, hnd⟩, hk⟩, hd0⟩ := h
  refine ⟨hm, hnd, fun a ha => closedNB_sound (hk a ha), fun d hd q hq => ?_⟩
  have h2 := (hd0 d hd)
  try simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h2
  have h3 := h2.2 q hq
  try simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h3
  have c1 := h2.1
  have c3 := h3.1
  simp only [cleanB, Bool.and_eq_true, Option.isNone_iff_eq_none] at c1 c3
  refine ⟨⟨c1.1.1, c1.1.2, c1.2⟩, ⟨c3.1.1, c3.1.2, c3.2⟩, fun a ha => ?_⟩
  have h4 := h3.2 a ha
  try simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  exact ⟨h4.1, h4.2⟩

end Sgcheck.U
