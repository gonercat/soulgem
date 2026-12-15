import Reach.Chain

/-! # `AdmitsKT`: Spec_K's walk with the typing facts of every generated declaration

`AdmitsK` states what a block step adds; it does not say that the recursors, ι, η and π rules and, for a nested step,
the restored declarations are well typed at their stage (`Typed`). The sweep asks each of them before it takes the step,
so a log it accepts has an `AdmitsKT` derivation. `AdmitsKT` is `AdmitsK`'s constructors (copied) with one extra premise
on the plain and the nested step. `toAdmitsK` forgets it. -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.BlockModel Soulgem.Nested

/-- The base environment: the whole core (`Sgcheck.Sound.baseK`). -/
abbrev baseU : VEnv := Core.coreEnvOf Core.CoreGroup.all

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

/-- What `piEnvK` adds, in its order: per member with hidden projections, the constants, their ι rules, and the
structure-η rule when `piEnvK` adds it. -/
def piGen (tys : List InductiveType) (r : RBlock) : List Gen :=
  (List.range r.nuser).flatMap fun j => match r.b.piCtor? j with
    | none => []
    | some c =>
      constGens (r.piConsts (piNames r j) j c) ++
      ruleGens ((List.range c.fields.length).map (r.piIota (piNames r j) c)) ++
      (if !isRecTys tys && r.b.nonRec && (r.b.types[j]!).indices.isEmpty
        then [.rule (r.b.etaRulePM (piNames r j) j c)] else [])

/-- What a plain step adds after the block's types and constructors (`b.WF` types those): the recursors, the ι rules
(`SBlock.add`), the η rules in `addEta`'s order, the hidden projections. -/
def plainGen (tys : List InductiveType) (b : SBlock) : List Gen :=
  constGens (recConsts b) ++ ruleGens (iotaList b) ++ ruleGens (plainEtas tys b) ++ piGen tys (RBlock.plain b)

/-- A plain block the sweep admits: no member has an `etaRuleM` rule (`Kind.block` has no
disjunct for it) and no member has a hidden-projection (π) site. -/
def plainRefusedB (tys : List InductiveType) (b : SBlock) : Bool :=
  ((List.range b.ntypes).filterMap b.etaRuleM).isEmpty && (piGen tys (RBlock.plain b)).isEmpty

theorem plainRefusedB_sound {tys : List InductiveType} {b : SBlock} (h : plainRefusedB tys b = true) :
    (List.range b.ntypes).filterMap b.etaRuleM = [] ∧ piGen tys (RBlock.plain b) = [] := by
  simp only [plainRefusedB, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h

/-- What a nested step adds, in `addNested`, `addCertified`, `piEnvK` order. -/
def nestedGen (tys : List InductiveType) (tr : Translated) (b : SBlock) (nuser : Nat) (rec : List RBlock)
    (fams : List Fam) : List Gen :=
  constGens (nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser) ++
  ruleGens (nestedIotas tr b nuser) ++ ruleGens (certTypings tr b nuser rec fams) ++
  piGen tys { b, nuser, tr }


/-- `AdmitsK.plain`'s premises that read the block (the sweep's decisions before its typing questions). -/
def PlainPrem (base : VEnv) (E : List KDecl) (envP env env' envπ : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (n : Nat) (b : SBlock) : Prop :=
      buildE (coreAt base) n E env rec lps nps tys = some b ∧ notNested E nps tys = true ∧ b.WF env ∧
      b.add env = some env' ∧
      plainPin (coreAt base) n E env rec lps nps tys recs b = true ∧
      LetTyped (defValOf E) (recViewG (coreAt base) E rec) env rec lps b tys ∧
      uniformK lps nps tys = true ∧ stagesK E (.inductDecl lps nps tys false) = true ∧
      LitsPre E (.inductDecl lps nps tys false) envP env ∧
      (∀ x ∈ (typeConsts b ++ ctorConsts b ++ recConsts b).map (·.1), IsLitNameG x = false) ∧
      piEnvK tys (RBlock.plain b) (plainEnvK tys b env') = some envπ

/-- `AdmitsK.nested`'s premises that read the block. -/
def NestedPrem (base : VEnv) (E : List KDecl) (envP env env' envπ : VEnv) (rec : List RBlock) (lps : List Name)
    (nps : Nat) (tys : List InductiveType) (recs : List KRec) (n : Nat) (ud : UDecl) (b : SBlock) (tr : Translated)
    (fams : List Fam) : Prop :=
      nestedE (coreAt base) n E env rec lps nps tys recs = some (ud, tr, b, fams) ∧ tr.aux ≠ [] ∧
      notNested E nps tys = false ∧
      NestedWF tr b ud.types.length rec env ud fams ∧ addNested tr b ud.types.length env = some env' ∧
      UDeclImage (defValOf E) (recViewG (coreAt base) E rec) (addCertified tr b ud.types.length rec fams env') rec lps
        nps tys ud ∧
      LevelPin (coreAt base) n E env rec lps tys b.level ∧
      (∀ et ∈ elimE E env lps nps tys recs, LetTyped (defValOf E) (recViewG (coreAt base) E rec) env rec lps b et.types) ∧
      nestedPin (coreAt base) n E env rec lps nps tys recs tr b ud.types.length = true ∧
      uniformK lps nps tys = true ∧ stagesNestedK E env lps nps tys recs = true ∧
      LitsPre E (.inductDecl lps nps tys false) envP env ∧
      (∀ x ∈ (nTypeConsts b ud.types.length ++ nCtorConsts tr b ud.types.length ++
        nRecConsts tr b ud.types.length).map (·.1), IsLitNameG x = false) ∧
      piEnvK tys { b, nuser := ud.types.length, tr } (addCertified tr b ud.types.length rec fams env') = some envπ

/-! ## `NestedData`: syntactic facts about a nested step's output that `Kind.nested` reads

Decidable, so the sweep decides them and `AdmitsKT.nested` records them (user members `d < nuser`): the keys are closed over the parameters; a user member's recursor and constructors are
names that restoration leaves alone; restoring a user constructor's field with the auxiliary-recursor table is
restoring it with `[]`. Stated for the record's translation `tr` and for the one `nestedRecs` restores with (keys shifted
by `b.sh`): the two agree wherever the facts hold, since restoration's first case reads only the table. -/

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

/-- Restoration leaves the constant `c` and its applications alone (the Π-injectivity line's `Clean`). -/
def cleanB (T : Translated) (ar : List (Name × Name)) (c : Name) : Bool :=
  (ar.find? (·.1 == c)).isNone && (T.aux.find? (·.name == c)).isNone && (T.auxOfCtor? c).isNone

/-- The translation `nestedRecs` restores with. -/
def shTr (tr : Translated) (b : SBlock) : Translated :=
  { tr with aux := tr.aux.map fun (a : Aux) => { a with key := b.sh a.key } }

def nestedDataB (tr : Translated) (b : SBlock) (nuser : Nat) : Bool :=
  let ar := auxRecTable b nuser
  decide (1 ≤ nuser ∧ nuser < b.ntypes) &&
  decide ((nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser).map (·.1)).Nodup &&
  tr.aux.all (fun a => closedNB a.key b.nparams) &&
  (List.range nuser).all fun d =>
    cleanB (shTr tr b) ar (b.recName d) &&
    (List.range (b.types[d]!).ctors.length).all fun q =>
      let c := (b.types[d]!).ctors[q]!
      cleanB (shTr tr b) ar c.name &&
      (List.range c.fields.length).all fun a =>
        let ty := (c.fields[a]!).ty
        decide ((shTr tr b).restoreBody ar b.nparams ty (b.nparams + a) =
          (shTr tr b).restoreBody [] b.nparams ty (b.nparams + a)) &&
        decide (tr.restoreBody ar b.nparams ty (b.nparams + a) = tr.restoreBody [] b.nparams ty (b.nparams + a))

/-- `nestedDataB`'s facts, as the Π-injectivity line states them (`nT := shTr tr b`). -/
def NestedData (tr : Translated) (b : SBlock) (nuser : Nat) : Prop :=
  (1 ≤ nuser ∧ nuser < b.ntypes) ∧
  ((nTypeConsts b nuser ++ nCtorConsts tr b nuser ++ nRecConsts tr b nuser).map (·.1)).Nodup ∧
  (∀ a ∈ tr.aux, a.key.ClosedN b.nparams) ∧
  ∀ d < nuser, ∀ q < (b.types[d]!).ctors.length,
    (let ar := auxRecTable b nuser; let nT := shTr tr b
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

theorem nestedData_of_B {tr : Translated} {b : SBlock} {nuser : Nat} (h : nestedDataB tr b nuser = true) :
    NestedData tr b nuser := by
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
