module

public meta import Soulgem.SpecK.NatOps.CertifyRun
public import Soulgem.SpecK.NatOps.Weaken
public import Soulgem.SpecK.NatOps.NumDiv
public import Soulgem.SpecK.TemplPinData
public import Soulgem.SpecK.TemplQ
public import Soulgem.Model.BlockFinal
public meta import Soulgem.NatAdmitted
import all Init.Control.State
import all Init.Data.ByteArray.Lex
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Order.Factories
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level
public import Soulgem.CoreModel
public import Soulgem.SpecK.NatOps.CertifySound
public import Soulgem.SpecK.NatOps.Replay
public import Soulgem.SpecK.NatOps.NatCoreData

@[expose] public section

/-! # The string-literal template types and equals the kernel's expansion -/
namespace Soulgem.SpecK
open Lean Lean4Lean VExpr Soulgem.Spec Soulgem.BlockModel
open Soulgem.SpecK.NatOps hiding natTy

noncomputable section
set_option maxRecDepth 100000

/-- The pins `String.ofList` brings; only `strC s` names them. -/
def templStrNames : List Name := [``String.ofList, `String.ofList._proof_1]
def templConsts0 : List (Name × VConstant) := templConsts.filter fun p => !templStrNames.contains p.1
def templDefs0 : List (Name × VDefEq) := templDefs.filter fun p => !templStrNames.contains p.1

def templPins : List (Name × VConstant) := natCoreConsts ++ templConsts0
def templRules : List (Name × VDefEq) := natCoreDefs ++ templDefs0

/-- The core groups the templates read: every group but the quotient's. -/
def templBase : VEnv := Soulgem.Core.coreEnvOf [.eq, .iff, .nonempty, .propext, .choice]

theorem templBase_le_core : templBase ≤ Soulgem.Core.coreEnv := Soulgem.Core.coreEnvOf_le _

theorem templBase_good : Good templBase := Soulgem.Core.coreEnvOf_good _ (by unfold Soulgem.Core.Closed; decide)

def templEnv : VEnv where
  constants n := match templBase.constants n with
    | some c => some c
    | none => templPins.lookup n
  defeqs d := templBase.defeqs d ∨ ∃ p ∈ templRules, p.2 = d

def TemplCore0 (env : VEnv) : Prop :=
  templBase ≤ env ∧ NatCore env ∧
    (∀ p ∈ templConsts0, env.constants p.1 = some p.2) ∧ ∀ p ∈ templDefs0, env.defeqs p.2

/-- `env` holds the core environment, 3b's numeral pins and the template's pins: one comparison per entry. -/
def TemplCore (env : VEnv) : Prop :=
  Soulgem.Core.coreEnv ≤ env ∧ NatCore env ∧
    (∀ p ∈ templConsts, env.constants p.1 = some p.2) ∧ ∀ p ∈ templDefs, env.defeqs p.2

def TemplHas (env : VEnv) : Prop :=
  templBase ≤ env ∧ NatCore env ∧
    (∀ p ∈ templConsts, env.constants p.1 = some p.2) ∧ ∀ p ∈ templDefs, env.defeqs p.2

theorem TemplCore.has {env : VEnv} (h : TemplCore env) : TemplHas env := ⟨templBase_le_core.trans h.1, h.2⟩

theorem TemplHas.core0 {env : VEnv} (h : TemplHas env) : TemplCore0 env :=
  ⟨h.1, h.2.1, fun p hp => h.2.2.1 p (List.mem_filter.mp hp).1, fun p hp => h.2.2.2 p (List.mem_filter.mp hp).1⟩

theorem TemplCore.core0 {env : VEnv} (h : TemplCore env) : TemplCore0 env := h.has.core0

/-! ## The pinned environment -/

theorem templPins_disjoint : templPins.all (fun p => (templBase.constants p.1).isNone) = true := by
  decide +kernel

theorem templEnv_pins {n : Name} {c : VConstant} (h : templPins.lookup n = some c) :
    templEnv.constants n = some c := by
  have hd := templPins_disjoint
  simp only [List.all_eq_true] at hd
  have := hd _ (lookup_mem h)
  simp only [Option.isNone_iff_eq_none] at this
  simp only [templEnv, this, h]

theorem templEnv_le_base : templBase ≤ templEnv :=
  ⟨fun {_ _} h => by simp only [templEnv, h], fun h => Or.inl h⟩

/-- A pin compare as a decided check (`VConstant` has no decidable equality). -/
def constB (env : VEnv) (x : Name × VConstant) : Bool :=
  match env.constants x.1 with
  | some c => c.uvars == x.2.uvars && c.type == x.2.type
  | none => false

theorem constB_sound {env : VEnv} : ∀ {x : Name × VConstant}, constB env x = true → env.constants x.1 = some x.2
  | (n, ⟨u, t⟩), h => by
    unfold constB at h
    split at h
    · rename_i c hc
      obtain ⟨u', t'⟩ := c
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only at hc ⊢
      rw [hc, h.1, h.2]
    · cases h

def defB (a b : VDefEq) : Bool := a.uvars == b.uvars && a.lhs == b.lhs && a.rhs == b.rhs && a.type == b.type

theorem defB_sound : ∀ {a b : VDefEq}, defB a b = true → a = b
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, h => by
    simp only [defB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    subst h1 h2 h3 h4
    rfl

theorem natCorePins_templEnv : natCoreConsts.all (constB templEnv) = true := by decide +kernel

theorem natCore_templEnv : NatCore templEnv :=
  ⟨fun p hp => constB_sound (List.all_eq_true.mp natCorePins_templEnv p hp),
   fun p hp => Or.inr ⟨p, List.mem_append_left _ hp, rfl⟩⟩

theorem templEnv_le {env : VEnv} (h : TemplCore0 env) : templEnv ≤ env :=
  ⟨fun {n a} hn => by
    simp only [templEnv] at hn
    split at hn
    · rename_i c hc; cases hn; exact h.1.constants hc
    · rcases List.mem_append.mp (lookup_mem hn) with hm | hm
      · exact h.2.1.1 _ hm
      · exact h.2.2.1 _ hm,
   fun {_} hd => by
    rcases hd with hd | ⟨p, hp, rfl⟩
    · exact h.1.defeqs hd
    · rcases List.mem_append.mp hp with hm | hm
      · exact h.2.1.2 _ hm
      · exact h.2.2.2 _ hm⟩

def templClosedB : Bool :=
  templPins.all (fun p => exprClosedB p.2.type 0) &&
    templRules.all fun p => exprClosedB p.2.lhs 0 && exprClosedB p.2.rhs 0 && exprClosedB p.2.type 0

theorem templClosedB_true : templClosedB = true := by decide +kernel

theorem templEnv_closed : Closed templEnv := by
  have hg := templBase_good.1
  have h := templClosedB_true
  simp only [templClosedB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun {n ci} hn => ?_, ?_⟩
  · simp only [templEnv] at hn
    split at hn
    · rename_i c hc; cases hn; exact hg.1 hc
    · exact ⟨.zero, exprClosedB_sound (h.1 _ (lookup_mem hn)), trivial⟩
  · intro df hd
    rcases hd with hd | ⟨p, hp, rfl⟩
    · exact hg.2 hd
    · have := h.2 p hp
      exact ⟨⟨exprClosedB_sound this.1.1, exprClosedB_sound this.2⟩,
        ⟨exprClosedB_sound this.1.2, exprClosedB_sound this.2⟩⟩

/-! ## The Nat block is in `templEnv` (`NatIn`: the numerals' unary form needs its iota rules) -/

theorem addFold_le_of {e e' E : VEnv} {cs : List (Name × VConstant)} (h : addFold e cs = some e')
    (he : e ≤ E) (hc : ∀ x ∈ cs, E.constants x.1 = some x.2) : e' ≤ E := by
  obtain ⟨_, hdf, _, hcs, _, _⟩ := addFold_spec h
  refine ⟨fun {n a} hn => ?_, fun {d} hd => ?_⟩
  · rcases hcs _ _ hn with ⟨x, hx, rfl, rfl⟩ | hn
    · exact hc x hx
    · exact he.constants hn
  · rw [hdf] at hd
    exact he.defeqs hd

theorem foldl_addDefEq_le_of : ∀ (dfs : List VDefEq) {e E : VEnv}, e ≤ E → (∀ d ∈ dfs, E.defeqs d) →
    dfs.foldl VEnv.addDefEq e ≤ E
  | [], _, _, he, _ => he
  | d :: ds, e, _, he, hd =>
    foldl_addDefEq_le_of ds (e := e.addDefEq d)
      ⟨fun h => he.constants h, fun h => h.elim (fun h => h ▸ hd d List.mem_cons_self) he.defeqs⟩
      fun x hx => hd x (List.mem_cons_of_mem _ hx)

theorem SBlock.add_le_of {kp : Soulgem.Spec.KProfile} {b : SBlock} {env env' E : VEnv} (h : b.add kp env = some env') (hE : env ≤ E)
    (hc : ∀ x ∈ typeConsts b ++ ctorConsts b ++ recConsts kp b, E.constants x.1 = some x.2)
    (hd : ∀ d ∈ (List.range b.ntypes).flatMap (fun d => (List.range (b.types[d]!).ctors.length).map (b.iota kp d)),
      E.defeqs d) : env' ≤ E := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, rfl⟩ := add_spec h
  rw [withTypes_eq] at h1
  have l1 := addFold_le_of h1 hE fun x hx => hc x (List.mem_append_left _ (List.mem_append_left _ hx))
  have l2 := addFold_le_of h2 l1 fun x hx => hc x (List.mem_append_left _ (List.mem_append_right _ hx))
  have l3 := addFold_le_of h3 l2 fun x hx => hc x (List.mem_append_right _ hx)
  rw [iotaFold_eq]
  exact foldl_addDefEq_le_of _ l3 hd

theorem natBlock_add_templBase : ∃ env', Soulgem.Nested.natBlock.add .k436 templBase = some env' := by
  unfold SBlock.add
  simp [SBlock.withTypes, SBlock.ctors, SBlock.ntypes, SBlock.recName, SBlock.recUvars, SBlock.recType,
    Soulgem.Nested.natBlock, VEnv.addConst, templBase, Soulgem.Core.coreEnvOf, Soulgem.Core.lookupC,
    Soulgem.Core.coreConsts, Soulgem.Core.inGroups, Soulgem.Core.groupOf]

theorem natIn_templEnv : NatIn .k436 templEnv := by
  obtain ⟨env₁, hadd⟩ := natBlock_add_templBase
  have hc : (typeConsts Soulgem.Nested.natBlock ++ ctorConsts Soulgem.Nested.natBlock ++
      recConsts .k436 Soulgem.Nested.natBlock).all (constB templEnv) = true := by decide +kernel
  have hd : ((List.range Soulgem.Nested.natBlock.ntypes).flatMap fun d =>
      (List.range (Soulgem.Nested.natBlock.types[d]!).ctors.length).map (Soulgem.Nested.natBlock.iota .k436 d)).all
      (fun d => templRules.any fun p => defB p.2 d) = true := by decide +kernel
  refine ⟨_, _, hadd, SBlock.add_le_of hadd templEnv_le_base
    (fun x hx => constB_sound (List.all_eq_true.mp hc x hx)) fun d hd' => ?_⟩
  obtain ⟨p, hp, hpd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hd d hd')
  exact Or.inr ⟨p, hp, defB_sound hpd⟩

/-! ## The certified questions -/

theorem templRule {n : Name} {df : VDefEq} (h : templRules.lookup n = some df) : templEnv.defeqs df :=
  Or.inr ⟨(n, df), lookup_mem h, rfl⟩

set_option maxHeartbeats 0 in
theorem templTypings_ok : RowsOk templEnv (templTypings.map fun x => (x.1.reverse, x.2.1, x.2.1, x.2.2)) := by
  replay_in natCoreConsts templConsts ; natCoreDefs templDefs ; templRule

set_option maxHeartbeats 0 in
theorem templRows_ok : RowsOk templEnv templRows := by replay_in natCoreConsts templConsts ; natCoreDefs templDefs ; templRule

/-! ## Substitution and congruence at `templEnv` -/

local notation "E" => templEnv

theorem closed0 {e A : VExpr} (h : templEnv.HasType 0 [] e A) : e.ClosedN ∧ A.ClosedN :=
  let h := VEnv.IsDefEq.closedN' templEnv_closed h trivial; ⟨h.1, h.2.2⟩

theorem natB_inst (m : Nat) (e : VExpr) (k : Nat) : (natB m).inst e k = natB m :=
  (natB_closed m).instN_eq (Nat.zero_le _)

theorem templBnd_closed : templBnd.ClosedN := by
  simp only [templBnd, appN, List.foldl, VExpr.ClosedN, natTy, natB_closed, and_self]

theorem templBnd_inst (e : VExpr) (k : Nat) : templBnd.inst e k = templBnd :=
  templBnd_closed.instN_eq (Nat.zero_le _)

theorem inst_closed {x : VExpr} (cx : x.ClosedN) (e : VExpr) (k : Nat) : x.inst e k = x :=
  cx.instN_eq (Nat.zero_le _)

theorem lift0_inst {y : VExpr} (cy : y.ClosedN) (e : VExpr) : ((VExpr.bvar 0).lift.inst y (0 + 1)).inst e = y := by
  have : (VExpr.bvar 0).lift.inst y (0 + 1) = y.lift := rfl
  rw [this, cy.lift_eq, inst_closed cy]

theorem lift1_inst {y : VExpr} (cy : y.ClosedN) (e f : VExpr) :
    ((((VExpr.bvar 0).lift.lift.inst y (0 + 1 + 1)).inst e (0 + 1)).inst f) = y := by
  have : (VExpr.bvar 0).lift.lift.inst y (0 + 1 + 1) = y.liftN 2 := rfl
  rw [this, cy.liftN_eq (Nat.zero_le _), inst_closed cy, inst_closed cy]

theorem appN_inst (e : VExpr) (k : Nat) : ∀ (f : VExpr) (as : List VExpr),
    (appN f as).inst e k = appN (f.inst e k) (as.map (·.inst e k))
  | _, [] => rfl
  | f, a :: as => appN_inst e k (.app f a) as

theorem ltV_inst (a b e : VExpr) (k : Nat) : (ltV a b).inst e k = ltV (a.inst e k) (b.inst e k) := rfl
theorem leV_inst (a b e : VExpr) (k : Nat) : (leV a b).inst e k = leV (a.inst e k) (b.inst e k) := rfl
theorem natSuccV_inst (a e : VExpr) (k : Nat) : (natSuccV a).inst e k = natSuccV (a.inst e k) := rfl
theorem natBleV_inst (a b e : VExpr) (k : Nat) : (natBleV a b).inst e k = natBleV (a.inst e k) (b.inst e k) := rfl
theorem eqTrueV_inst (b e : VExpr) (k : Nat) : (eqTrueV b).inst e k = eqTrueV (b.inst e k) := rfl
theorem vA_inst (x e : VExpr) (k : Nat) : (vA x).inst e k = vA (x.inst e k) := by
  simp only [vA, ltV_inst, natB_inst]
theorem vC_inst (x e : VExpr) (k : Nat) : (vC x).inst e k = vC (x.inst e k) := by
  simp only [vC, ltV_inst, natB_inst]
theorem vD_inst (x e : VExpr) (k : Nat) : (vD x).inst e k = vD (x.inst e k) := by
  simp only [vD, ltV_inst, natB_inst]
theorem vB_inst (x e : VExpr) (k : Nat) : (vB x).inst e k = vB (x.inst e k) := by
  show (appN (.const ``And []) [vC x, vD x]).inst e k = appN (.const ``And []) [vC (x.inst e k), vD (x.inst e k)]
  simp only [appN_inst, List.map_cons, List.map_nil, vC_inst, vD_inst, VExpr.inst]
theorem validV_inst (x e : VExpr) (k : Nat) : (validV x).inst e k = validV (x.inst e k) := by
  show (appN (.const ``Or []) [vA x, vB x]).inst e k = appN (.const ``Or []) [vA (x.inst e k), vB (x.inst e k)]
  simp only [appN_inst, List.map_cons, List.map_nil, vA_inst, vB_inst, VExpr.inst]

theorem defeq_inst1 {A e₁ e₂ T x : VExpr} (hx : templEnv.HasType 0 [] x A) (h : templEnv.IsDefEq 0 [A] e₁ e₂ T) :
    templEnv.IsDefEq 0 [] (e₁.inst x) (e₂.inst x) (T.inst x) :=
  IsDefEq.instNC templEnv_closed hx .zero h

theorem defeq_inst2 {A B e₁ e₂ T x y : VExpr} (cB : B.ClosedN) (hx : templEnv.HasType 0 [] x A)
    (hy : templEnv.HasType 0 [] y B) (h : templEnv.IsDefEq 0 [B, A] e₁ e₂ T) :
    templEnv.IsDefEq 0 [] ((e₁.inst x 1).inst y) ((e₂.inst x 1).inst y) ((T.inst x 1).inst y) := by
  have W : Ctx.InstN [] x A 1 [B, A] [B] := by
    have := Ctx.InstN.succ (A := B) (k := 0) (Ctx.InstN.zero (Γ₀ := []) (e₀ := x) (A₀ := A))
    rwa [inst_closed cB] at this
  exact IsDefEq.instNC templEnv_closed hy .zero (IsDefEq.instNC templEnv_closed hx W h)

theorem cong2 {Γ : List VExpr} {F A S a a' b b' : VExpr} (hF : templEnv.HasType 0 Γ F (.forallE A (.forallE A S)))
    (cA : A.ClosedN) (cS : S.ClosedN) (ha : templEnv.IsDefEq 0 Γ a a' A) (hb : templEnv.IsDefEq 0 Γ b b' A) :
    templEnv.IsDefEq 0 Γ (.app (.app F a) b) (.app (.app F a') b') S := by
  have h1 := VEnv.IsDefEq.appDF hF ha
  simp only [VExpr.inst, inst_closed cA, inst_closed cS] at h1
  have h2 := VEnv.IsDefEq.appDF h1 hb
  rwa [inst_closed cS] at h2

/-! ## The generic results as typings and equations -/

theorem t_u : templEnv.HasType 0 uCtx uvalB u32Ty := Replay.typings_of_rows templTypings_ok 0
theorem t_mk : templEnv.HasType 0 [] (.const ``Char.mk []) charMkTy := Replay.typings_of_rows templTypings_ok 1
theorem t_templ : templEnv.HasType 0 [listCharTy] (templOf (.bvar 0)) strTy := Replay.typings_of_rows templTypings_ok 2
theorem t_nil : templEnv.HasType 0 [] (.app (.const ``List.nil [.zero]) charTy) listCharTy :=
  Replay.typings_of_rows templTypings_ok 3
theorem t_cons : templEnv.HasType 0 [listCharTy, charTy] (appN (.const ``List.cons [.zero]) [charTy, .bvar 1, .bvar 0])
    listCharTy := Replay.typings_of_rows templTypings_ok 4
theorem t_leb : templEnv.HasType 0 [natTy, natTy] (appN (.const ``Nat.le_of_ble_eq_true []) [.bvar 1, .bvar 0])
    (.forallE (eqTrueV (natBleV (.bvar 1) (.bvar 0))) (leV (.bvar 2) (.bvar 1))) :=
  Replay.typings_of_rows templTypings_ok 5
theorem t_refl : templEnv.HasType 0 [] (appN (.const ``Eq.refl [.succ .zero]) [boolT, trueV]) (eqTrueV trueV) :=
  Replay.typings_of_rows templTypings_ok 6
theorem t_eqF : templEnv.HasType 0 [] (appN (.const ``Eq [.succ .zero]) [boolT]) (propFam2 boolT) :=
  Replay.typings_of_rows templTypings_ok 7
theorem t_leF : templEnv.HasType 0 [] (appN (.const ``LE.le [.zero]) [natTy, .const ``instLENat []]) (propFam2 natTy) :=
  Replay.typings_of_rows templTypings_ok 8
theorem t_ltF : templEnv.HasType 0 [] (appN (.const ``LT.lt [.zero]) [natTy, .const ``instLTNat []]) (propFam2 natTy) :=
  Replay.typings_of_rows templTypings_ok 9
theorem t_bleF : templEnv.HasType 0 [] (.const ``Nat.ble []) (.forallE natTy (.forallE natTy boolT)) :=
  Replay.typings_of_rows templTypings_ok 10
theorem t_orF : templEnv.HasType 0 [] (.const ``Or []) (propFam2 (.sort .zero)) := Replay.typings_of_rows templTypings_ok 11
theorem t_andF : templEnv.HasType 0 [] (.const ``And []) (propFam2 (.sort .zero)) := Replay.typings_of_rows templTypings_ok 12
theorem t_inl : templEnv.HasType 0 [.sort .zero, .sort .zero] (appN (.const ``Or.inl []) [.bvar 1, .bvar 0])
    (.forallE (.bvar 1) (appN (.const ``Or []) [.bvar 2, .bvar 1])) := Replay.typings_of_rows templTypings_ok 13
theorem t_inr : templEnv.HasType 0 [.sort .zero, .sort .zero] (appN (.const ``Or.inr []) [.bvar 1, .bvar 0])
    (.forallE (.bvar 0) (appN (.const ``Or []) [.bvar 2, .bvar 1])) := Replay.typings_of_rows templTypings_ok 14
theorem t_and : templEnv.HasType 0 [.sort .zero, .sort .zero] (appN (.const ``And.intro []) [.bvar 1, .bvar 0])
    (.forallE (.bvar 1) (.forallE (.bvar 1) (appN (.const ``And []) [.bvar 3, .bvar 2]))) :=
  Replay.typings_of_rows templTypings_ok 15
theorem r_lt : templEnv.IsDefEq 0 [natTy, natTy] (ltV (.bvar 1) (.bvar 0)) (leV (natSuccV (.bvar 1)) (.bvar 0)) (.sort .zero) :=
  Replay.row_of_rows templRows_ok 0
theorem r_bnd : templEnv.IsDefEq 0 [] templBnd (natPowV (natB 2) (natB 32)) natTy :=
  Replay.row_of_rows templRows_ok 1
theorem r_u : templEnv.IsDefEq 0 uCtx (.app (.const ``UInt32.isValidChar []) uvalB)
    (.app (.const ``Nat.isValidChar []) (.bvar 1)) (.sort .zero) :=
  Replay.row_of_rows templRows_ok 2
theorem r_ofNat : templEnv.IsDefEq 0 [natTy] (ofNatV (.bvar 0)) (.bvar 0) natTy :=
  Replay.row_of_rows templRows_ok 3

/-! ## Numerals -/

theorem natB_ty (n : Nat) : templEnv.HasType 0 [] (natB n) natTy := natB_hasType natIn_templEnv n

theorem ble_true {a b : Nat} (h : a ≤ b) : templEnv.IsDefEq 0 [] (natBleV (natB a) (natB b)) trueV boolT := by
  have := natStep_derivable (U := 0) (Γ := []) natCore_templEnv natIn_templEnv (.ble a b)
    (by show NatStep.fam (.ble 0 0) ∈ structuralFams; decide)
  simp only [NatStep.lhsB, NatStep.rhsB, NatStep.ty, decide_eq_true h] at this
  exact this

theorem bnd_eq : templEnv.IsDefEq 0 [] templBnd (natB (2 ^ 32)) natTy := by
  have := natStep_derivable (U := 0) (Γ := []) natCore_templEnv natIn_templEnv (.pow 2 32)
    (by decide)
  simp only [NatStep.lhsB, NatStep.rhsB, NatStep.ty] at this
  exact r_bnd.trans this

theorem bnd_ty : templEnv.HasType 0 [] templBnd natTy := bnd_eq.hasType.1

theorem ble_bnd {a : Nat} (h : a ≤ 2 ^ 32) : templEnv.IsDefEq 0 [] (natBleV (natB a) templBnd) trueV boolT := by
  have hc := cong2 t_bleF (by trivial) (by trivial) (natB_ty a) bnd_eq
  exact hc.trans (ble_true h)

/-! ## `templLe` proves `≤`, and `<` at the successor -/

theorem le_ty {x y : VExpr} (hx : templEnv.HasType 0 [] x natTy) (hy : templEnv.HasType 0 [] y natTy)
    (hb : templEnv.IsDefEq 0 [] (natBleV x y) trueV boolT) : templEnv.HasType 0 [] (templLe x y) (leV x y) := by
  have cx := (closed0 hx).1
  have cy := (closed0 hy).1
  have h2 := defeq_inst2 (by trivial) hx hy t_leb
  simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, leV_inst, natBleV_inst,
      eqTrueV_inst, VExpr.instVar_zero,
      VExpr.instVar_succ, VExpr.instVar_lower, inst_closed cx, cx.lift_eq] at h2
  have hr : templEnv.HasType 0 [] (appN (.const ``Eq.refl [.succ .zero]) [boolT, trueV]) (eqTrueV (natBleV x y)) :=
    VEnv.IsDefEq.defeq (cong2 t_eqF (by trivial) (by trivial) hb.symm (VEnv.IsDefEq.hasType hb).2) t_refl
  have h3 := VEnv.HasType.app h2 hr
  simp only [leV_inst, inst_closed cx, lift0_inst cy] at h3
  exact h3

theorem lt_ty {a : Nat} {y : VExpr} (hy : templEnv.HasType 0 [] y natTy)
    (hb : templEnv.IsDefEq 0 [] (natBleV (natB (a + 1)) y) trueV boolT) :
    templEnv.HasType 0 [] (templLe (natB (a + 1)) y) (ltV (natB a) y) := by
  have cy := (closed0 hy).1
  have h1 := le_ty (natB_ty (a + 1)) hy hb
  have hs : templEnv.IsDefEq 0 [] (leV (natB (a + 1)) y) (leV (natSuccV (natB a)) y) (.sort .zero) :=
    cong2 t_leF (by trivial) (by trivial) (natB_succ natIn_templEnv a).symm (VEnv.IsDefEq.hasType hy).1
  have hr := defeq_inst2 (by trivial) (natB_ty a) hy r_lt
  simp only [VExpr.inst, ltV_inst, leV_inst, natSuccV_inst, 
      natB_inst, VExpr.instVar_zero,
      VExpr.instVar_succ, VExpr.instVar_lower, (natB_closed a).lift_eq] at hr
  exact VEnv.IsDefEq.defeq (hs.trans hr.symm) h1

/-! ## `Nat.isValidChar` at a code point -/

theorem ofN_eq (n : Nat) : templEnv.IsDefEq 0 [] (ofNatV (natB n)) (natB n) natTy := by
  have h := defeq_inst1 (natB_ty n) r_ofNat
  simp only [ofNatV, VExpr.inst, appN_inst, List.map_cons, List.map_nil, natTy, VExpr.instVar_zero,
    ] at h
  exact h

/-- `Nat.isValidChar`'s body as its pinned equation writes it (numerals through `OfNat.ofNat`). -/
def bodyO : VExpr :=
  appN (.const ``Or []) [ltV (.bvar 0) (ofNatV (natB 0xd800)),
    appN (.const ``And []) [ltV (ofNatV (natB 0xdfff)) (.bvar 0), ltV (.bvar 0) (ofNatV (natB 0x110000))]]

def ivcDef : VDefEq := ⟨0, .const ``Nat.isValidChar [], .lam natTy bodyO, .forallE natTy (.sort .zero)⟩

theorem ivc_rule : templEnv.defeqs ivcDef := by
  have h : (templRules.lookup ``Nat.isValidChar).any (defB · ivcDef) = true := by decide +kernel
  cases hl : templRules.lookup ``Nat.isValidChar with
  | none => simp only [hl, Option.any_none, Bool.false_eq_true] at h
  | some d =>
    simp only [hl, Option.any_some] at h
    exact Or.inr ⟨_, lookup_mem hl, defB_sound h⟩

theorem ivc_unfold : templEnv.IsDefEq 0 [] (.const ``Nat.isValidChar []) (.lam natTy bodyO) (.forallE natTy (.sort .zero)) :=
  VEnv.IsDefEq.extra (ls := []) ivc_rule (by simp) rfl

theorem bodyO_ty : templEnv.HasType 0 [natTy] bodyO (.sort .zero) := by
  have hy : templEnv.HasType 0 [natTy] (.bvar 0) natTy := .bvar .zero
  have hk (n : Nat) : templEnv.HasType 0 [natTy] (ofNatV (natB n)) natTy :=
    HasType.weak0C templEnv_closed (ofN_eq n).hasType.1
  have lt := HasType.weak0C (Γ := [natTy]) templEnv_closed t_ltF
  exact cong2 (HasType.weak0C templEnv_closed t_orF) (by trivial) (by trivial)
    (cong2 lt (by trivial) (by trivial) hy (hk 0xd800))
    (cong2 (HasType.weak0C templEnv_closed t_andF) (by trivial) (by trivial)
      (cong2 lt (by trivial) (by trivial) (hk 0xdfff) hy) (cong2 lt (by trivial) (by trivial) hy (hk 0x110000)))

theorem ivc_eq {x : VExpr} (hx : templEnv.HasType 0 [] x natTy) :
    templEnv.IsDefEq 0 [] (.app (.const ``Nat.isValidChar []) x) (validV x) (.sort .zero) := by
  have cx := (closed0 hx).1
  have h2 := VEnv.IsDefEq.appDF ivc_unfold hx
  have h3 := VEnv.IsDefEq.beta bodyO_ty hx
  have e3 : bodyO.inst x = appN (.const ``Or []) [ltV x (ofNatV (natB 0xd800)),
      appN (.const ``And []) [ltV (ofNatV (natB 0xdfff)) x, ltV x (ofNatV (natB 0x110000))]] := by
    simp only [bodyO, ofNatV, VExpr.inst, appN_inst, List.map_cons, List.map_nil, ltV_inst, natTy, natB_inst,
      VExpr.instVar_zero]
  rw [e3] at h3
  have lt := t_ltF
  have h5 := cong2 t_orF (by trivial) (by trivial) (cong2 lt (by trivial) (by trivial) hx (ofN_eq 0xd800))
    (cong2 t_andF (by trivial) (by trivial) (cong2 lt (by trivial) (by trivial) (ofN_eq 0xdfff) hx)
      (cong2 lt (by trivial) (by trivial) hx (ofN_eq 0x110000)))
  exact h2.trans (h3.trans h5)

/-! ## One character -/

/-- `templChar`'s `UInt32` value at a code point and its bound proof. -/
def uvalAt (x p : VExpr) : VExpr :=
  .app (.const ``UInt32.ofBitVec []) (appN (.const ``BitVec.ofFin []) [natB 32, appN (.const ``Fin.mk []) [templBnd, x, p]])

def charAt (x p q : VExpr) : VExpr := appN (.const ``Char.mk []) [uvalAt x p, q]

def qTerm (n : Nat) : VExpr :=
  let ln := natB n
  if n < 0xd800 then appN (.const ``Or.inl []) [vA ln, vB ln, templLe (natB (n + 1)) (natB 0xd800)]
  else appN (.const ``Or.inr []) [vA ln, vB ln, appN (.const ``And.intro [])
    [vC ln, vD ln, templLe (natB 0xe000) ln, templLe (natB (n + 1)) (natB 0x110000)]]

theorem templChar_eq (n : Nat) : templChar n = charAt (natB n) (templLe (natB (n + 1)) templBnd) (qTerm n) := by
  unfold templChar charAt uvalAt qTerm; split <;> rfl

theorem inst_uCtx {x p e₁ e₂ T : VExpr} (hx : templEnv.HasType 0 [] x natTy) (hp : templEnv.HasType 0 [] p (ltV x templBnd))
    (h : templEnv.IsDefEq 0 uCtx e₁ e₂ T) :
    templEnv.IsDefEq 0 [] ((e₁.inst x 1).inst p) ((e₂.inst x 1).inst p) ((T.inst x 1).inst p) := by
  have e2 : (ltV (.bvar 0) templBnd).inst x 0 = ltV x templBnd := by
    simp only [ltV_inst, templBnd_inst, VExpr.inst, VExpr.instVar_zero]
  have W1 : Ctx.InstN [] x natTy 1 uCtx [ltV x templBnd] := by
    have := Ctx.InstN.succ (A := ltV (.bvar 0) templBnd) (k := 0)
      (Ctx.InstN.zero (Γ₀ := []) (e₀ := x) (A₀ := natTy))
    rwa [e2] at this
  exact IsDefEq.instNC templEnv_closed hp .zero (IsDefEq.instNC templEnv_closed hx W1 h)

theorem uvalB_inst {x p : VExpr} (cx : x.ClosedN) (_cp : p.ClosedN) : (uvalB.inst x 1).inst p = uvalAt x p := by
  simp only [uvalB, uvalAt, VExpr.inst, appN_inst, List.map_cons, List.map_nil, natB_inst, templBnd_inst,
    VExpr.instVar_zero, VExpr.instVar_succ, VExpr.instVar_lower, inst_closed cx, cx.lift_eq,
    ]

theorem charAt_ty {x p q : VExpr} (hx : templEnv.HasType 0 [] x natTy) (hp : templEnv.HasType 0 [] p (ltV x templBnd))
    (hq : templEnv.HasType 0 [] q (validV x)) : templEnv.HasType 0 [] (charAt x p q) charTy := by
  have cx := (closed0 hx).1
  have cp := (closed0 hp).1
  have hu := inst_uCtx hx hp t_u
  have ru := inst_uCtx hx hp r_u
  rw [uvalB_inst cx cp] at hu
  simp only [u32Ty, VExpr.inst, VExpr.instVar_succ, VExpr.instVar_zero, 
    uvalB_inst cx cp, inst_closed cx, cx.lift_eq] at hu ru
  have cu := (closed0 hu).1
  have a1 := VEnv.HasType.app t_mk hu
  simp only [charTy, VExpr.inst, VExpr.instVar_zero] at a1
  have hq' := VEnv.IsDefEq.defeq (ru.trans (ivc_eq hx)).symm hq
  exact VEnv.HasType.app a1 hq'

theorem vA_ty {x : VExpr} (hx : templEnv.HasType 0 [] x natTy) : templEnv.HasType 0 [] (vA x) (.sort .zero) :=
  cong2 t_ltF (by trivial) (by trivial) hx (natB_ty _)
theorem vC_ty {x : VExpr} (hx : templEnv.HasType 0 [] x natTy) : templEnv.HasType 0 [] (vC x) (.sort .zero) :=
  cong2 t_ltF (by trivial) (by trivial) (natB_ty _) hx
theorem vD_ty {x : VExpr} (hx : templEnv.HasType 0 [] x natTy) : templEnv.HasType 0 [] (vD x) (.sort .zero) :=
  cong2 t_ltF (by trivial) (by trivial) hx (natB_ty _)
theorem vB_ty {x : VExpr} (hx : templEnv.HasType 0 [] x natTy) : templEnv.HasType 0 [] (vB x) (.sort .zero) :=
  cong2 t_andF (by trivial) (by trivial) (vC_ty hx) (vD_ty hx)

theorem head_inst {a b e T : VExpr} (ha : templEnv.HasType 0 [] a (.sort .zero)) (hb : templEnv.HasType 0 [] b (.sort .zero))
    (h : templEnv.HasType 0 [.sort .zero, .sort .zero] e T) :
    templEnv.HasType 0 [] ((e.inst a 1).inst b) ((T.inst a 1).inst b) :=
  defeq_inst2 (by trivial) ha hb h

theorem qTerm_ty {n : Nat} (hv : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) :
    templEnv.HasType 0 [] (qTerm n) (validV (natB n)) := by
  have hx := natB_ty n
  have ca := (closed0 (vA_ty hx)).1
  have cb := (closed0 (vB_ty hx)).1
  have cc := (closed0 (vC_ty hx)).1
  have cd := (closed0 (vD_ty hx)).1
  unfold qTerm
  split
  · rename_i hn
    dsimp only
    have hf := head_inst (vA_ty hx) (vB_ty hx) t_inl
    simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, VExpr.instVar_zero, VExpr.instVar_succ,
      VExpr.instVar_lower, inst_closed ca, ca.lift_eq] at hf
    have h := VEnv.HasType.app hf (lt_ty (a := n) (natB_ty 0xd800) (ble_true (by omega)))
    simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, inst_closed ca, lift0_inst cb] at h
    exact h
  · rename_i hn
    dsimp only
    have ha := head_inst (vC_ty hx) (vD_ty hx) t_and
    simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, VExpr.instVar_zero, VExpr.instVar_succ,
      VExpr.instVar_lower, inst_closed cc, cc.lift_eq] at ha
    have h1 := VEnv.HasType.app ha (lt_ty (a := 0xdfff) hx (ble_true (by omega)))
    simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, 
      inst_closed cc, lift0_inst cd] at h1
    have h2 := VEnv.HasType.app h1 (lt_ty (a := n) (natB_ty 0x110000) (ble_true (by omega)))
    simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, inst_closed cc, lift1_inst cd] at h2
    have hf := head_inst (vA_ty hx) (vB_ty hx) t_inr
    simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, VExpr.instVar_zero, VExpr.instVar_succ,
      VExpr.instVar_lower, inst_closed ca, ca.lift_eq] at hf
    have h := VEnv.HasType.app hf h2
    simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, inst_closed ca, lift0_inst cb] at h
    exact h

/-! ## The template -/

theorem templChar_ty {n : Nat} (hv : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) :
    templEnv.HasType 0 [] (templChar n) charTy := by
  rw [templChar_eq]
  exact charAt_ty (natB_ty n) (lt_ty bnd_ty (ble_bnd (by omega))) (qTerm_ty hv)

theorem char_valid (c : Char) : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid

theorem templChars_ty : ∀ (l : List Char),
    templEnv.HasType 0 [] (l.foldr (init := .app (.const ``List.nil [.zero]) charTy) fun c e =>
      appN (.const ``List.cons [.zero]) [charTy, templChar c.toNat, e]) listCharTy
  | [] => t_nil
  | c :: l => by
    have hc := templChar_ty (char_valid c)
    have hl := templChars_ty l
    have cc := (closed0 hc).1
    have cl := (closed0 hl).1
    have h := defeq_inst2 (by trivial) hc hl t_cons
    simp only [VExpr.inst, appN_inst, List.map_cons, List.map_nil, 
      VExpr.instVar_zero,
      VExpr.instVar_succ, VExpr.instVar_lower, inst_closed cc, cc.lift_eq] at h
    simp only [List.foldr_cons]
    exact h

theorem templOf_inst {l : VExpr} (_cl : l.ClosedN) : (templOf (.bvar 0)).inst l = templOf l := by
  simp only [templOf, VExpr.inst, appN_inst, List.map_cons, List.map_nil, 
      VExpr.instVar_zero,
      ]

theorem templ_hasType {env : VEnv} (hT : TemplCore0 env) (s : String) : DefWF env (litVal s) := by
  have hl := templChars_ty s.toList
  have cl := (closed0 hl).1
  have h := defeq_inst1 hl t_templ
  rw [templOf_inst cl] at h
  exact VEnv.HasType.mono (templEnv_le hT) h

/-! ## `String.ofList`'s pins: `templEnvS` -/

def templPinsS : List (Name × VConstant) := natCoreConsts ++ templConsts
def templRulesS : List (Name × VDefEq) := natCoreDefs ++ templDefs

def templEnvS : VEnv where
  constants n := match templBase.constants n with
    | some c => some c
    | none => templPinsS.lookup n
  defeqs d := templBase.defeqs d ∨ ∃ p ∈ templRulesS, p.2 = d

theorem templEnvS_le {env : VEnv} (h : TemplHas env) : templEnvS ≤ env :=
  ⟨fun {n a} hn => by
    simp only [templEnvS] at hn
    split at hn
    · rename_i c hc; cases hn; exact h.1.constants hc
    · rcases List.mem_append.mp (lookup_mem hn) with hm | hm
      · exact h.2.1.1 _ hm
      · exact h.2.2.1 _ hm,
   fun {_} hd => by
    rcases hd with hd | ⟨p, hp, rfl⟩
    · exact h.1.defeqs hd
    · rcases List.mem_append.mp hp with hm | hm
      · exact h.2.1.2 _ hm
      · exact h.2.2.2 _ hm⟩

theorem templEnvS_le_base : templBase ≤ templEnvS :=
  ⟨fun {_ _} h => by simp only [templEnvS, h], fun h => Or.inl h⟩

theorem templHas_templEnvS : TemplHas templEnvS := by
  have h1 : natCoreConsts.all (constB templEnvS) = true := by decide +kernel
  have h2 : templConsts.all (constB templEnvS) = true := by decide +kernel
  exact ⟨templEnvS_le_base,
    ⟨fun p hp => constB_sound (List.all_eq_true.mp h1 p hp), fun p hp => Or.inr ⟨p, List.mem_append_left _ hp, rfl⟩⟩,
    fun p hp => constB_sound (List.all_eq_true.mp h2 p hp), fun p hp => Or.inr ⟨p, List.mem_append_right _ hp, rfl⟩⟩

theorem templEnv_le_S : templEnv ≤ templEnvS := templEnv_le templHas_templEnvS.core0

def templClosedSB : Bool :=
  templPinsS.all (fun p => exprClosedB p.2.type 0) &&
    templRulesS.all fun p => exprClosedB p.2.lhs 0 && exprClosedB p.2.rhs 0 && exprClosedB p.2.type 0

theorem templClosedSB_true : templClosedSB = true := by decide +kernel

theorem templEnvS_closed : Closed templEnvS := by
  have hg := templBase_good.1
  have h := templClosedSB_true
  simp only [templClosedSB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun {n ci} hn => ?_, ?_⟩
  · simp only [templEnvS] at hn
    split at hn
    · rename_i c hc; cases hn; exact hg.1 hc
    · exact ⟨.zero, exprClosedB_sound (h.1 _ (lookup_mem hn)), trivial⟩
  · intro df hd
    rcases hd with hd | ⟨p, hp, rfl⟩
    · exact hg.2 hd
    · have := h.2 p hp
      exact ⟨⟨exprClosedB_sound this.1.1, exprClosedB_sound this.2⟩,
        ⟨exprClosedB_sound this.1.2, exprClosedB_sound this.2⟩⟩

theorem templRuleS {n : Name} {df : VDefEq} (h : templRulesS.lookup n = some df) : templEnvS.defeqs df :=
  Or.inr ⟨(n, df), lookup_mem h, rfl⟩

def strRows : List Row := [([listCharTy], .app (.const ``String.ofList []) (.bvar 0), templOf (.bvar 0), strTy)]

set_option maxHeartbeats 0 in
theorem strRows_ok : RowsOk templEnvS strRows := by replay_in natCoreConsts templConsts ; natCoreDefs templDefs ; templRuleS

theorem r_str : templEnvS.IsDefEq 0 [listCharTy] (.app (.const ``String.ofList []) (.bvar 0)) (templOf (.bvar 0))
    strTy := Replay.row_of_rows strRows_ok 0

theorem strC_defeq_templ {env : VEnv} (hT : TemplHas env) (s : String) :
    env.IsDefEq 0 [] (strC s) (templ s) strTy := by
  have hl₀ := templChars_ty s.toList
  have cl := (closed0 hl₀).1
  have h := IsDefEq.instNC templEnvS_closed (VEnv.HasType.mono templEnv_le_S hl₀) .zero r_str
  rw [templOf_inst cl] at h
  simp only [VExpr.inst, VExpr.instVar_zero, strTy] at h
  exact VEnv.IsDefEq.mono (templEnvS_le hT) h


/-! ## G33's K side: where the template's pins are present, the literal relations are G29's -/

theorem templCore0_mono {env env' : VEnv} (h : TemplCore0 env) (hle : env ≤ env') : TemplCore0 env' :=
  ⟨h.1.trans hle, ⟨fun p hp => hle.1 (h.2.1.1 p hp), fun p hp => hle.2 (h.2.1.2 p hp)⟩,
    fun p hp => hle.1 (h.2.2.1 p hp), fun p hp => hle.2 (h.2.2.2 p hp)⟩

theorem LitsPre.toP_templ {Ed : List KDecl} {d : Declaration} {envP env : VEnv} (hT : TemplCore0 envP)
    (hN : NoNewRoots envP) (h : LitsPre Ed d envP env) : LitsPreP Ed d envP env ∧ NoNewRoots env :=
  h.toP (templ_hasType hT) hN

end
end Soulgem.SpecK
