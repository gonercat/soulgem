module

public import Sgcheck.U.SweepRow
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
import all Init.ShareCommon
import all Init.Util
import all Init.WFExtrinsicFix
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

/-! # The families' certification against the chain -/

namespace Sgcheck.U.Sweep
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.SpecK.Transfer Soulgem.Checker Soulgem.BlockModel Soulgem.Nested

theorem constIs_of_envLE {senv env : VEnv} (hle : EnvLE senv env) {c : Name} {T : VExpr}
    (h : NatOps.constIs senv c T = true) : NatOps.constIs env c T = true := by
  unfold NatOps.constIs at h ⊢
  cases hc : senv.constants c with
  | none => rw [hc] at h; cases h
  | some ci => rw [hc] at h; rw [hle.cons hc]; exact h

theorem rowsOk_of_uCheck {env : VEnv} {cx : Cx} {st : St} (hM : MetaK env) (hI : ProjInj env cx)
    (hS : StOK env 0 st) (hx : CxOK env cx st) {rs : List (List VExpr × VExpr × VExpr × VExpr)}
    (h : rs.all (uCheckRow cx st) = true) : NatOps.RowsOk env rs := fun r hr =>
  uDefEq_sound hM hI hS hx (List.all_eq_true.1 h r hr)

/-- What a unit's certification proof reads of the sweep: typings, the equation checks and the row checks. -/
structure UnitCx (cfg : Cfg) (st : SwSt) (env : VEnv) : Prop where
  closed : NatOps.Closed env
  le : ∀ {c T}, NatOps.constIs st.env c T = true → NatOps.constIs env c T = true
  cs : ∀ {U Γ c T}, NatOps.constIs st.env c T = true → T.instL [] = T → env.HasType U Γ (.const c []) T
  eq : ∀ {l r T}, uDefEq (st.cx cfg) (fresh st.ts).u NatOps.Γ2 l r T = true → env.IsDefEq 0 NatOps.Γ2 l r T
  rows : ∀ {rs : List (List VExpr × VExpr × VExpr × VExpr)}, rs.all (uCheckRow (st.cx cfg) (fresh st.ts).u) = true →
    NatOps.RowsOk env rs

/-- A unit's checks, split: the base typings, its own typings, its equations and its rows. -/
structure UnitOk (cfg : Cfg) (st : SwSt)
    (u : List (Name × VExpr) × List (VExpr × VExpr × VExpr) × List (List VExpr × VExpr × VExpr × VExpr)) : Prop where
  base : ∀ p ∈ baseConsts, NatOps.constIs st.env p.1 p.2 = true
  own : ∀ p ∈ u.1, NatOps.constIs st.env p.1 p.2 = true
  eqs : ∀ e ∈ u.2.1, uDefEq (st.cx cfg) (fresh st.ts).u NatOps.Γ2 e.1 e.2.1 e.2.2 = true
  rows : u.2.2.all (uCheckRow (st.cx cfg) (fresh st.ts).u) = true

/-- The units' holes, Gen's. -/
abbrev fuelOwn := unitOwn NatOps.fuelDivModHoles NatOps.fuelBitsHoles NatOps.fuelGcdHoles

theorem unitOk_of {cfg : Cfg} {st : SwSt} {f : NatOps.NumFam} (h : certFamU cfg st f = true) :
    f ≠ .lit ∧ UnitOk cfg st (fuelOwn f) := by
  simp only [certFamU, certEqnsU, Bool.and_eq_true, List.all_append, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hl, ⟨hb, ho⟩, he⟩, hr⟩ := h
  exact ⟨hl, hb, ho, he, List.all_eq_true.2 hr⟩

theorem UnitOk.natBase {cfg : Cfg} {st : SwSt} {env : VEnv} {u} (X : UnitCx cfg st env) (h : UnitOk cfg st u) :
    NatOps.Op.NatBase env :=
  ⟨X.cs (h.base (``Nat.zero, NatOps.natTy) (by simp [baseConsts])) rfl,
    X.cs (h.base (``Nat.succ, NatOps.natFn) (by simp [baseConsts])) rfl⟩

theorem UnitOk.natSort {cfg : Cfg} {st : SwSt} {env : VEnv} {u} (X : UnitCx cfg st env) (h : UnitOk cfg st u) :
    env.HasType 0 [] NatOps.natTy (.sort (.succ .zero)) :=
  X.cs (h.base (``Nat, .sort (.succ .zero)) (by simp [baseConsts])) rfl

section units
variable {cfg : Cfg} {st : SwSt} {env : VEnv} (X : UnitCx cfg st env)
include X

theorem certU_succ (_hN : ∀ g ∈ unitNeeds .succ, g.Facts env) (h : UnitOk cfg st (fuelOwn .succ)) :
    NatOps.NumFam.Facts env .succ :=
  h.natBase X

theorem certU_add (_hN : ∀ g ∈ unitNeeds .add, g.Facts env) (h : UnitOk cfg st (fuelOwn .add)) :
    NatOps.NumFam.Facts env .add := by
  have B := h.natBase X
  have tU : ∀ {U Γ} n, env.HasType U Γ (NatOps.unary n) NatOps.natTy := NatOps.unary_typed B.zero B.succ
  have e1 := X.eq (h.eqs (NatOps.natAdd (.bvar 1) NatOps.natZero, .bvar 1, NatOps.natTy) (by simp [unitOwn, NatOps.natEqns]))
  have e2 := X.eq (h.eqs (NatOps.natAdd (.bvar 1) (NatOps.natSucc (.bvar 0)),
    NatOps.natSucc (NatOps.natAdd (.bvar 1) (.bvar 0)), NatOps.natTy) (by simp [unitOwn, NatOps.natEqns]))
  refine ⟨B.zero, B.succ, X.cs (h.own (``Nat.add, NatOps.natFn2) (by simp [unitOwn])) rfl, ?_, ?_⟩ <;> intros
  · simpa [VEnv.HasType, NatOps.natAdd, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e1 _ 0
  · simpa [VEnv.HasType, NatOps.natAdd, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e2 _ _

theorem certU_mul (hN : ∀ g ∈ unitNeeds .mul, g.Facts env) (h : UnitOk cfg st (fuelOwn .mul)) :
    NatOps.NumFam.Facts env .mul := by
  have A : NatOps.Op.AddFacts env := hN .add (by decide)
  have tU : ∀ {U Γ} n, env.HasType U Γ (NatOps.unary n) NatOps.natTy := NatOps.unary_typed A.zero A.succ
  have e3 := X.eq (h.eqs (NatOps.natMul (.bvar 1) NatOps.natZero, NatOps.natZero, NatOps.natTy)
    (by simp [unitOwn, NatOps.natEqns]))
  have e4 := X.eq (h.eqs (NatOps.natMul (.bvar 1) (NatOps.natSucc (.bvar 0)),
    NatOps.natAdd (NatOps.natMul (.bvar 1) (.bvar 0)) (.bvar 1), NatOps.natTy) (by simp [unitOwn, NatOps.natEqns]))
  refine (?_ : NatOps.NatFacts env).toMul
  refine ⟨A.zero, A.succ, A.add, X.cs (h.own (``Nat.mul, NatOps.natFn2) (by simp [unitOwn])) rfl,
    A.add_zero, A.add_succ, ?_, ?_⟩ <;> intros
  · simpa [VEnv.HasType, NatOps.natAdd, NatOps.natMul, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e3 _ 0
  · simpa [VEnv.HasType, NatOps.natAdd, NatOps.natMul, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e4 _ _

theorem certU_pow (hN : ∀ g ∈ unitNeeds .pow, g.Facts env) (h : UnitOk cfg st (fuelOwn .pow)) :
    NatOps.NumFam.Facts env .pow := by
  have M : NatOps.Op.BinFacts env ``Nat.mul (· * ·) := hN .mul (by decide)
  have B := h.natBase X
  have tU : ∀ {U Γ} n, env.HasType U Γ (NatOps.unary n) NatOps.natTy := NatOps.unary_typed B.zero B.succ
  have e1 := X.eq (h.eqs (NatOps.natPow (.bvar 1) NatOps.natZero, NatOps.natSucc NatOps.natZero, NatOps.natTy)
    (by simp [unitOwn, NatOps.cmpEqns]))
  have e2 := X.eq (h.eqs (NatOps.natPow (.bvar 1) (NatOps.natSucc (.bvar 0)),
    NatOps.natMul (NatOps.natPow (.bvar 1) (.bvar 0)) (.bvar 1), NatOps.natTy) (by simp [unitOwn, NatOps.cmpEqns]))
  have p0 : ∀ {U Γ} a, env.IsDefEq U Γ (NatOps.natPow (NatOps.unary a) NatOps.natZero) (NatOps.unary 1) NatOps.natTy := by
    intros
    simpa [VEnv.HasType, NatOps.natMul, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natPow,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e1 _ 0
  have pS : ∀ {U Γ} a b, env.IsDefEq U Γ (NatOps.natPow (NatOps.unary a) (NatOps.natSucc (NatOps.unary b)))
      (NatOps.natMul (NatOps.natPow (NatOps.unary a) (NatOps.unary b)) (NatOps.unary a)) NatOps.natTy := by
    intros
    simpa [VEnv.HasType, NatOps.natMul, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natPow,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e2 _ _
  have powU : ∀ {U Γ} a b, env.IsDefEq U Γ (NatOps.natPow (NatOps.unary a) (NatOps.unary b))
      (NatOps.unary (a ^ b)) NatOps.natTy := by
    intro U Γ a b; induction b with
    | zero => exact p0 a
    | succ b ih => exact (pS a b).trans ((NatOps.NatFacts.app2 M.ty ih (tU a)).trans (M.eqn _ _))
  exact ⟨X.cs (h.own (``Nat.pow, NatOps.natFn2) (by simp [unitOwn])) rfl, fun a b => powU a b⟩

theorem certU_ble (_hN : ∀ g ∈ unitNeeds .ble, g.Facts env) (h : UnitOk cfg st (fuelOwn .ble)) :
    NatOps.NumFam.Facts env .ble := by
  have B := h.natBase X
  have tU : ∀ {U Γ} n, env.HasType U Γ (NatOps.unary n) NatOps.natTy := NatOps.unary_typed B.zero B.succ
  have e3 := X.eq (h.eqs (NatOps.natBle NatOps.natZero (.bvar 0), NatOps.boolV true, NatOps.boolTy)
    (by simp [unitOwn, NatOps.cmpEqns]))
  have e4 := X.eq (h.eqs (NatOps.natBle (NatOps.natSucc (.bvar 1)) NatOps.natZero, NatOps.boolV false, NatOps.boolTy)
    (by simp [unitOwn, NatOps.cmpEqns]))
  have e5 := X.eq (h.eqs (NatOps.natBle (NatOps.natSucc (.bvar 1)) (NatOps.natSucc (.bvar 0)),
    NatOps.natBle (.bvar 1) (.bvar 0), NatOps.boolTy) (by simp [unitOwn, NatOps.cmpEqns]))
  refine ⟨X.cs (h.own (``Nat.ble, NatOps.boolFn2) (by simp [unitOwn])) rfl, ?_, ?_, ?_⟩ <;> intros
  · simpa [VEnv.HasType, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natBle, NatOps.boolTy, NatOps.boolV,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e3 0 _
  · simpa [VEnv.HasType, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natBle, NatOps.boolTy, NatOps.boolV,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e4 _ 0
  · simpa [VEnv.HasType, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natBle, NatOps.boolTy, NatOps.boolV,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e5 _ _

theorem certU_beq (_hN : ∀ g ∈ unitNeeds .beq, g.Facts env) (h : UnitOk cfg st (fuelOwn .beq)) :
    NatOps.NumFam.Facts env .beq := by
  have B := h.natBase X
  have tU : ∀ {U Γ} n, env.HasType U Γ (NatOps.unary n) NatOps.natTy := NatOps.unary_typed B.zero B.succ
  have e6 := X.eq (h.eqs (NatOps.natBeq NatOps.natZero NatOps.natZero, NatOps.boolV true, NatOps.boolTy)
    (by simp [unitOwn, NatOps.cmpEqns]))
  have e7 := X.eq (h.eqs (NatOps.natBeq NatOps.natZero (NatOps.natSucc (.bvar 0)), NatOps.boolV false, NatOps.boolTy)
    (by simp [unitOwn, NatOps.cmpEqns]))
  have e8 := X.eq (h.eqs (NatOps.natBeq (NatOps.natSucc (.bvar 1)) NatOps.natZero, NatOps.boolV false, NatOps.boolTy)
    (by simp [unitOwn, NatOps.cmpEqns]))
  have e9 := X.eq (h.eqs (NatOps.natBeq (NatOps.natSucc (.bvar 1)) (NatOps.natSucc (.bvar 0)),
    NatOps.natBeq (.bvar 1) (.bvar 0), NatOps.boolTy) (by simp [unitOwn, NatOps.cmpEqns]))
  refine ⟨B.zero, B.succ, X.cs (h.own (``Nat.beq, NatOps.boolFn2) (by simp [unitOwn])) rfl, ?_, ?_, ?_, ?_⟩ <;> intros
  · simpa [VEnv.HasType, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natBeq, NatOps.boolTy, NatOps.boolV,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e6 0 0
  · simpa [VEnv.HasType, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natBeq, NatOps.boolTy, NatOps.boolV,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e7 0 _
  · simpa [VEnv.HasType, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natBeq, NatOps.boolTy, NatOps.boolV,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e8 _ 0
  · simpa [VEnv.HasType, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.natBeq, NatOps.boolTy, NatOps.boolV,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e9 _ _

theorem certU_sub (_hN : ∀ g ∈ unitNeeds .sub, g.Facts env) (h : UnitOk cfg st (fuelOwn .sub)) :
    NatOps.NumFam.Facts env .sub := by
  have B := h.natBase X
  have tU : ∀ {U Γ} n, env.HasType U Γ (NatOps.unary n) NatOps.natTy := NatOps.unary_typed B.zero B.succ
  have e1 := X.eq (h.eqs (NatOps.natPred NatOps.natZero, NatOps.natZero, NatOps.natTy) (by simp [unitOwn, NatOps.subEqns]))
  have e2 := X.eq (h.eqs (NatOps.natPred (NatOps.natSucc (.bvar 1)), .bvar 1, NatOps.natTy)
    (by simp [unitOwn, NatOps.subEqns]))
  have e3 := X.eq (h.eqs (NatOps.natSub (.bvar 1) NatOps.natZero, .bvar 1, NatOps.natTy) (by simp [unitOwn, NatOps.subEqns]))
  have e4 := X.eq (h.eqs (NatOps.natSub (.bvar 1) (NatOps.natSucc (.bvar 0)),
    NatOps.natPred (NatOps.natSub (.bvar 1) (.bvar 0)), NatOps.natTy) (by simp [unitOwn, NatOps.subEqns]))
  refine ⟨X.cs (h.own (``Nat.pred, NatOps.natFn) (by simp [unitOwn])) rfl,
    X.cs (h.own (``Nat.sub, NatOps.natFn2) (by simp [unitOwn])) rfl, ?_, ?_, ?_, ?_⟩ <;> intros
  · simpa [VEnv.HasType, NatOps.natPred, NatOps.natSub, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e1 0 0
  · simpa [VEnv.HasType, NatOps.natPred, NatOps.natSub, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e2 _ 0
  · simpa [VEnv.HasType, NatOps.natPred, NatOps.natSub, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e3 _ 0
  · simpa [VEnv.HasType, NatOps.natPred, NatOps.natSub, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
      NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
      using NatOps.citeO X.closed tU e4 _ _

theorem certU_div (hN : ∀ g ∈ unitNeeds .div, g.Facts env) (h : UnitOk cfg st (fuelOwn .div)) :
    NatOps.NumFam.Facts env .div := by
  have G : NatOps.Op.BleFacts env := hN .ble (by decide)
  have S : NatOps.NatFactsSub env := hN .sub (by decide)
  have R := h.rows
  simp only [fuelOwn, unitOwn, List.all_append, Bool.and_eq_true] at R
  exact NatOps.divFacts_of_rows X.closed (h.natBase X) G S
    (X.cs (h.own (``Nat.div, NatOps.natFn2) (by simp [unitOwn])) rfl) (h.natSort X)
    (X.cs (h.own (``Bool, .sort (.succ .zero)) (by simp [unitOwn])) rfl) (X.rows R.1) (X.rows R.2)

theorem certU_mod (hN : ∀ g ∈ unitNeeds .mod, g.Facts env) (h : UnitOk cfg st (fuelOwn .mod)) :
    NatOps.NumFam.Facts env .mod := by
  have G : NatOps.Op.BleFacts env := hN .ble (by decide)
  have S : NatOps.NatFactsSub env := hN .sub (by decide)
  have R := h.rows
  simp only [fuelOwn, unitOwn, List.all_append, Bool.and_eq_true] at R
  exact NatOps.modFacts_of_rows X.closed (h.natBase X) G S
    (X.cs (h.own (``Nat.mod, NatOps.natFn2) (by simp [unitOwn])) rfl) (h.natSort X)
    (X.cs (h.own (``Bool, .sort (.succ .zero)) (by simp [unitOwn])) rfl) (X.rows R.1.1) (X.rows R.1.2) (X.rows R.2)

theorem certU_shl (hN : ∀ g ∈ unitNeeds .shl, g.Facts env) (h : UnitOk cfg st (fuelOwn .shl)) :
    NatOps.NumFam.Facts env .shl := by
  have M : NatOps.Op.BinFacts env ``Nat.mul (· * ·) := hN .mul (by decide)
  have B := h.natBase X
  have tU : ∀ {U Γ} n, env.HasType U Γ (NatOps.unary n) NatOps.natTy := NatOps.unary_typed B.zero B.succ
  have hl' : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.shiftLeft []) NatOps.natFn2 :=
    X.cs (h.own (``Nat.shiftLeft, NatOps.natFn2) (by simp [unitOwn])) rfl
  have e1 := X.eq (h.eqs (NatOps.app2 ``Nat.shiftLeft (.bvar 1) NatOps.natZero, .bvar 1, NatOps.natTy)
    (by simp [unitOwn, NatOps.shiftEqns]))
  have e2 := X.eq (h.eqs (NatOps.app2 ``Nat.shiftLeft (.bvar 1) (NatOps.natSucc (.bvar 0)),
    NatOps.app2 ``Nat.shiftLeft (NatOps.natMul (NatOps.unary 2) (.bvar 1)) (.bvar 0), NatOps.natTy)
    (by simp [unitOwn, NatOps.shiftEqns]))
  have shlU : ∀ {U Γ} b a, env.IsDefEq U Γ (NatOps.app2 ``Nat.shiftLeft (NatOps.unary a) (NatOps.unary b))
      (NatOps.unary (a <<< b)) NatOps.natTy := by
    intro U Γ b; induction b with
    | zero => intro a; simpa [NatOps.app2, NatOps.natMul, NatOps.natSucc, NatOps.natZero, NatOps.natTy,
        NatOps.unary, VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
        using NatOps.citeO X.closed tU e1 a 0
    | succ b ih =>
      intro a
      have E : env.IsDefEq U Γ (NatOps.app2 ``Nat.shiftLeft (NatOps.unary a) (NatOps.unary (b + 1)))
          (NatOps.app2 ``Nat.shiftLeft (NatOps.natMul (NatOps.unary 2) (NatOps.unary a)) (NatOps.unary b)) NatOps.natTy := by
        simpa [NatOps.app2, NatOps.natMul, NatOps.natSucc, NatOps.natZero, NatOps.natTy, NatOps.unary,
          VExpr.inst, VExpr.instL, VExpr.instVar, NatOps.unary_liftN, NatOps.unary_inst1, NatOps.Γ2]
          using NatOps.citeO X.closed tU e2 a b
      have C : env.IsDefEq U Γ (NatOps.app2 ``Nat.shiftLeft (NatOps.natMul (NatOps.unary 2) (NatOps.unary a)) (NatOps.unary b))
          (NatOps.app2 ``Nat.shiftLeft (NatOps.unary (2 * a)) (NatOps.unary b)) NatOps.natTy :=
        NatOps.NatFacts.app2 hl' (M.eqn 2 a) (tU b)
      simpa [Nat.shiftLeft_succ_inside] using E.trans (C.trans (ih (2 * a)))
  exact ⟨hl', fun a b => shlU b a⟩

theorem certU_shr (hN : ∀ g ∈ unitNeeds .shr, g.Facts env) (h : UnitOk cfg st (fuelOwn .shr)) :
    NatOps.NumFam.Facts env .shr := by
  have D : NatOps.Op.DivFacts env := hN .div (by decide)
  have e3 := X.eq (h.eqs (NatOps.app2 ``Nat.shiftRight (.bvar 1) NatOps.natZero, .bvar 1, NatOps.natTy)
    (by simp [unitOwn, NatOps.shiftEqns]))
  have e4 := X.eq (h.eqs (NatOps.app2 ``Nat.shiftRight (.bvar 1) (NatOps.natSucc (.bvar 0)),
    NatOps.app2 ``Nat.div (NatOps.app2 ``Nat.shiftRight (.bvar 1) (.bvar 0)) (NatOps.unary 2), NatOps.natTy)
    (by simp [unitOwn, NatOps.shiftEqns]))
  exact NatOps.shrFacts_of_eqns X.closed (h.natBase X) D
    (X.le (h.own (``Nat.shiftRight, NatOps.natFn2) (by simp [unitOwn]))) e3 e4

omit X in
theorem bitsU (X : UnitCx cfg st env) {op : Name} {g : VExpr} {gf : Bool → Bool → Bool}
    (A : NatOps.Op.AddFacts env) (G : NatOps.Op.BeqFacts env) (Dv : NatOps.Op.DivFacts env)
    (M : NatOps.Op.ModFacts env)
    (hR : (NatOps.fuelBitsHoles.allRows ++ NatOps.BitsHoles.opRows op g gf).all
      (uCheckRow (st.cx cfg) (fresh st.ts).u) = true)
    (hT : ∀ {U Γ}, env.HasType U Γ (.const op []) NatOps.natFn2) :
    NatOps.Op.BinFacts env op (Nat.bitwise gf) := by
  simp only [List.all_append, Bool.and_eq_true] at hR
  have B := @NatOps.BitsHoles.bitsOpU env X.closed A G Dv M NatOps.fuelBitsHoles (X.rows hR.1)
  have hL : ∀ a b, (NatOps.app2 op (NatOps.unary a) (NatOps.unary b)).instL [] =
      NatOps.app2 op (NatOps.unary a) (NatOps.unary b) := by
    simp [NatOps.app2, VExpr.instL, NatOps.unary_instL]
  exact ⟨hT, fun a b => NatOps.lift0 X.closed (hL a b) (NatOps.unary_instL _ _) (B (X.rows hR.2) a b)⟩

set_option maxRecDepth 20000 in
theorem certU_land (hN : ∀ g ∈ unitNeeds .land, g.Facts env) (h : UnitOk cfg st (fuelOwn .land)) :
    NatOps.NumFam.Facts env .land :=
  have D := bitsU X (hN .add (by decide)) (hN .beq (by decide)) (hN .div (by decide)) (hN .mod (by decide)) h.rows
    (X.cs (h.own (``Nat.land, NatOps.natFn2) (by simp [unitOwn])) rfl)
  ⟨D.ty, D.eqn⟩

set_option maxRecDepth 20000 in
theorem certU_lor (hN : ∀ g ∈ unitNeeds .lor, g.Facts env) (h : UnitOk cfg st (fuelOwn .lor)) :
    NatOps.NumFam.Facts env .lor :=
  have D := bitsU X (hN .add (by decide)) (hN .beq (by decide)) (hN .div (by decide)) (hN .mod (by decide)) h.rows
    (X.cs (h.own (``Nat.lor, NatOps.natFn2) (by simp [unitOwn])) rfl)
  ⟨D.ty, D.eqn⟩

set_option maxRecDepth 20000 in
theorem certU_xor (hN : ∀ g ∈ unitNeeds .xor, g.Facts env) (h : UnitOk cfg st (fuelOwn .xor)) :
    NatOps.NumFam.Facts env .xor :=
  have D := bitsU X (hN .add (by decide)) (hN .beq (by decide)) (hN .div (by decide)) (hN .mod (by decide)) h.rows
    (X.cs (h.own (``Nat.xor, NatOps.natFn2) (by simp [unitOwn])) rfl)
  ⟨D.ty, D.eqn⟩

theorem certU_gcd (hN : ∀ g ∈ unitNeeds .gcd, g.Facts env) (h : UnitOk cfg st (fuelOwn .gcd)) :
    NatOps.NumFam.Facts env .gcd := by
  have G : NatOps.Op.BeqFacts env := hN .beq (by decide)
  have M : NatOps.Op.ModFacts env := hN .mod (by decide)
  have R : NatOps.fuelGcdHoles.allRows.all (uCheckRow (st.cx cfg) (fresh st.ts).u) = true := h.rows
  have hL : ∀ a b, (NatOps.app2 ``Nat.gcd (NatOps.unary a) (NatOps.unary b)).instL [] =
      NatOps.app2 ``Nat.gcd (NatOps.unary a) (NatOps.unary b) := by
    simp [NatOps.app2, VExpr.instL, NatOps.unary_instL]
  exact ⟨X.cs (h.own (``Nat.gcd, NatOps.natFn2) (by simp [unitOwn])) rfl,
    fun a b => NatOps.lift0 X.closed (hL a b) (NatOps.unary_instL _ _)
      (NatOps.GcdHoles.gcdU X.closed (h.natBase X) G M (X.rows R) a b)⟩

end units

theorem certFamU_sound {cfg : Cfg} {st : SwSt} {env : VEnv} (hinv : SwInv cfg st env)
    (hM : MetaK env) (hI : ProjInj env (st.cx cfg)) (hC : NatOps.Closed env)
    {f : NatOps.NumFam} (hN : ∀ g ∈ unitNeeds f, g.Facts env) (hc : certFamU cfg st f = true) :
    f.Facts env := by
  have hS0 : StOK env 0 (fresh st.ts).u := hinv.su.fresh env 0
  have hx0 : CxOK env (st.cx cfg) (fresh st.ts).u := hinv.cx.pre ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have X : UnitCx cfg st env :=
    ⟨hC, fun h => constIs_of_envLE hinv.le h,
      fun h hT => NatOps.constIs_sound (constIs_of_envLE hinv.le h) hT,
      fun h => uDefEq_sound hM hI hS0 hx0 h, fun h => rowsOk_of_uCheck hM hI hS0 hx0 h⟩
  obtain ⟨hl, h⟩ := unitOk_of hc
  cases f with
  | succ => exact certU_succ X hN h
  | add => exact certU_add X hN h
  | mul => exact certU_mul X hN h
  | pow => exact certU_pow X hN h
  | ble => exact certU_ble X hN h
  | beq => exact certU_beq X hN h
  | sub => exact certU_sub X hN h
  | div => exact certU_div X hN h
  | mod => exact certU_mod X hN h
  | shl => exact certU_shl X hN h
  | shr => exact certU_shr X hN h
  | land => exact certU_land X hN h
  | lor => exact certU_lor X hN h
  | xor => exact certU_xor X hN h
  | gcd => exact certU_gcd X hN h
  | lit => exact (hl rfl).elim

theorem addFamU_sound {cfg : Cfg} {st : SwSt} {env : VEnv} {nm : Name} (hinv : SwInv cfg st env)
    (hM : MetaK env) (hI : ProjInj env (st.cx cfg)) (hC : NatOps.Closed env)
    {fams : List NatOps.NumFam} {f : NatOps.NumFam} (H : ∀ g ∈ fams, g.Facts env) :
    ∀ g ∈ addFamU cfg st nm fams f, g.Facts env := by
  unfold addFamU; split
  · rename_i h; simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨-, -⟩, hf⟩, hc⟩ := h
    have hN : ∀ g ∈ unitNeeds f, g.Facts env := fun g hg => H g (by simpa using List.all_eq_true.1 hf g hg)
    intro g hg; rcases List.mem_cons.mp hg with rfl | hg
    · exact certFamU_sound hinv hM hI hC hN hc
    · exact H g hg
  · exact H

theorem certNow_facts {cfg : Cfg} {st : SwSt} {env : VEnv} {nm : Name} (hinv : SwInv cfg st env)
    (hM : MetaK env) (hI : ProjInj env (st.cx cfg)) (hC : NatOps.Closed env) :
    ∀ f ∈ certNow cfg st nm, f.Facts env := by
  unfold certNow
  have go : ∀ (l : List NatOps.NumFam) (fs : List NatOps.NumFam),
      (∀ g ∈ fs, g.Facts env) → ∀ g ∈ l.foldl (addFamU cfg st nm) fs, g.Facts env := by
    intro l; induction l with
    | nil => intro fs H; exact H
    | cons f l ih => intro fs H; exact ih _ (addFamU_sound hinv hM hI hC H)
  exact go NatOps.NumFam.all st.fams hinv.famsOK

theorem SwInv.setFams {cfg : Cfg} {st : SwSt} {env : VEnv} (h : SwInv cfg st env) {fs : List NatOps.NumFam}
    (hf : ∀ f ∈ fs, f.Facts env) :
    SwInv cfg { st with fams := fs } env :=
  { h with
    cx :=
      { h.cx with
        fams := fun f hf' => by
          have hf'' : f ∈ (if st.natIn then NatOps.NumFam.lit :: fs else fs) := hf'
          split at hf''
          · rename_i hn
            rcases List.mem_cons.mp hf'' with rfl | hm
            · exact fun {U Γ} n => h.cx.fams NatOps.NumFam.lit (by show _ ∈ st.famL; unfold SwSt.famL; simp [hn]) n
            · exact hf f hm
          · exact hf f hf'' }
    famsOK := hf }

theorem valueCommit_inv {cfg : Cfg} {st : SwSt} {e : KDecl} {nm : Name} {lps : List Name} {ts3 : TSt} {tyI' : Nat}
    {vI : Option Nat} {env2 : VEnv} (h : SwInv cfg (valueTables cfg st e nm lps ts3 tyI' vI) env2)
    (hM : MetaK env2) (hI : ProjInj env2 ((valueTables cfg st e nm lps ts3 tyI' vI).cx cfg))
    (hC : NatOps.Closed env2) : SwInv cfg (valueCommit cfg st e nm lps ts3 tyI' vI) env2 := by
  unfold valueCommit
  exact h.setFams (certNow_facts h hM hI hC)

theorem closed_addValue {env env' : VEnv} {ci : VDefVal} {dq : Option VDefEq} (hC : NatOps.Closed env)
    (hadd : env.addConst ci.name ci.toVConstant = some env') (ht : ci.type.ClosedN) (hv : ci.value.ClosedN)
    (hdq : ∀ d, dq = some d → d = ci.toDefEq) : NatOps.Closed (addDq env' dq) := by
  obtain ⟨hfresh, hcne, hnm⟩ := addConst_cases hadd
  have hdefs : env'.defeqs = env.defeqs := by
    unfold VEnv.addConst at hadd
    split at hadd
    · cases hadd
    · cases hadd; rfl
  refine ⟨fun {n c} h => ?_, fun {df} h => ?_⟩
  · rw [addDq_constants] at h
    by_cases hn : ci.name = n
    · subst hn
      rw [hnm] at h
      cases h
      exact ⟨.zero, ht, trivial⟩
    · rw [hcne n (Ne.symm hn)] at h
      exact hC.1 h
  · rw [addDq_defeqs, hdefs] at h
    rcases h with h | h
    · have hd : df = ci.toDefEq := hdq df (Option.mem_toList.mp h)
      subst hd
      exact ⟨⟨trivial, ht⟩, hv, ht⟩
    · exact hC.2 h


theorem valueRow_sound {cfg : Cfg} {st : SwSt} {env : VEnv} {E : List KDecl} {rec : List RBlock} {e : KDecl} {spP : SpS}
    {nm : Name} {lps : List Name} {tyS valS : Nat} {ty val : Expr}
    (hinv : SwInv cfg st env) (hM : MetaK env) (hI : ProjInj env (st.cx cfg))
    (hlook : st.ix.look = defValOf E) (hkv : st.ix.kv = recViewG (coreAt cfg.base) E rec) (hrs : st.rs = rec)
    (hN : st.natIn = true → NatRec rec) (hsp : spP.Inv E) (hv : valTV e.decl = some (ty, val))
    (hsrc : st.ts.src.tm tyS = ty ∧ st.ts.src.tm valS = val) (hts : tyS < st.ts.src.size) (hvs : valS < st.ts.src.size)
    (hsb : cfg.srcBase ≤ st.ts.src.size) (hLk : LookClosed (defValOf E))
    (hrow : (valueRow cfg st e spP nm lps tyS valS).1 = true) :
    ∃ ci : VDefVal, DefImage (defValOf E) (recViewG (coreAt cfg.base) E rec) env rec nm lps ty val ci ∧
      ValWF cfg.axs e.decl nm ty val env ci ∧
      stagesK E e.decl = true ∧ IsLitNameG nm = false ∧ isLitVB nm = false ∧
      ∃ env', env.addConst ci.name ci.toVConstant = some env' ∧
        ∃ (ts3 : TSt) (rs' : Array Nat),
          (∀ (dq : Option VDefEq), (match e.decl with | .defnDecl _ => dq = some ci.toDefEq | _ => True) →
            MetaK (addDq env' dq) →
            ProjInj (addDq env' dq) ((valueTables cfg st e nm lps ts3 rs'[0]!
              (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)).cx cfg) →
            SwInv cfg (valueRow cfg st e spP nm lps tyS valS).2.1 (addDq env' dq)) ∧
          (valueRow cfg st e spP nm lps tyS valS).2.1 =
            valueCommit cfg st e nm lps ts3 rs'[0]! (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none) ∧
          StPre st.ts.u (valueRow cfg st e spP nm lps tyS valS).2.1.ts.u ∧
          (valueRow cfg st e spP nm lps tyS valS).2.1.ts.src = ts3.src ∧
          (∃ S2, SStore.Ext st.ts.src S2 ∧ SStore.Ext ts3.src S2 ∧ ts3.src.size = cfg.srcBase) := by
  obtain ⟨ci, himg, hwf, hstg, hnG, hnV, env', hadd, ts3, rs', ⟨hinv', hpre3, hsrc3, hS23⟩, hcm⟩ :=
    valueRow_pass hinv hM hI hlook hkv hrs hN hsp hv hsrc hts hvs hsb hLk hrow
  refine ⟨ci, himg, hwf, hstg, hnG, hnV, env', hadd, ts3, rs', ?_, hcm, by rw [hcm]; exact hpre3, by rw [hcm]; exact hsrc3, hS23⟩
  intro dq hdq hM2 hI2
  rw [hcm]
  have hInv2 : SwInv cfg (valueTables cfg st e nm lps ts3 rs'[0]!
      (match e.decl with | .defnDecl _ => some rs'[1]! | _ => none)) (addDq env' dq) := by
    cases hdecl : e.decl <;> simp only [hdecl, Option.map_some, Option.map_none] at hinv' hdq ⊢
    · exact SwInv.addDq hinv' dq
    · subst hdq; exact hinv'
    · exact SwInv.addDq hinv' dq
    · exact SwInv.addDq hinv' dq
    · exact SwInv.addDq hinv' dq
    · exact SwInv.addDq hinv' dq
    · exact SwInv.addDq hinv' dq
  exact valueCommit_inv hInv2 hM2 hI2 hM2.ordered.closed

end Sgcheck.U.Sweep
