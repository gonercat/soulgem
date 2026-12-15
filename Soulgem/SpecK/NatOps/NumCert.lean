import Soulgem.SpecK.NatOps.Split
/-!
# Certifying the numeral facts

`certifyNat` establishes `NatFacts` for an environment: it reads the types of `Nat`, `Nat.zero`,
`Nat.succ`, `Nat.add` and `Nat.mul`, and checks four equations open in `Γ2 = [Nat, Nat]` (`a` is
`bvar 1`, `b` is `bvar 0`) with the verified `checkEq`, through certificates the untrusted search
proposes: `add a zero ≡ a`, `add a (succ b) ≡ succ (add a b)`, `mul a zero ≡ zero`,
`mul a (succ b) ≡ add (mul a b) a`. The comparison and subtraction families work the same way.

The soundness proofs cite an equation at numerals by two substitutions under closedness (`instNC`)
and one weakening (`weak0C`): no λ, no β, no hand-written typing (`citeO`). Nothing is assumed
about which definitions the operations are: they are whatever satisfies the equations.
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr VEnv

def natFn : VExpr := .forallE natTy natTy
def natFn2 : VExpr := .forallE natTy natFn
def boolFn : VExpr := .forallE natTy boolTy
def boolFn2 : VExpr := .forallE natTy boolFn

/-- The context the equations are open in: `a` is `bvar 1`, `b` is `bvar 0` (an equation may use one). -/
def Γ2 : List VExpr := [natTy, natTy]

/-- The four arithmetic equations, as `(lhs, rhs, type)` open in `Γ2`. -/
def natEqns : List (VExpr × VExpr × VExpr) :=
  [(natAdd (.bvar 1) natZero, .bvar 1, natTy),
   (natAdd (.bvar 1) (natSucc (.bvar 0)), natSucc (natAdd (.bvar 1) (.bvar 0)), natTy),
   (natMul (.bvar 1) natZero, natZero, natTy),
   (natMul (.bvar 1) (natSucc (.bvar 0)), natAdd (natMul (.bvar 1) (.bvar 0)) (.bvar 1), natTy)]

def constIs (env : VEnv) (c : Name) (T : VExpr) : Bool :=
  match env.constants c with
  | some ci => ci.uvars == 0 && ci.type == T
  | none => false

variable (env : VEnv) (cv : Conv) in
/-- Check the constants' types and every equation of a family in `Γ2`, with native steps off. -/
def certifyEqns (consts : List (Name × VExpr)) (eqns : List (VExpr × VExpr × VExpr)) : Bool :=
  consts.all (fun (c, T) => constIs env c T) && eqns.all fun (l, r, T) => chainOk env cv Γ2 l r T

variable (env : VEnv) (cv : Conv) in
def certifyNat : Bool := certifyEqns env cv
  [(``Nat, .sort (.succ .zero)), (``Nat.zero, natTy), (``Nat.succ, natFn), (``Nat.add, natFn2),
   (``Nat.mul, natFn2)] natEqns

variable {env : VEnv} {U : Nat} {Γ : List VExpr}

theorem constIs_sound {c : Name} {T : VExpr} (h : constIs env c T = true) (hT : T.instL [] = T) :
    env.HasType U Γ (.const c []) T := by
  unfold constIs at h; split at h
  · rename_i ci hci
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hu, rfl⟩ := h
    exact hT ▸ .constDF hci nofun nofun hu.symm .nil
  · cases h

theorem unary_liftN {n k : Nat} : (unary n).liftN k = unary n := (unary_closed n).liftN_eq (Nat.zero_le _)
theorem unary_inst1 {n k : Nat} {e : VExpr} : (unary n).inst e k = unary n :=
  (unary_closed n).instN_eq (Nat.zero_le _)

/-- The unfolding set every certification proof normalises with (one list, one place). -/
macro "num_simpa " t:term : tactic => `(tactic| simpa [VEnv.HasType, natAdd, natMul, natSucc, natZero,
  natTy, natPred, natSub, natPow, natBle, natBeq, boolTy, boolFn, boolFn2, boolV, unary, VExpr.inst,
  VExpr.instL, instVar, unary_liftN, unary_inst1, Γ2] using $t)

/-- An equation the checker accepted at `U = 0`, open in any telescope `Δ` (M2a-divmod MD-8). -/
theorem certEq_sound {cv : Conv} (hcv : cv.Sound env) {Δ : List VExpr} {l r T : VExpr} {c : Cert} {n w : Nat}
    (h : (((checkEq env 0 cv n Δ l r c).run' { work := w }).toOption == some T) = true) :
    env.IsDefEq 0 Δ l r T :=
  Ok.run_empty ((conv_sound hcv n).2 Δ l r c) (ok_of_toOption (beq_iff_eq.mp h))

/-- A telescope written outermost first, its outermost binder instantiated by `a`: the context
`instNC` leaves. -/
def Ctx.instOut (a : VExpr) : List VExpr → List VExpr
  | [] => []
  | B :: Δ => B.inst a Δ.length :: Ctx.instOut a Δ

theorem Ctx.instOut_length (a : VExpr) : ∀ Δ, (Ctx.instOut a Δ).length = Δ.length
  | [] => rfl
  | _ :: Δ => congrArg (· + 1) (Ctx.instOut_length a Δ)

/-- The `W` argument of `instNC` for the outermost binder (MD-3). -/
theorem Ctx.instOut_W (a A : VExpr) : ∀ Δ, Ctx.InstN [] a A Δ.length (Δ ++ [A]) (Ctx.instOut a Δ)
  | [] => .zero
  | _ :: Δ => .succ (Ctx.instOut_W a A Δ)

/-- Closed arguments for a telescope `D` (outermost first), each typed in `[]` at its binder's type
with the outer arguments substituted; `R` is what is left free (citeN's partial form). -/
inductive Args (env : VEnv) (U : Nat) : List VExpr → List VExpr → List VExpr → Prop where
  | nil {D : List VExpr} : Args env U D [] D
  | cons {D as R : List VExpr} {a A : VExpr} : env.HasType U [] a A →
    Args env U (Ctx.instOut a D.reverse).reverse as R → Args env U (A :: D) (a :: as) R

/-- The arguments substituted outermost first; `n` is the telescope's current length. -/
def instArgs : List VExpr → Nat → VExpr → VExpr
  | [], _, e => e
  | a :: as, n, e => instArgs as (n - 1) (e.inst a (n - 1))

/-- `citeN`: an equation open in `D` at closed arguments, in the telescope they leave free. -/
theorem citeN (hc : Closed env) {D as R : List VExpr} (hA : Args env U D as R) {l r T : VExpr}
    (H : env.IsDefEq U D.reverse l r T) :
    env.IsDefEq U R.reverse (instArgs as D.length l) (instArgs as D.length r) (instArgs as D.length T) := by
  induction hA generalizing l r T with
  | nil => exact H
  | @cons D as R a A ha _ ih =>
    simp only [List.reverse_cons] at H
    have H1 := IsDefEq.instNC hc ha (by simpa using Ctx.instOut_W a A D.reverse) H
    have := ih (by simpa using H1)
    simpa [instArgs, Ctx.instOut_length] using this

/-- An equation of `Γ2` at numerals `a` and `b`, in any context: two substitutions under
closedness and one weakening. -/
theorem citeO (hc : Closed env) (hu : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy) {l r : VExpr} {c : Name}
    (H : env.IsDefEq 0 Γ2 l r (.const c [])) (a b : Nat) :
    env.IsDefEq U Γ ((l.instL []).inst (unary b) |>.inst (unary a))
      ((r.instL []).inst (unary b) |>.inst (unary a)) (.const c []) := by
  have H := H.instL (U' := U) (ls := []) nofun
  simp only [Γ2, natTy, List.map, VExpr.instL, VLevel.inst] at H
  have H1 := IsDefEq.instNC hc (hu (Γ := [natTy]) b) .zero H
  have H2 := IsDefEq.instNC hc (hu (Γ := []) a) .zero (by simpa [VExpr.inst] using H1)
  exact IsDefEq.weak0C hc (by simpa [VExpr.inst] using H2)

theorem certifyNat_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env)
    (h : certifyNat env cv = true) : NatFacts env := by
  simp only [certifyNat, certifyEqns, natEqns, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨hN, hz, hs, ha, hm⟩, e1, e2, e3, e4⟩ := h
  have hcv' : ({ cv with fams := [] } : Conv).Sound env := ⟨hcv.1, (fun _ h => nomatch h), hcv.2.2⟩
  have tZ : ∀ {U Γ}, env.HasType U Γ natZero natTy := constIs_sound hz rfl
  have tS : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.succ []) natFn := constIs_sound hs rfl
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed tZ tS
  refine ⟨tZ, tS, constIs_sound ha rfl, constIs_sound hm rfl, ?_, ?_, ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU (chainOk_sound hcv' e1) _ 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e2) _ _
  · num_simpa citeO hc tU (chainOk_sound hcv' e3) _ 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e4) _ _

/-- The comparison and power equations (Prelude), open in `Γ2`: `pow a 0 = 1`,
`pow a (succ b) = mul (pow a b) a`, `ble 0 b = true`, `ble (succ a) 0 = false`,
`ble (succ a) (succ b) = ble a b`, and `beq`'s four cases. -/
def cmpEqns : List (VExpr × VExpr × VExpr) :=
  [(natPow (.bvar 1) natZero, natSucc natZero, natTy),
   (natPow (.bvar 1) (natSucc (.bvar 0)), natMul (natPow (.bvar 1) (.bvar 0)) (.bvar 1), natTy),
   (natBle natZero (.bvar 0), boolV true, boolTy),
   (natBle (natSucc (.bvar 1)) natZero, boolV false, boolTy),
   (natBle (natSucc (.bvar 1)) (natSucc (.bvar 0)), natBle (.bvar 1) (.bvar 0), boolTy),
   (natBeq natZero natZero, boolV true, boolTy),
   (natBeq natZero (natSucc (.bvar 0)), boolV false, boolTy),
   (natBeq (natSucc (.bvar 1)) natZero, boolV false, boolTy),
   (natBeq (natSucc (.bvar 1)) (natSucc (.bvar 0)), natBeq (.bvar 1) (.bvar 0), boolTy)]

variable (env : VEnv) (cv : Conv) in
def certifyCmp : Bool := certifyEqns env cv
  [(``Nat, .sort (.succ .zero)), (``Bool.true, boolTy), (``Bool.false, boolTy), (``Nat.pow, natFn2),
   (``Nat.ble, boolFn2), (``Nat.beq, boolFn2)] cmpEqns

theorem certifyCmp_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : NatFacts env)
    (h : certifyCmp env cv = true) : NatFacts2 env := by
  simp only [certifyCmp, certifyEqns, cmpEqns, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨-, -, -, hp, hle, heq⟩, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h
  have hcv' : ({ cv with fams := [] } : Conv).Sound env := ⟨hcv.1, (fun _ h => nomatch h), hcv.2.2⟩
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  refine ⟨constIs_sound hp rfl, constIs_sound hle rfl, constIs_sound heq rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU (chainOk_sound hcv' e1) _ 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e2) _ _
  · num_simpa citeO hc tU (chainOk_sound hcv' e3) 0 _
  · num_simpa citeO hc tU (chainOk_sound hcv' e4) _ 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e5) _ _
  · num_simpa citeO hc tU (chainOk_sound hcv' e6) 0 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e7) 0 _
  · num_simpa citeO hc tU (chainOk_sound hcv' e8) _ 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e9) _ _

/-- The predecessor and subtraction equations (Prelude), open in `Γ2`: `pred 0 = 0`,
`pred (succ a) = a`, `sub a 0 = a`, `sub a (succ b) = pred (sub a b)`. -/
def subEqns : List (VExpr × VExpr × VExpr) :=
  [(natPred natZero, natZero, natTy),
   (natPred (natSucc (.bvar 1)), .bvar 1, natTy),
   (natSub (.bvar 1) natZero, .bvar 1, natTy),
   (natSub (.bvar 1) (natSucc (.bvar 0)), natPred (natSub (.bvar 1) (.bvar 0)), natTy)]

variable (env : VEnv) (cv : Conv) in
def certifySub : Bool := certifyEqns env cv
  [(``Nat, .sort (.succ .zero)), (``Nat.pred, natFn), (``Nat.sub, natFn2)] subEqns

theorem certifySub_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : NatFacts env)
    (h : certifySub env cv = true) : NatFactsSub env := by
  simp only [certifySub, certifyEqns, subEqns, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨-, hpr, hsu⟩, e1, e2, e3, e4⟩ := h
  have hcv' : ({ cv with fams := [] } : Conv).Sound env := ⟨hcv.1, (fun _ h => nomatch h), hcv.2.2⟩
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  refine ⟨constIs_sound hpr rfl, constIs_sound hsu rfl, ?_, ?_, ?_, ?_⟩ <;> intros
  · num_simpa citeO hc tU (chainOk_sound hcv' e1) 0 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e2) _ 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e3) _ 0
  · num_simpa citeO hc tU (chainOk_sound hcv' e4) _ _


end Soulgem.SpecK.NatOps
