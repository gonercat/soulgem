module

public import Soulgem.SpecK.NatOps.NumEntry
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # The shift family (a file that this repository does not hold) -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr VEnv

def shiftEqns : List (VExpr × VExpr × VExpr) :=
  [(app2 ``Nat.shiftLeft (.bvar 1) natZero, .bvar 1, natTy),
   (app2 ``Nat.shiftLeft (.bvar 1) (natSucc (.bvar 0)),
     app2 ``Nat.shiftLeft (natMul (unary 2) (.bvar 1)) (.bvar 0), natTy),
   (app2 ``Nat.shiftRight (.bvar 1) natZero, .bvar 1, natTy),
   (app2 ``Nat.shiftRight (.bvar 1) (natSucc (.bvar 0)),
     app2 ``Nat.div (app2 ``Nat.shiftRight (.bvar 1) (.bvar 0)) (unary 2), natTy)]

variable (env : VEnv) (cv : Conv) in
def certifyShr : Bool := certifyEqns env cv [(``Nat, .sort (.succ .zero)), (``Nat.shiftRight, natFn2)] (shiftEqns.drop 2)

variable {env : VEnv}

theorem shrFacts_of_eqns (hc : Closed env) (F : Op.NatBase env) (D : Op.DivFacts env)
    (hr : constIs env ``Nat.shiftRight natFn2 = true)
    (e3 : env.IsDefEq 0 Γ2 (app2 ``Nat.shiftRight (.bvar 1) natZero) (.bvar 1) natTy)
    (e4 : env.IsDefEq 0 Γ2 (app2 ``Nat.shiftRight (.bvar 1) (natSucc (.bvar 0)))
      (app2 ``Nat.div (app2 ``Nat.shiftRight (.bvar 1) (.bvar 0)) (unary 2)) natTy) : Op.ShrFacts env := by
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  have shrU : ∀ {U Γ} b a, env.IsDefEq U Γ (app2 ``Nat.shiftRight (unary a) (unary b)) (unary (a >>> b)) natTy := by
    intro U Γ b; induction b with
    | zero => intro a; simpa [app2, natMul, natSucc, natZero, natTy, unary, VExpr.inst, VExpr.instL, instVar, unary_liftN,
          unary_inst1, Γ2] using citeO hc tU e3 a 0
    | succ b ih =>
      intro a
      have E : env.IsDefEq U Γ (app2 ``Nat.shiftRight (unary a) (unary (b + 1)))
          (app2 ``Nat.div (app2 ``Nat.shiftRight (unary a) (unary b)) (unary 2)) natTy := by
        simpa [app2, natMul, natSucc, natZero, natTy, unary, VExpr.inst, VExpr.instL, instVar, unary_liftN,
          unary_inst1, Γ2] using citeO hc tU e4 a b
      have C : env.IsDefEq U Γ (app2 ``Nat.div (app2 ``Nat.shiftRight (unary a) (unary b)) (unary 2))
          (app2 ``Nat.div (unary (a >>> b)) (unary 2)) natTy := NatFacts.app2 D.ty (ih a) (tU 2)
      simpa [Nat.shiftRight_succ] using E.trans (C.trans (D.eqn _ 2))
  exact ⟨constIs_sound hr rfl, fun a b => shrU b a⟩

theorem certifyShr_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : Op.NatBase env)
    (D : Op.DivFacts env) (h : certifyShr env cv = true) : Op.ShrFacts env := by
  simp only [certifyShr, certifyEqns, shiftEqns, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨-, hr⟩, e3, e4⟩ := h
  have hcv' : ({ cv with fams := [] } : Conv).Sound env := ⟨hcv.1, (fun _ h => nomatch h), hcv.2.2⟩
  exact shrFacts_of_eqns hc F D hr (chainOk_sound hcv' e3) (chainOk_sound hcv' e4)

end Soulgem.SpecK.NatOps
