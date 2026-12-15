import Soulgem.SpecK.NatOps.NumEntry
/-!
# The shift family

`Nat.shiftLeft` and `Nat.shiftRight` are structural on the count. `certifyShift` checks their four defining
equations open in `Γ2` (`n` is `bvar 1`, `m` is `bvar 0`) in canonical form, and the value lemmas follow by induction
on the count with `mulU` and `divU`: `shiftLeft n (succ m) ≡ shiftLeft (2 * n) m`,
`shiftRight n (succ m) ≡ shiftRight n m / 2`.
-/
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
def certifyShift : Bool := certifyEqns env cv
  [(``Nat, .sort (.succ .zero)), (``Nat.shiftLeft, natFn2), (``Nat.shiftRight, natFn2)] shiftEqns

variable (env : VEnv) (cv : Conv) in
/-- `Nat.shiftRight`'s half of `certifyShift` (closure(`Nat.shiftRight`) holds no `Nat.shiftLeft`). -/
def certifyShr : Bool := certifyEqns env cv [(``Nat, .sort (.succ .zero)), (``Nat.shiftRight, natFn2)] (shiftEqns.drop 2)

variable {env : VEnv}

/-- `Nat.shiftRight`'s facts from its two defining equations held open in `Γ2` (by `certifyShr`, or by the replay). -/
theorem shrFacts_of_eqns (hc : Closed env) (F : Op.AddFacts env) (D : Op.DivFacts env)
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

theorem certifyShr_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : Op.AddFacts env)
    (D : Op.DivFacts env) (h : certifyShr env cv = true) : Op.ShrFacts env := by
  simp only [certifyShr, certifyEqns, shiftEqns, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨-, hr⟩, e3, e4⟩ := h
  have hcv' : ({ cv with fams := [] } : Conv).Sound env := ⟨hcv.1, (fun _ h => nomatch h), hcv.2.2⟩
  exact shrFacts_of_eqns hc F D hr (chainOk_sound hcv' e3) (chainOk_sound hcv' e4)

theorem certifyShift_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : NatFacts env)
    (D : NatFactsDiv env) (h : certifyShift env cv = true) : NatFactsShift env := by
  simp only [certifyShift, certifyEqns, shiftEqns, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨hN, hl, hr⟩, e1, e2, e3, e4⟩ := h
  have hcv' : ({ cv with fams := [] } : Conv).Sound env := ⟨hcv.1, (fun _ h => nomatch h), hcv.2.2⟩
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  have hl' : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.shiftLeft []) natFn2 := constIs_sound hl rfl
  have shlU : ∀ {U Γ} b a, env.IsDefEq U Γ (app2 ``Nat.shiftLeft (unary a) (unary b)) (unary (a <<< b)) natTy := by
    intro U Γ b; induction b with
    | zero => intro a; simpa [app2, natMul, natSucc, natZero, natTy, unary, VExpr.inst, VExpr.instL, instVar, unary_liftN,
          unary_inst1, Γ2] using citeO hc tU (chainOk_sound hcv' e1) a 0
    | succ b ih =>
      intro a
      have E : env.IsDefEq U Γ (app2 ``Nat.shiftLeft (unary a) (unary (b + 1)))
          (app2 ``Nat.shiftLeft (natMul (unary 2) (unary a)) (unary b)) natTy := by
        simpa [app2, natMul, natSucc, natZero, natTy, unary, VExpr.inst, VExpr.instL, instVar, unary_liftN,
          unary_inst1, Γ2] using citeO hc tU (chainOk_sound hcv' e2) a b
      have C : env.IsDefEq U Γ (app2 ``Nat.shiftLeft (natMul (unary 2) (unary a)) (unary b))
          (app2 ``Nat.shiftLeft (unary (2 * a)) (unary b)) natTy := NatFacts.app2 hl' (F.mulU 2 a) (tU b)
      simpa [Nat.shiftLeft_succ_inside] using E.trans (C.trans (ih (2 * a)))
  have R := certifyShr_sound hcv hc F.toAdd D.toDiv (cv := cv) (by
    simp only [certifyShr, certifyEqns, shiftEqns, List.drop_succ_cons, List.drop_zero, List.all_cons, List.all_nil,
      hN, hr, e3, e4, Bool.and_self])
  exact ⟨hl', R.ty, fun a b => shlU b a, R.eqn⟩

end Soulgem.SpecK.NatOps
