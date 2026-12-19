module

public import Soulgem.SpecK.NatOps.NumDiv
import all Init.Control.State
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Init.Util
import all Lean.Level

@[expose] public section

/-! # `Nat.div` / `Nat.mod` family: the entry (a file that this repository does not hold §10) -/

namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr VEnv

variable {env : VEnv}


namespace TestTpl
variable (T : TestTpl)

def Δ2 : List VExpr := [natTy, natTy]

/-- unf, csTy, famTy, rflFam, reflTy and the two iotas, all in the one telescope. -/
def eqns : List (List VExpr × VExpr × VExpr × VExpr) :=
  [(Δ2, T.dt, .app (T.cs.inst T.dc) T.rf, natTy),
   (Δ2 ++ [boolTy], T.cs, T.cs, .forallE T.rt natTy),
   (Δ2 ++ [boolTy], .forallE T.rt natTy, .forallE T.rt natTy, .sort T.v),
   (Δ2 ++ [boolTy], T.rt, T.rt, .sort T.w),
   (Δ2, T.rf, T.rf, T.rt.inst T.dc),
   (Δ2 ++ [T.rt.inst (boolV true)], .app ((T.cs.inst (boolV true)).liftN 1) (.bvar 0),
     .app (T.th.liftN 1) (.bvar 0), natTy),
   (Δ2 ++ [T.rt.inst (boolV false)], .app ((T.cs.inst (boolV false)).liftN 1) (.bvar 0),
     .app (T.el.liftN 1) (.bvar 0), natTy)]

/-- A field at the numerals `a`, `b` (open in `[Nat, Nat]`, or in `[Nat, Nat, Bool]` for `I3`). -/
abbrev I (a b : Nat) (e : VExpr) : VExpr := instArgs [unary a, unary b] 2 e
abbrev I3 (a b : Nat) (e : VExpr) : VExpr := instArgs [unary a, unary b] 3 e

theorem testD (hc : Closed env) (F : Op.NatBase env)
    (hB : env.HasType 0 [] boolTy (.sort (.succ .zero))) (hT : RowsOk env T.eqns) (a b : Nat) :
    TestD env 0 T.v T.w (I a b T.dt) (I a b T.th) (I a b T.el) (I a b T.dc) (I a b T.rf)
      (fun d => (I3 a b T.cs).inst d) (fun d => (I3 a b T.rt).inst d) := by
  simp only [RowsOk, eqns, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hT
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hT
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  have a2 : Args env 0 Δ2 [unary a, unary b] [] := .cons (tU a) (.cons (tU b) .nil)
  have aB : Args env 0 (Δ2 ++ [boolTy]) [unary a, unary b] [boolTy] := .cons (tU a) (.cons (tU b) .nil)
  have cB : CtxClosed [boolTy] := ⟨trivial, trivial⟩
  have hrt : env.HasType 0 [boolTy] (I3 a b T.rt) (.sort T.w) := by
    simpa [VEnv.HasType, Δ2, instArgs_sort] using citeN hc aB (e4.sound)
  have crt : (I3 a b T.rt).inst (.bvar 0) = I3 a b T.rt := inst_bvar0_self (IsDefEq.closedN' hc hrt cB).1
  have hcs : env.HasType 0 [boolTy] (I3 a b T.cs) (.forallE (I3 a b T.rt) natTy) := by
    have H := citeN hc aB (e2.sound)
    simp only [Δ2, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd,
      List.reverse_cons, List.reverse_nil, List.nil_append] at H
    rw [instArgs_forallE _ _ _ _ (by simp)] at H
    simpa [VEnv.HasType, natTy, instArgs_const] using H
  have ccs : (I3 a b T.cs).inst (.bvar 0) = I3 a b T.cs := inst_bvar0_self (IsDefEq.closedN' hc hcs cB).1
  have iota : ∀ (bb : Bool) (br : VExpr),
      RowOk env (Δ2 ++ [T.rt.inst (boolV bb)], .app ((T.cs.inst (boolV bb)).liftN 1) (.bvar 0),
        .app (br.liftN 1) (.bvar 0), natTy) →
      ∀ r, env.HasType 0 [] r ((I3 a b T.rt).inst (boolV bb)) →
      env.IsDefEq 0 [] (.app ((I3 a b T.cs).inst (boolV bb)) r) (.app (I a b br) r) natTy := by
    intro bb br hrow r hr
    have hr' : env.HasType 0 [] r (instArgs [unary a, unary b] 2 (T.rt.inst (boolV bb))) := by
      rw [instArgs_inst0 _ _ _ _ (by simp)]; simpa [instArgs_const, boolV] using hr
    have H := citeN hc (D := Δ2 ++ [T.rt.inst (boolV bb)]) (as := [unary a, unary b, r]) (R := [])
      (.cons (tU a) (.cons (tU b) (.cons hr' .nil))) (hrow.sound)
    have m := fun e => instArgs_liftN_mid [unary a, unary b] [r] 0 e
    simp only [Δ2, List.length_cons, List.length_nil, Nat.reduceAdd, instArgs_app,
      List.cons_append, List.nil_append] at H m
    rw [m, m, instArgs_inst0 _ _ _ _ (by simp)] at H
    simpa [instArgs, VExpr.inst, instVar, instArgs_const, natTy, boolV] using H
  exact
  { boolSort := hB
    unf := by
      have H := citeN hc a2 (e1.sound)
      simp only [Δ2, List.length_cons, List.length_nil, Nat.reduceAdd] at H
      rw [instArgs_app, instArgs_inst0 _ _ _ _ (by simp)] at H
      simpa [instArgs_const, natTy] using H
    csTy := by simpa only [ccs, crt] using hcs
    famTy := by
      have H := citeN hc aB (e3.sound)
      simp only [Δ2, List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd,
        List.reverse_cons, List.reverse_nil, List.nil_append] at H
      rw [instArgs_forallE _ _ _ _ (by simp)] at H
      simpa [VEnv.HasType, natTy, instArgs_const, instArgs_sort, crt] using H
    rflFam := by simpa only [crt] using hrt
    csSub := fun d => by simp only [ccs]
    rflSub := fun d => by simp only [crt]
    reflTy := by
      have H := citeN hc a2 (e5.sound)
      simp only [Δ2, List.length_cons, List.length_nil, Nat.reduceAdd] at H
      rw [instArgs_inst0 _ _ _ _ (by simp)] at H
      exact H
    iotaT := iota true T.th e6
    iotaE := iota false T.el e7 }

theorem branch (hc : Closed env) (F : Op.NatBase env) (a b : Nat) {bb : Bool}
    {e rhs : VExpr} (hr : env.HasType 0 [] (I a b T.rf) ((I3 a b T.rt).inst (boolV bb)))
    (hrow : RowOk env (Δ2 ++ [T.rt.inst (boolV bb)], .app (e.liftN 1) (.bvar 0), rhs, natTy)) :
    env.IsDefEq 0 [] (.app (I a b e) (I a b T.rf)) (instArgs [unary a, unary b, I a b T.rf] 3 rhs) natTy := by
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  have hr' : env.HasType 0 [] (I a b T.rf) (instArgs [unary a, unary b] 2 (T.rt.inst (boolV bb))) := by
    rw [instArgs_inst0 _ _ _ _ (by simp)]; simpa [instArgs_const, boolV] using hr
  have H := citeN hc (D := Δ2 ++ [T.rt.inst (boolV bb)]) (as := [unary a, unary b, I a b T.rf]) (R := [])
    (.cons (tU a) (.cons (tU b) (.cons hr' .nil))) (hrow.sound)
  have m := instArgs_liftN_mid [unary a, unary b] [I a b T.rf] 0 e
  have h0 : instArgs [unary a, unary b, I a b T.rf] 3 (.bvar 0) = I a b T.rf := by simp [instArgs, VExpr.inst, instVar]
  simp only [Δ2, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    Nat.reduceAdd, instArgs_app] at H m
  rw [m, h0] at H
  simpa [natTy, instArgs_const] using H

end TestTpl

def ltSelf (n : VExpr) : VExpr := .app (.const ``Nat.lt_succ_self []) n

def entryEqns (h : DivHoles) (t : TestTpl) (mod : Bool) : List (List VExpr × VExpr × VExpr × VExpr) :=
  [(TestTpl.Δ2, app2 (if mod then ``Nat.modCore else ``Nat.div) (.bvar 0) (.bvar 1), t.dt, natTy),
   (TestTpl.Δ2, t.dc, natBle (natSucc natZero) (.bvar 1), boolTy),
   (TestTpl.Δ2 ++ [t.rt.inst (boolV true)], .app (t.th.liftN 1) (.bvar 0),
     h.goT (.bvar 2) (.bvar 0) (natSucc (.bvar 1)) (.bvar 1) (ltSelf (.bvar 1)), natTy),
   (TestTpl.Δ2 ++ [t.rt.inst (boolV false)], .app (t.el.liftN 1) (.bvar 0), if mod then .bvar 1 else natZero, natTy),
   (TestTpl.Δ2, t.rt.inst (boolV true), h.hyT.liftN 1, .sort .zero),
   ([natTy], ltSelf (.bvar 0), ltSelf (.bvar 0), ltT (.bvar 0) (natSucc (.bvar 0)))] ++ t.eqns

theorem entryU (hc : Closed env) (F : Op.NatBase env) (G : Op.BleFacts env)
    (S : NatFactsSub env) {h : DivHoles} {t : TestTpl} {mod : Bool}
    (tN : env.HasType 0 [] natTy (.sort (.succ .zero))) (hB : env.HasType 0 [] boolTy (.sort (.succ .zero)))
    (hd : RowsOk env (h.eqns mod)) (he : RowsOk env (entryEqns h t mod)) (x y : Nat) :
    env.IsDefEq 0 [] (app2 (if mod then ``Nat.modCore else ``Nat.div) (unary x) (unary y))
      (unary (if mod then x % y else x / y)) natTy := by
  simp only [entryEqns, RowsOk.append] at he
  obtain ⟨he, hT⟩ := he
  simp only [RowsOk, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at he
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := he
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  have TD := t.testD hc F hB hT y x
  have a2 : Args env 0 TestTpl.Δ2 [unary y, unary x] [] := .cons (tU y) (.cons (tU x) .nil)
  have hb : env.IsDefEq 0 [] (TestTpl.I y x t.dc) (boolV (decide (1 ≤ y))) boolTy := by
    have H := citeN hc a2 (r2.sound)
    have H2 : env.IsDefEq 0 [] (TestTpl.I y x t.dc) (natBle (unary 1) (unary y)) boolTy := by
      simpa [TestTpl.Δ2, instArgs, VExpr.inst, instVar, natBle, natSucc, natZero, boolTy, unary, unary_liftN,
        unary_inst1] using H
    exact H2.trans (G.bleU 1 y)
  have hU := TD.testU hb
  have h1 : env.IsDefEq 0 [] (app2 (if mod then ``Nat.modCore else ``Nat.div) (unary x) (unary y))
      (TestTpl.I y x t.dt) natTy := by
    simpa [TestTpl.Δ2, app2, instArgs, VExpr.inst, instVar, natTy, unary_liftN, unary_inst1]
      using citeN hc a2 (r1.sound)
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  ·
    simp only [show decide (1 ≤ 0) = false from rfl, Bool.cond_false] at hb hU
    have H := t.branch hc F 0 x (TD.reflAt hb) r4
    refine h1.trans (hU.trans ?_)
    cases mod <;> simpa [instArgs, VExpr.inst, instVar, natTy, natZero, unary, unary_liftN, unary_inst1] using H
  ·
    simp only [show decide (1 ≤ y) = true from decide_eq_true hy0, Bool.cond_true] at hb hU
    have hr := TD.reflAt hb
    have H := t.branch hc F y x hr r3
    have H' : env.IsDefEq 0 [] (.app (TestTpl.I y x t.th) (TestTpl.I y x t.rf))
        (h.goT (unary y) (TestTpl.I y x t.rf) (unary (x + 1)) (unary x) (ltSelf (unary x))) natTy := by
      simpa [instArgs, VExpr.inst, instVar, natTy, DivHoles.goT, ltSelf, natSucc, unary, unary_liftN, unary_inst1] using H
    have hhy : env.HasType 0 [] (TestTpl.I y x t.rf) (h.hyT.inst (unary y)) := by
      have E := citeN hc a2 (r5.sound)
      simp only [TestTpl.Δ2, List.length_cons, List.length_nil, Nat.reduceAdd] at E
      rw [instArgs_inst0 _ _ _ _ (by simp)] at E
      have mm := instArgs_liftN_mid [unary y] [unary x] 0 h.hyT
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd] at mm
      rw [mm] at E
      exact .defeqDF (by simpa [instArgs, instArgs_const, boolV, VExpr.inst] using E) hr
    have hq : env.HasType 0 [] (ltSelf (unary x)) (ltT (unary x) (unary (x + 1))) := by
      simpa [instArgs, VExpr.inst, instVar, natTy, ltSelf, ltT, natSucc, unary, unary_liftN, unary_inst1, VEnv.HasType]
        using citeN hc (D := [natTy]) (as := [unary x]) (R := []) (.cons (tU x) .nil) (r6.sound)
    exact h1.trans (hU.trans (H'.trans (certifyDiv_goU hc F G S tN hB hd hy0 hhy (x + 1) x (Nat.lt_succ_self x) _ hq)))

def modEqns (t : TestTpl) : List (List VExpr × VExpr × VExpr × VExpr) :=
  [([natTy], app2 ``Nat.mod natZero (.bvar 0), natZero, natTy),
   (TestTpl.Δ2, app2 ``Nat.mod (natSucc (.bvar 0)) (.bvar 1), t.dt, natTy),
   (TestTpl.Δ2, t.dc, natBle (.bvar 1) (natSucc (.bvar 0)), boolTy),
   (TestTpl.Δ2 ++ [t.rt.inst (boolV true)], .app (t.th.liftN 1) (.bvar 0),
     app2 ``Nat.modCore (natSucc (.bvar 1)) (.bvar 2), natTy),
   (TestTpl.Δ2 ++ [t.rt.inst (boolV false)], .app (t.el.liftN 1) (.bvar 0), natSucc (.bvar 1), natTy)] ++ t.eqns

theorem modU (hc : Closed env) (F : Op.NatBase env) (G : Op.BleFacts env)
    (hB : env.HasType 0 [] boolTy (.sort (.succ .zero)))
    (hmc : ∀ x y, env.IsDefEq 0 [] (app2 ``Nat.modCore (unary x) (unary y)) (unary (x % y)) natTy)
    {t : TestTpl} (he : RowsOk env (modEqns t)) :
    ∀ x y, env.IsDefEq 0 [] (app2 ``Nat.mod (unary x) (unary y)) (unary (x % y)) natTy := by
  simp only [modEqns, RowsOk.append] at he
  obtain ⟨he, hT⟩ := he
  simp only [RowsOk, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at he
  obtain ⟨r0, r1, r2, r3, r4⟩ := he
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  intro x y
  cases x with
  | zero =>
    simpa [instArgs, VExpr.inst, instVar, app2, natTy, natZero, unary, unary_liftN, unary_inst1]
      using citeN hc (D := [natTy]) (as := [unary y]) (R := []) (.cons (tU y) .nil) (r0.sound)
  | succ n =>
    have TD := t.testD hc F hB hT y n
    have a2 : Args env 0 TestTpl.Δ2 [unary y, unary n] [] := .cons (tU y) (.cons (tU n) .nil)
    have hb : env.IsDefEq 0 [] (TestTpl.I y n t.dc) (boolV (decide (y ≤ n + 1))) boolTy := by
      have H2 : env.IsDefEq 0 [] (TestTpl.I y n t.dc) (natBle (unary y) (unary (n + 1))) boolTy := by
        simpa [TestTpl.Δ2, instArgs, VExpr.inst, instVar, natBle, natSucc, boolTy, unary, unary_liftN, unary_inst1]
          using citeN hc a2 (r2.sound)
      exact H2.trans (G.bleU y (n + 1))
    have h1 : env.IsDefEq 0 [] (app2 ``Nat.mod (unary (n + 1)) (unary y)) (TestTpl.I y n t.dt) natTy := by
      simpa [TestTpl.Δ2, app2, instArgs, VExpr.inst, instVar, natTy, natSucc, unary, unary_liftN, unary_inst1]
        using citeN hc a2 (r1.sound)
    have hU := TD.testU hb
    by_cases hle : y ≤ n + 1
    · simp only [decide_eq_true hle, Bool.cond_true] at hb hU
      have H' : env.IsDefEq 0 [] (.app (TestTpl.I y n t.th) (TestTpl.I y n t.rf))
          (app2 ``Nat.modCore (unary (n + 1)) (unary y)) natTy := by
        simpa [instArgs, VExpr.inst, instVar, app2, natSucc, unary, unary_liftN, unary_inst1]
          using t.branch hc F y n (TD.reflAt hb) r3
      exact h1.trans (hU.trans (H'.trans (hmc (n + 1) y)))
    · simp only [decide_eq_false hle, Bool.cond_false] at hb hU
      rw [Nat.mod_eq_of_lt (Nat.lt_of_not_le hle)]
      refine h1.trans (hU.trans ?_)
      simpa [instArgs, VExpr.inst, instVar, natSucc, unary, unary_liftN, unary_inst1]
        using t.branch hc F y n (TD.reflAt hb) r4



theorem unary_instL (ls : List VLevel) : ∀ n, (unary n).instL ls = unary n
  | 0 => rfl
  | n + 1 => by simp [unary, natSucc, VExpr.instL, unary_instL ls n]

theorem lift0 (hc : Closed env) {l r : VExpr} (hl : l.instL [] = l) (hr : r.instL [] = r)
    (H : env.IsDefEq 0 [] l r natTy) : env.IsDefEq U Γ l r natTy :=
  IsDefEq.weak0C hc (by simpa [hl, hr, natTy, VExpr.instL] using H.instL (U' := U) (ls := []) nofun)

theorem app2_unary_instL (c : Lean.Name) (a b : Nat) :
    (app2 c (unary a) (unary b)).instL [] = app2 c (unary a) (unary b) := by
  simp [app2, VExpr.instL, unary_instL]

theorem divFacts_of_rows (hc : Closed env) (F : Op.NatBase env) (G : Op.BleFacts env) (S : NatFactsSub env)
    {h : DivModHoles} (hD : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.div []) natFn2)
    (tN : env.HasType 0 [] natTy (.sort (.succ .zero))) (tB : env.HasType 0 [] boolTy (.sort (.succ .zero)))
    (d : RowsOk env (h.div.eqns false)) (e : RowsOk env (entryEqns h.div h.eDiv false)) : Op.DivFacts env := by
  have dv := entryU hc F G S tN tB d e
  simp only [Bool.false_eq_true, ite_false] at dv
  exact ⟨hD, fun a b => lift0 hc (app2_unary_instL _ a b) (unary_instL _ _) (dv a b)⟩

theorem modFacts_of_rows (hc : Closed env) (F : Op.NatBase env) (G : Op.BleFacts env) (S : NatFactsSub env)
    {h : DivModHoles} (hM : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.mod []) natFn2)
    (tN : env.HasType 0 [] natTy (.sort (.succ .zero))) (tB : env.HasType 0 [] boolTy (.sort (.succ .zero)))
    (d : RowsOk env (h.modc.eqns true)) (e : RowsOk env (entryEqns h.modc h.eMod true))
    (m : RowsOk env (modEqns h.mTest)) : Op.ModFacts env := by
  have mc := entryU hc F G S tN tB d e
  simp only [ite_true] at mc
  exact ⟨hM, fun a b => lift0 hc (app2_unary_instL _ a b) (unary_instL _ _) (modU hc F G tB mc m a b)⟩

end Soulgem.SpecK.NatOps
