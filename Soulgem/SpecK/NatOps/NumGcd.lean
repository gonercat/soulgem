import Soulgem.SpecK.NatOps.NumBits

/-! The gcd family: `Nat.gcd a b := _unary ⟨a, b⟩` through `WellFounded.Nat.fix` on
the shared fix layer (NumFix, at `P = []`), with body `if h : a = 0 then b else a' ⟨b % a, a⟩ (_proof_1 a b h)`: one
test and a tail call. As for bits, every fact is a checked row or an existing family's. -/

namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr VEnv

variable {env : VEnv}

/-- The body's obligations at a step `(k, a, b, q)`, over any fix layer `D` (one test). -/
structure GcdBody (env : VEnv) (U : Nat) (D : FixGo env U) where
  B : Nat → Nat → Nat → VExpr → VExpr
  E : Nat → Nat → Nat → VExpr → VExpr
  iota : ∀ k a b q, env.HasType U [] q (D.lt (D.st a b) (unary (k + 1))) →
    env.IsDefEq U [] (.app (.app D.F (D.st a b)) (D.recF (unary k) a b q)) (B k a b q) natTy
  t : ∀ k a b q, env.HasType U [] q (D.lt (D.st a b) (unary (k + 1))) →
    env.IsDefEq U [] (B k a b q) (cond (a == 0) (unary b) (E k a b q)) natTy
  recR : ∀ k a b q, env.HasType U [] q (D.lt (D.st a b) (unary (k + 1))) → a ≠ 0 → ∃ X1 X2 p,
    env.IsDefEq U [] X1 (unary (b % a)) natTy ∧ env.IsDefEq U [] X2 (unary a) natTy ∧
    env.HasType U [] p (D.lt (D.stX X1 X2) (unary a)) ∧
    env.IsDefEq U [] (E k a b q) (.app (.app (D.recF (unary k) a b q) (D.stX X1 X2)) p) natTy

/-- The body computes `Nat.gcd` (cases as `Nat.gcd.eq_1`), given the recursive call. -/
theorem GcdBody.bodyU {U : Nat} {D : FixGo env U} (W : GcdBody env U D) : D.Body Nat.gcd := by
  intro k a b q hk hq ih
  refine (W.iota k a b q hq).trans ?_
  rw [Nat.gcd.eq_1]
  have h := W.t k a b q hq
  by_cases ha : a = 0
  · subst ha
    simpa using h
  · have hb : (a == 0) = false := by simpa using ha
    simp only [hb, Bool.cond_false, ha, ite_false] at h ⊢
    obtain ⟨X1, X2, p, h1, h2, hp, hE⟩ := W.recR k a b q hq ha
    exact h.trans (hE.trans (D.callU hk hq ih (Nat.mod_lt b (Nat.pos_of_ne_zero ha)) h1 h2 hp))

namespace GcdHoles
variable (h : GcdHoles)

/-- The step telescope `[K, a, b, q]` (NumFix's step row at `P = []`; indices q 0, b 1, a 2, K 3) and the test's child
telescopes. -/
def S : List VExpr := [natTy, natTy, natTy, h.fx.ltH (h.fx.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))]
def S1 (c : Bool) : List VExpr := h.S ++ [h.t.rt.inst (boolV c)]
/-- The tail call in the else leaf (telescope `S1 false`: r 0, q 1, b 2, a 3, K 4): `recT ⟨b % a, a⟩ kp`. -/
def R0 : VExpr :=
  .app (.app (h.fx.recT.liftN 1) (h.fx.stE (natMod (.bvar 2) (.bvar 3)) (.bvar 3))) h.kp

def rows : List (List VExpr × VExpr × VExpr × VExpr) :=
  [(h.S, .app (.app (h.fx.F.liftN 4) (h.fx.stE (.bvar 2) (.bvar 1))) h.fx.recT, h.t.dt, natTy),
   (h.S, h.t.dc, natBeq (.bvar 2) (unary 0), boolTy),
   (h.S1 true, .app (h.t.th.liftN 1) (.bvar 0), .bvar 2, natTy),
   (h.S1 false, .app (h.t.el.liftN 1) (.bvar 0), h.R0, natTy),
   (h.S1 false, h.kp, h.kp, h.fx.ltH (h.fx.stE (natMod (.bvar 2) (.bvar 3)) (.bvar 3)) (.bvar 3)),
   ([natTy, natTy], app2 ``Nat.gcd (.bvar 1) (.bvar 0), .app (h.fx.fix.liftN 2) (h.fx.stE (.bvar 1) (.bvar 0)),
      natTy)]

def allRows : List (List VExpr × VExpr × VExpr × VExpr) := h.fx.rows [] ++ h.rows ++ h.t.eqnsΔ h.S

def a4 (k a b : Nat) (q : VExpr) : List VExpr := [unary k, unary a, unary b, q]
def a5 (k a b : Nat) (q : VExpr) : List VExpr := a4 k a b q ++ [instArgs (a4 k a b q) 4 h.t.rf]

theorem mem_ok {h : GcdHoles} (hr : RowsOk env h.allRows) {r}
    (hm : r ∈ h.allRows) : RowOk env r := hr r hm

theorem fx_ok {h : GcdHoles} (hr : RowsOk env h.allRows) :
    RowsOk env (h.fx.rows []) :=
  fun r hm => mem_ok hr (by simp [allRows, hm])

theorem argsS (hc : Closed env) (F : Op.AddFacts env) {h : GcdHoles}
    (hr : RowsOk env h.allRows) {k a b : Nat} {q : VExpr}
    (hq : env.HasType 0 [] q (h.fx.ltH (h.fx.stE (unary a) (unary b)) (unary (k + 1)))) :
    Args env 0 h.S (a4 k a b q) [] := by
  have R := h.fx.rows_ok [] (fx_ok hr)
  have cmk := typed_closed hc R.mkTy
  have chm := typed_closed hc R.hmTy
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
  have nat1 : ∀ (as : List VExpr) j, instArgs as j natTy = natTy := fun as j => instArgs_const as j _ _
  have hP : Args env 0 [] [] [] := .nil
  have A := (((hP.snoc rfl (X := natTy) (a := unary k) (by rw [nat1]; exact tU k)).snoc rfl (X := natTy)
    (a := unary a) (by rw [nat1]; exact tU a)).snoc rfl (X := natTy) (a := unary b) (by rw [nat1]; exact tU b)).snoc
    rfl (X := h.fx.ltH (h.fx.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))) (a := q) (by
      simpa [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), closed_inst cmk, closed_inst chm,
        closed_lift cmk, closed_lift chm, FixHoles.ltH, FixHoles.stE, ltT, natTy, unary, natSucc] using hq)
  simpa [S, a4] using A

/-- The test at a step: its discriminant is `a == 0`, and each branch's row gives the leaf. -/
theorem stepT (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    {h : GcdHoles} (hr : RowsOk env h.allRows) {k a b : Nat} {q : VExpr}
    (hq : env.HasType 0 [] q (h.fx.ltH (h.fx.stE (unary a) (unary b)) (unary (k + 1)))) (c : Bool)
    (hb : (a == 0) = c) :
    env.IsDefEq 0 [] (instArgs (a4 k a b q) 4 h.t.dt) (instArgs (h.a5 k a b q) 5 (cond c (.bvar 2) h.R0)) natTy ∧
    Args env 0 (h.S1 c) (h.a5 k a b q) [] := by
  have R := h.fx.rows_ok [] (fx_ok hr)
  have A := argsS hc F hr hq
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
  have cq := typed_closed hc hq
  have hT : RowsOk env (h.t.eqnsΔ h.S) :=
    fun r hm => mem_ok hr (by simp [allRows, hm])
  have H := rowAt hc A (mem_ok hr (r := (h.S, h.t.dc, natBeq (.bvar 2) (unary 0), boolTy))
    (by simp [allRows, rows]))
  have H' : env.IsDefEq 0 [] (instArgs (a4 k a b q) (a4 k a b q).length h.t.dc)
      (natBeq (unary a) (unary 0)) boolTy := by
    simpa [a4, instArgs, VExpr.inst, instVar, natBeq, boolTy, closed_lift (cU _), closed_inst (cU _),
      closed_lift cq] using H
  have hd := H'.trans (G.beqU a 0)
  have l4 : (a4 k a b q).length = 4 := rfl
  cases c
  · have ha : a ≠ 0 := by simpa using hb
    have hd' : env.IsDefEq 0 [] (instArgs (a4 k a b q) (a4 k a b q).length h.t.dc) (boolV false) boolTy := by
      simpa [ha] using hd
    have ⟨h1, h2⟩ := h.t.stepΔ hc R.boolT A hT (b := false) (rhs := h.R0)
      (mem_ok hr (by simp [allRows, rows, S1])) hd'
    exact ⟨by simpa [l4, a5] using h1, by simpa [S1, a5, l4] using h2⟩
  · have ha : a = 0 := by simpa using hb
    have hd' : env.IsDefEq 0 [] (instArgs (a4 k a b q) (a4 k a b q).length h.t.dc) (boolV true) boolTy := by
      simpa [ha] using hd
    have ⟨h1, h2⟩ := h.t.stepΔ hc R.boolT A hT (b := true) (rhs := .bvar 2)
      (mem_ok hr (by simp [allRows, rows, S1])) hd'
    exact ⟨by simpa [l4, a5] using h1, by simpa [S1, a5, l4] using h2⟩

/-- The rows give the body's obligations over the fix layer at `P = []`. -/
def toGcdBody (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    (Dv : Op.ModFacts env) {h : GcdHoles} (hr : RowsOk env h.allRows) :
    GcdBody env 0 (h.fx.toFixGo [] [] hc F .nil (fx_ok hr)) where
  B k a b q := instArgs (a4 k a b q) 4 h.t.dt
  E k a b q := instArgs (h.a5 k a b q) 5 h.R0
  iota k a b q hq := by
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have cmk := typed_closed hc (h.fx.rows_ok [] (fx_ok hr)).mkTy
    have H := rowAt hc (argsS hc F hr hq) (mem_ok hr (r := (h.S, .app (.app (h.fx.F.liftN 4)
      (h.fx.stE (.bvar 2) (.bvar 1))) h.fx.recT, h.t.dt, natTy)) (by simp [allRows, rows]))
    have mF : instArgs (a4 k a b q) 4 (h.fx.F.liftN 4) = instArgs [] 0 h.fx.F :=
      instArgs_liftN_mid [] [unary k, unary a, unary b, q] 0 h.fx.F
    have b2 : instArgs (a4 k a b q) 4 (.bvar 2) = unary a := by
      simp [a4, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    have b1 : instArgs (a4 k a b q) 4 (.bvar 1) = unary b := by
      simp [a4, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    have l4 : (a4 k a b q).length = 4 := rfl
    simp only [l4, instArgs_app, FixHoles.stE, instArgs_closedE cmk, mF, b2, b1, natTy, instArgs_const] at H
    exact H
  t k a b q hq := by
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have h1 := (stepT hc F G hr hq (a == 0) rfl).1
    have b2 : instArgs (h.a5 k a b q) 5 (.bvar 2) = unary b := by
      simp [a5, a4, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    cases hb : (a == 0) <;> simpa [hb, b2] using h1
  recR k a b q hq ha := by
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have Rw := h.fx.rows_ok [] (fx_ok hr)
    have cmk := typed_closed hc Rw.mkTy
    have chm := typed_closed hc Rw.hmTy
    have A : Args env 0 (h.S1 false) (h.a5 k a b q) [] := (stepT hc F G hr hq false (by simpa using ha)).2
    have b3 : instArgs (h.a5 k a b q) 5 (.bvar 3) = unary a := by
      simp [a5, a4, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    have b2 : instArgs (h.a5 k a b q) 5 (.bvar 2) = unary b := by
      simp [a5, a4, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    have l5 : (h.a5 k a b q).length = 5 := rfl
    have Hk := rowAt hc A (mem_ok hr (r := (h.S1 false, h.kp, h.kp, h.fx.ltH (h.fx.stE (natMod (.bvar 2)
      (.bvar 3)) (.bvar 3)) (.bvar 3))) (by simp [allRows, rows]))
    simp only [l5, FixHoles.ltH, FixHoles.stE, ltT, natMod, app2, natTy, instArgs_app, instArgs_const,
      instArgs_closedE cmk, instArgs_closedE chm, b3, b2] at Hk
    have mR : instArgs (h.a5 k a b q) 5 (h.fx.recT.liftN 1) = instArgs (a4 k a b q) 4 h.fx.recT :=
      instArgs_liftN_mid (a4 k a b q) [instArgs (a4 k a b q) 4 h.t.rf] 0 h.fx.recT
    have hX1 := Dv.eqn (U := 0) (Γ := []) b a
    have hX2 : env.IsDefEq 0 [] (unary a) (unary a) natTy := tU a
    obtain ⟨_, _, hcall⟩ := (h.fx.toFixGo [] [] hc F .nil (fx_ok hr)).recCall k a b q _ _ _ hq
      hX1.hasType.1 hX2.hasType.1 Hk
    refine ⟨_, _, _, hX1, hX2, Hk, ?_⟩
    have e : instArgs (h.a5 k a b q) 5 h.R0 = .app (.app (instArgs (a4 k a b q) 4 h.fx.recT)
        (h.fx.stE (natMod (unary b) (unary a)) (unary a))) (instArgs (h.a5 k a b q) 5 h.kp) := by
      simp only [R0, instArgs_app, mR, FixHoles.stE, natMod, app2, instArgs_const, instArgs_closedE cmk, b3, b2]
    rw [e]
    exact hcall.hasType.1

/-- `Nat.gcd a b ≡ gcd a b` on numerals: the entry row, and the fix layer's entry with the body. -/
theorem gcdU (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    (Dv : Op.ModFacts env) {h : GcdHoles} (hr : RowsOk env h.allRows) (a b : Nat) :
    env.IsDefEq 0 [] (app2 ``Nat.gcd (unary a) (unary b)) (unary (Nat.gcd a b)) natTy := by
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
  have cmk := typed_closed hc (h.fx.rows_ok [] (fx_ok hr)).mkTy
  have e := (h.fx.toFixEntry [] [] hc F G .nil (fx_ok hr)).entryU Nat.gcd (toGcdBody hc F G Dv hr).bodyU a b
  have H := rowAt hc (FixHoles.args2 [] [] F .nil a b) (mem_ok hr (r := ([natTy, natTy],
    app2 ``Nat.gcd (.bvar 1) (.bvar 0), .app (h.fx.fix.liftN 2) (h.fx.stE (.bvar 1) (.bvar 0)), natTy))
    (by simp [allRows, rows]))
  have mfx : instArgs [unary a, unary b] 2 (h.fx.fix.liftN 2) = instArgs [] 0 h.fx.fix :=
    instArgs_liftN_mid [] [unary a, unary b] 0 h.fx.fix
  have v1 : instArgs [unary a, unary b] 2 (.bvar 1) = unary a := by
    simp [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
  have v0 : instArgs [unary a, unary b] 2 (.bvar 0) = unary b := by
    simp [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
  simp only [List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd, instArgs_app, instArgs_const,
    app2, FixHoles.stE, instArgs_closedE cmk, mfx, v0, v1, natTy] at H
  exact H.trans e
end GcdHoles

/-- The gcd family's certificate: `Nat.gcd`'s type and the shared, body and entry rows. -/
def certifyGcd (env : VEnv) (cv : Conv) (h : GcdHoles) : Bool :=
  constIs env ``Nat.gcd natFn2 && h.allRows.all (checkRow env cv)

/-- `Nat.gcd`'s facts from the narrow bundles (natops-wf: what closure(`Nat.gcd`) holds). -/
theorem certifyGcdOnly_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : Op.AddFacts env)
    (G : Op.BeqFacts env) (Dv : Op.ModFacts env) {h : GcdHoles} (hb : certifyGcd env cv h = true) :
    Op.GcdFacts env := by
  simp only [certifyGcd, Bool.and_eq_true] at hb
  obtain ⟨hG, hr⟩ := hb
  have hL : ∀ a b, (app2 ``Nat.gcd (unary a) (unary b)).instL [] = app2 ``Nat.gcd (unary a) (unary b) := by
    simp [app2, VExpr.instL, unary_instL]
  exact ⟨constIs_sound hG rfl,
    fun a b => lift0 hc (hL a b) (unary_instL _ _) (GcdHoles.gcdU hc F G Dv (RowsOk.of_check hcv hr) a b)⟩

theorem certifyGcd_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : NatFacts env)
    (G : NatFacts2 env) (Dv : NatFactsDiv env) {h : GcdHoles} (hb : certifyGcd env cv h = true) :
    NatFactsGcd env :=
  have R := certifyGcdOnly_sound hcv hc F.toAdd (NatFacts2.toBeq F G) Dv.toMod hb
  ⟨R.ty, R.eqn⟩

end Soulgem.SpecK.NatOps
