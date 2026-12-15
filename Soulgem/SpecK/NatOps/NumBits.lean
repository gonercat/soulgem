import Soulgem.SpecK.NatOps.NumFix

/-! The bitwise family (a file that this repository does not hold §12): `Nat.land`, `Nat.lor`, `Nat.xor` through `Nat.bitwise g`, compiled by
`WellFounded.Nat.fix` (the fix layer, NumFix.lean) with a body of five tests. Every fact is a checked row cited at
numerals; holes come from Gen (untrusted) and only make certification fail when wrong. -/

namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr VEnv

variable {env : VEnv}

/-- One test step over any telescope (§12 `stepΔ`): at closed arguments `as` with the discriminant computed to `b`,
the test's `dt` reduces to the branch row's rhs at `as ++ [refl]`, and the child telescope (the parent's plus
`rt.inst b`) has arguments for the next test. -/
theorem TestTpl.stepΔ (T : TestTpl) (hc : Closed env)
    (hB : env.HasType 0 [] boolTy (.sort (.succ .zero))) {Δ as : List VExpr} (hA : Args env 0 Δ as [])
    (hT : RowsOk env (T.eqnsΔ Δ)) {b : Bool} {rhs : VExpr}
    (hrow : RowOk env (Δ ++ [T.rt.inst (boolV b)], .app ((cond b T.th T.el).liftN 1) (.bvar 0), rhs, natTy))
    (hd : env.IsDefEq 0 [] (instArgs as as.length T.dc) (boolV b) boolTy) :
    env.IsDefEq 0 [] (instArgs as as.length T.dt)
      (instArgs (as ++ [instArgs as as.length T.rf]) (as.length + 1) rhs) natTy ∧
    Args env 0 (Δ ++ [T.rt.inst (boolV b)]) (as ++ [instArgs as as.length T.rf]) [] := by
  have TD := T.testDΔ hc hB hA hT
  have hn : Δ.length = as.length := by have := hA.length; simp at this; omega
  have h1 := TD.testU hd
  have hr := TD.reflAt hd
  have A' := hA.snoc rfl (X := T.rt.inst (boolV b)) (a := instArgs as as.length T.rf) (by
    rw [hn, instArgs_inst0 as as.length _ _ (Nat.le_refl _)]
    simpa [boolV, instArgs_const] using hr)
  refine ⟨h1.trans ?_, A'⟩
  have H := citeN hc A' (RowOk.sound hrow)
  have m := instArgs_liftN_mid as [instArgs as as.length T.rf] 0 (cond b T.th T.el)
  have b0 := instArgs_snoc_bvar0 (instArgs as as.length T.rf) as
  simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, Nat.add_zero, hn,
    instArgs_app] at H m
  rw [m, b0] at H
  cases b <;> simpa [natTy, instArgs_const] using H

/-- `Nat.bitwise`'s function argument type, `Bool → Bool → Bool`. -/
def gTy : VExpr := .forallE boolTy (.forallE boolTy boolTy)
def app2V (f a b : VExpr) : VExpr := .app (.app f a) b
def natMod (a b : VExpr) : VExpr := app2 ``Nat.mod a b
def natDiv (a b : VExpr) : VExpr := app2 ``Nat.div a b

namespace BitsHoles
variable (h : BitsHoles)

/-- The step telescope `[g] ++ [K, n, m, q]` (NumFix's step row), and the tests' child telescopes. -/
def S : List VExpr := [gTy, natTy, natTy, natTy, h.fx.ltH (h.fx.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))]
def S1 (b : Bool) : List VExpr := h.S ++ [h.t1.rt.inst (boolV b)]
def S2 (b : Bool) : List VExpr := h.S1 false ++ [h.t2.rt.inst (boolV b)]
/-- The recursive call in K's leaves (telescope `S2 false ++ [r]`): `recT ⟨n / 2, m / 2⟩ kp`. -/
def R0 : VExpr :=
  .app (.app (h.fx.recT.liftN 2) (h.fx.stE (natDiv (.bvar 4) (unary 2)) (natDiv (.bvar 3) (unary 2)))) h.kp
/-- `R0` under K's reflects binder (written as a lift, so a leaf's value does not depend on that binder). -/
def R : VExpr := h.R0.liftN 1

/-- The body's rows (§12), Δ outermost first. Indices in `S`: q 0, m 1, n 2, K 3, g 4. -/
def rows : List (List VExpr × VExpr × VExpr × VExpr) :=
  [(h.S, .app (.app (h.fx.F.liftN 4) (h.fx.stE (.bvar 2) (.bvar 1))) h.fx.recT, h.t1.dt, natTy),
   (h.S, h.t1.dc, natBeq (.bvar 2) (unary 0), boolTy),
   (h.S1 true, .app (h.t1.th.liftN 1) (.bvar 0), h.c1.dt, natTy),
   (h.S1 false, .app (h.t1.el.liftN 1) (.bvar 0), h.t2.dt, natTy),
   (h.S1 true, h.c1.dc, FixHoles.boolBeq (app2V (.bvar 5) (boolV false) (boolV true)) (boolV true), boolTy),
   (h.S1 true ++ [h.c1.rt.inst (boolV true)], .app (h.c1.th.liftN 1) (.bvar 0), .bvar 3, natTy),
   (h.S1 true ++ [h.c1.rt.inst (boolV false)], .app (h.c1.el.liftN 1) (.bvar 0), unary 0, natTy),
   (h.S1 false, h.t2.dc, natBeq (.bvar 2) (unary 0), boolTy),
   (h.S2 true, .app (h.t2.th.liftN 1) (.bvar 0), h.c2.dt, natTy),
   (h.S2 false, .app (h.t2.el.liftN 1) (.bvar 0), h.tk.dt, natTy),
   (h.S2 true, h.c2.dc, FixHoles.boolBeq (app2V (.bvar 6) (boolV true) (boolV false)) (boolV true), boolTy),
   (h.S2 true ++ [h.c2.rt.inst (boolV true)], .app (h.c2.th.liftN 1) (.bvar 0), .bvar 5, natTy),
   (h.S2 true ++ [h.c2.rt.inst (boolV false)], .app (h.c2.el.liftN 1) (.bvar 0), unary 0, natTy),
   (h.S2 false, h.tk.dc, FixHoles.boolBeq (app2V (.bvar 6) (natBeq (natMod (.bvar 4) (unary 2)) (unary 1))
      (natBeq (natMod (.bvar 3) (unary 2)) (unary 1))) (boolV true), boolTy),
   (h.S2 false, h.kp, h.kp, h.fx.ltH (h.fx.stE (natDiv (.bvar 4) (unary 2)) (natDiv (.bvar 3) (unary 2))) (.bvar 4)),
   (h.S2 false ++ [h.tk.rt.inst (boolV true)], .app (h.tk.th.liftN 1) (.bvar 0), natAdd (natAdd h.R h.R) (unary 1),
      natTy),
   (h.S2 false ++ [h.tk.rt.inst (boolV false)], .app (h.tk.el.liftN 1) (.bvar 0), natAdd h.R h.R, natTy),
   ([], FixHoles.boolBeq (boolV false) (boolV true), boolV false, boolTy),
   ([gTy, natTy, natTy], app2V (.app (.const ``Nat.bitwise []) (.bvar 2)) (.bvar 1) (.bvar 0),
      .app (h.fx.fix.liftN 2) (h.fx.stE (.bvar 1) (.bvar 0)), natTy)]

/-- Everything `certifyBits` checks for the shared part: the fix layer at `P = [g]`, the body's rows, the tests. -/
def allRows : List (List VExpr × VExpr × VExpr × VExpr) :=
  h.fx.rows [gTy] ++ h.rows ++ h.t1.eqnsΔ h.S ++ h.c1.eqnsΔ (h.S1 true) ++ h.t2.eqnsΔ (h.S1 false) ++
    h.c2.eqnsΔ (h.S2 true) ++ h.tk.eqnsΔ (h.S2 false)

/-- One operation's rows: `g`'s typing, its truth table against `gf`, and `op n m ≡ Nat.bitwise g n m`. -/
def opRows (op : Name) (g : VExpr) (gf : Bool → Bool → Bool) : List (List VExpr × VExpr × VExpr × VExpr) :=
  [([], g, g, gTy)] ++ ([false, true].flatMap fun x => [false, true].map fun y =>
    ([], app2V g (boolV x) (boolV y), boolV (gf x y), boolTy)) ++
  [([natTy, natTy], app2 op (.bvar 1) (.bvar 0), app2V (.app (.const ``Nat.bitwise []) g) (.bvar 1) (.bvar 0), natTy)]

end BitsHoles

/-- A checked row cited at closed arguments for its whole telescope. -/
theorem rowAt (hc : Closed env) {Δ as : List VExpr} (hA : Args env 0 Δ as [])
    {l r T : VExpr} (hrow : RowOk env (Δ, l, r, T)) :
    env.IsDefEq 0 [] (instArgs as as.length l) (instArgs as as.length r) (instArgs as as.length T) := by
  have hn : Δ.length = as.length := by have := hA.length; simp at this; omega
  simpa [hn] using citeN hc hA (RowOk.sound hrow)

/-- `Bool.beq x true` computes to `x`'s value (the fix layer's `Bool.beq` rows plus the `false` row). -/
theorem beqTrue {fx : FixHoles} {P : List VExpr} (R : FixHoles.RowsOK env fx P)
    (hf : env.IsDefEq 0 [] (FixHoles.boolBeq (boolV false) (boolV true)) (boolV false) boolTy)
    {x : VExpr} {c : Bool} (hx : env.IsDefEq 0 [] x (boolV c) boolTy) :
    env.IsDefEq 0 [] (FixHoles.boolBeq x (boolV true)) (boolV c) boolTy := by
  have h1 := cong1 (C := boolTy) R.boolT R.beqTy hx
  have h1' : env.IsDefEq 0 [] (FixHoles.boolBeq x (boolV true)) (FixHoles.boolBeq (boolV c) (boolV true)) boolTy := by
    simpa [FixHoles.boolBeq, boolV, boolTy, VExpr.inst, instVar] using h1
  cases c
  · exact h1'.trans hf
  · exact h1'.trans R.beqTT

/-- The bits body's facts at one step `(k, n, m, q)` (`BitsBody`, at the step's own recursive function
`D.recF k n m q`): each test as `testU` delivers it, the leaves, and the recursion split. -/
structure BitsBody (env : VEnv) (U : Nat) (D : FixGo env U) (g : Bool → Bool → Bool) where
  B : Nat → Nat → Nat → VExpr → VExpr
  C1 : Nat → Nat → Nat → VExpr → VExpr
  E1 : Nat → Nat → Nat → VExpr → VExpr
  C2 : Nat → Nat → Nat → VExpr → VExpr
  K : Nat → Nat → Nat → VExpr → VExpr
  R : Nat → Nat → Nat → VExpr → VExpr
  iota : ∀ k n m q, env.HasType U [] q (D.lt (D.st n m) (unary (k + 1))) →
    env.IsDefEq U [] (.app (.app D.F (D.st n m)) (D.recF (unary k) n m q)) (B k n m q) natTy
  t1 : ∀ k n m q, env.HasType U [] q (D.lt (D.st n m) (unary (k + 1))) →
    env.IsDefEq U [] (B k n m q) (cond (n == 0) (C1 k n m q) (E1 k n m q)) natTy
  c1 : ∀ k m q, env.HasType U [] q (D.lt (D.st 0 m) (unary (k + 1))) →
    env.IsDefEq U [] (C1 k 0 m q) (unary (if g false true = true then m else 0)) natTy
  t2 : ∀ k n m q, env.HasType U [] q (D.lt (D.st n m) (unary (k + 1))) → n ≠ 0 →
    env.IsDefEq U [] (E1 k n m q) (cond (m == 0) (C2 k n m q) (K k n m q)) natTy
  c2 : ∀ k n q, env.HasType U [] q (D.lt (D.st n 0) (unary (k + 1))) → n ≠ 0 →
    env.IsDefEq U [] (C2 k n 0 q) (unary (if g true false = true then n else 0)) natTy
  kU : ∀ k n m q v, env.HasType U [] q (D.lt (D.st n m) (unary (k + 1))) → n ≠ 0 → m ≠ 0 →
    env.IsDefEq U [] (R k n m q) (unary v) natTy →
    env.IsDefEq U [] (K k n m q)
      (unary (if g (decide (n % 2 = 1)) (decide (m % 2 = 1)) = true then v + v + 1 else v + v)) natTy
  recR : ∀ k n m q, env.HasType U [] q (D.lt (D.st n m) (unary (k + 1))) → n ≠ 0 → m ≠ 0 → ∃ X1 X2 p,
    env.IsDefEq U [] X1 (unary (n / 2)) natTy ∧ env.IsDefEq U [] X2 (unary (m / 2)) natTy ∧
    env.HasType U [] p (D.lt (D.stX X1 X2) (unary n)) ∧
    env.IsDefEq U [] (R k n m q) (.app (.app (D.recF (unary k) n m q) (D.stX X1 X2)) p) natTy

/-- The body computes `Nat.bitwise g` (cases as `Nat.bitwise.eq_1`), given the recursive calls. -/
theorem BitsBody.bodyU {U : Nat} {D : FixGo env U} {g : Bool → Bool → Bool} (W : BitsBody env U D g) :
    D.Body (Nat.bitwise g) := by
  intro k n m q hk hq ih
  refine (W.iota k n m q hq).trans ?_
  rw [Nat.bitwise.eq_1]
  by_cases hn : n = 0
  · subst hn
    have h := W.t1 k 0 m q hq
    simp only [beq_self_eq_true, Bool.cond_true] at h
    simpa using h.trans (W.c1 k m q hq)
  · have h := W.t1 k n m q hq
    have hb : (n == 0) = false := by simpa using hn
    simp only [hb, Bool.cond_false, hn, ite_false] at h ⊢
    by_cases hm : m = 0
    · subst hm
      have h2 := W.t2 k n 0 q hq hn
      simp only [beq_self_eq_true, Bool.cond_true] at h2
      simpa using h.trans (h2.trans (W.c2 k n q hq hn))
    · have h2 := W.t2 k n m q hq hn
      have hb2 : (m == 0) = false := by simpa using hm
      simp only [hb2, Bool.cond_false, hm, ite_false] at h2 ⊢
      obtain ⟨X1, X2, p, e1, e2, hp, hR⟩ := W.recR k n m q hq hn hm
      have hr := hR.trans (D.callU hk hq ih (by omega) e1 e2 hp)
      exact h.trans (h2.trans (W.kU k n m q _ hq hn hm hr))

namespace BitsHoles

/-- The step's arguments `[g, K, n, m, q]` for the telescope `S`. -/
def a5 (g : VExpr) (k n m : Nat) (q : VExpr) : List VExpr := [g, unary k, unary n, unary m, q]

theorem mem_ok {h : BitsHoles} (hr : RowsOk env h.allRows) {r}
    (hm : r ∈ h.allRows) : RowOk env r := hr r hm

theorem fx_ok {h : BitsHoles} (hr : RowsOk env h.allRows) :
    RowsOk env (h.fx.rows [gTy]) :=
  fun r hm => mem_ok hr (by simp [allRows, hm])

theorem argsS (hc : Closed env) (F : Op.AddFacts env) {h : BitsHoles} {g : VExpr}
    (hg : env.HasType 0 [] g gTy) (hr : RowsOk env h.allRows) {k n m : Nat} {q : VExpr}
    (hq : env.HasType 0 [] q (h.fx.ltH (h.fx.stE (unary n) (unary m)) (unary (k + 1)))) :
    Args env 0 h.S (a5 g k n m q) [] := by
  have R := h.fx.rows_ok [gTy] (fx_ok hr)
  have cmk := typed_closed hc R.mkTy
  have chm := typed_closed hc R.hmTy
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
  have nat1 : ∀ (as : List VExpr) j, instArgs as j natTy = natTy := fun as j => instArgs_const as j _ _
  have hP : Args env 0 [gTy] [g] [] := .cons hg .nil
  have a := (((hP.snoc rfl (X := natTy) (a := unary k) (by rw [nat1]; exact tU k)).snoc rfl (X := natTy)
    (a := unary n) (by rw [nat1]; exact tU n)).snoc rfl (X := natTy) (a := unary m) (by rw [nat1]; exact tU m)).snoc
    rfl (X := h.fx.ltH (h.fx.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))) (a := q) (by
      simpa [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), closed_inst cmk, closed_inst chm,
        closed_lift cmk, closed_lift chm, FixHoles.ltH, FixHoles.stE, ltT, natTy, unary, natSucc] using hq)
  simpa [S, a5] using a

theorem eqns_ok {h : BitsHoles} (hr : RowsOk env h.allRows) {T : TestTpl}
    {Δ : List VExpr} (hm : ∀ r ∈ T.eqnsΔ Δ, r ∈ h.allRows) : RowsOk env (T.eqnsΔ Δ) :=
  fun r h' => mem_ok hr (hm r h')

/-- T1 (`n = 0`): `dt` steps to C1's or T2's `dt` at the arguments extended by T1's `refl`. -/
theorem stepT1 (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    {h : BitsHoles} {g : VExpr} (hg : env.HasType 0 [] g gTy) (hr : RowsOk env h.allRows)
    {k n m : Nat} {q : VExpr} (hq : env.HasType 0 [] q (h.fx.ltH (h.fx.stE (unary n) (unary m)) (unary (k + 1))))
    (b : Bool) (hb : (n == 0) = b) :
    env.IsDefEq 0 [] (instArgs (a5 g k n m q) (a5 g k n m q).length h.t1.dt)
      (instArgs (a5 g k n m q ++ [instArgs (a5 g k n m q) (a5 g k n m q).length h.t1.rf])
        ((a5 g k n m q).length + 1) (cond b h.c1.dt h.t2.dt)) natTy ∧
    Args env 0 (h.S1 b) (a5 g k n m q ++ [instArgs (a5 g k n m q) (a5 g k n m q).length h.t1.rf]) [] := by
  have R := h.fx.rows_ok [gTy] (fx_ok hr)
  have A := argsS hc F hg hr hq
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
  have cq := typed_closed hc hq
  have cg := typed_closed hc hg
  have hT := eqns_ok hr (T := h.t1) (Δ := h.S) fun r hm => by simp [allRows, hm]
  have H := rowAt hc A (mem_ok hr (r := (h.S, h.t1.dc, natBeq (.bvar 2) (unary 0), boolTy))
    (by simp [allRows, rows]))
  have H' : env.IsDefEq 0 [] (instArgs (a5 g k n m q) (a5 g k n m q).length h.t1.dc)
      (natBeq (unary n) (unary 0)) boolTy := by
    simpa [a5, instArgs, VExpr.inst, instVar, natBeq, boolTy, closed_lift (cU _), closed_inst (cU _), closed_lift cq,
      closed_lift cg] using H
  have hd := H'.trans (G.beqU n 0)
  cases b
  · have hn : n ≠ 0 := by simpa using hb
    have hd' : env.IsDefEq 0 [] (instArgs (a5 g k n m q) (a5 g k n m q).length h.t1.dc) (boolV false) boolTy := by
      simpa [hn] using hd
    have ⟨h1, h2⟩ := h.t1.stepΔ hc R.boolT A hT (b := false) (rhs := h.t2.dt)
      (mem_ok hr (by simp [allRows, rows, S1])) hd'
    exact ⟨by simpa using h1, by simpa [S1] using h2⟩
  · have hn : n = 0 := by simpa using hb
    have hd' : env.IsDefEq 0 [] (instArgs (a5 g k n m q) (a5 g k n m q).length h.t1.dc) (boolV true) boolTy := by
      simpa [hn] using hd
    have ⟨h1, h2⟩ := h.t1.stepΔ hc R.boolT A hT (b := true) (rhs := h.c1.dt)
      (mem_ok hr (by simp [allRows, rows, S1])) hd'
    exact ⟨by simpa using h1, by simpa [S1] using h2⟩


/-- The arguments after T1 (`refl₁`) and after T2 (`refl₂`). -/
def a6 (h : BitsHoles) (g : VExpr) (k n m : Nat) (q : VExpr) : List VExpr :=
  a5 g k n m q ++ [instArgs (a5 g k n m q) (a5 g k n m q).length h.t1.rf]
def a7 (h : BitsHoles) (g : VExpr) (k n m : Nat) (q : VExpr) : List VExpr :=
  h.a6 g k n m q ++ [instArgs (h.a6 g k n m q) (h.a6 g k n m q).length h.t2.rf]

theorem a6_length (h : BitsHoles) g k n m q : (h.a6 g k n m q).length = 6 := by simp [a6, a5]
theorem a7_length (h : BitsHoles) g k n m q : (h.a7 g k n m q).length = 7 := by simp [a7, a6, a5]

/-- T2 (`m = 0`), under T1's else branch. -/
theorem stepT2 (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    {h : BitsHoles} {g : VExpr} (hr : RowsOk env h.allRows) {k n m : Nat} {q : VExpr}
    (A : Args env 0 (h.S1 false) (h.a6 g k n m q) []) (b : Bool) (hb : (m == 0) = b) :
    env.IsDefEq 0 [] (instArgs (h.a6 g k n m q) (h.a6 g k n m q).length h.t2.dt)
      (instArgs (h.a7 g k n m q) ((h.a6 g k n m q).length + 1) (cond b h.c2.dt h.tk.dt)) natTy ∧
    Args env 0 (h.S2 b) (h.a7 g k n m q) [] := by
  have R := h.fx.rows_ok [gTy] (fx_ok hr)
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
  have hT := eqns_ok hr (T := h.t2) (Δ := h.S1 false) fun r hm => by simp [allRows, hm]
  have H := rowAt hc A (mem_ok hr (r := (h.S1 false, h.t2.dc, natBeq (.bvar 2) (unary 0), boolTy))
    (by simp [allRows, rows]))
  have H' : env.IsDefEq 0 [] (instArgs (h.a6 g k n m q) (h.a6 g k n m q).length h.t2.dc)
      (natBeq (unary m) (unary 0)) boolTy := by
    simpa [a6, a5, instArgs, VExpr.inst, instVar, natBeq, boolTy, closed_lift (cU _), closed_inst (cU _)] using H
  have hd := H'.trans (G.beqU m 0)
  cases b
  · have hm : m ≠ 0 := by simpa using hb
    have hd' : env.IsDefEq 0 [] (instArgs (h.a6 g k n m q) (h.a6 g k n m q).length h.t2.dc) (boolV false)
        boolTy := by simpa [hm] using hd
    have ⟨h1, h2⟩ := h.t2.stepΔ hc R.boolT A hT (b := false) (rhs := h.tk.dt)
      (mem_ok hr (by simp [allRows, rows, S2])) hd'
    exact ⟨by simpa [a7] using h1, by simpa [S2, a7] using h2⟩
  · have hm : m = 0 := by simpa using hb
    have hd' : env.IsDefEq 0 [] (instArgs (h.a6 g k n m q) (h.a6 g k n m q).length h.t2.dc) (boolV true)
        boolTy := by simpa [hm] using hd
    have ⟨h1, h2⟩ := h.t2.stepΔ hc R.boolT A hT (b := true) (rhs := h.c2.dt)
      (mem_ok hr (by simp [allRows, rows, S2])) hd'
    exact ⟨by simpa [a7] using h1, by simpa [S2, a7] using h2⟩

/-- The discriminant `Bool.beq x true` of a test whose `x` computes to `c`, from the `Bool.beq false true` row. -/
theorem discBeq {h : BitsHoles} (hr : RowsOk env h.allRows)
    {x : VExpr} {c : Bool} (hx : env.IsDefEq 0 [] x (boolV c) boolTy) :
    env.IsDefEq 0 [] (FixHoles.boolBeq x (boolV true)) (boolV c) boolTy :=
  beqTrue (h.fx.rows_ok [gTy] (fx_ok hr)) (RowOk.sound (mem_ok hr
    (r := ([], FixHoles.boolBeq (boolV false) (boolV true), boolV false, boolTy)) (by simp [allRows, rows]))) hx

/-- `g a b` is a congruence in both Bool arguments. -/
theorem gApp {g a a' b b' : VExpr} (hg : env.HasType 0 [] g gTy) (ha : env.IsDefEq 0 [] a a' boolTy)
    (hb : env.IsDefEq 0 [] b b' boolTy) : env.IsDefEq 0 [] (app2V g a b) (app2V g a' b') boolTy := by
  simpa [app2V, gTy, boolTy, VExpr.inst] using VEnv.IsDefEq.appDF (.appDF hg ha) hb

/-- K's parity argument: `Nat.beq (n % 2) 1` computes to `decide (n % 2 = 1)`. -/
theorem parity (F : Op.AddFacts env) (G : Op.BeqFacts env) (D : Op.ModFacts env) (n : Nat) :
    env.IsDefEq 0 [] (natBeq (natMod (unary n) (unary 2)) (unary 1)) (boolV (decide (n % 2 = 1))) boolTy :=
  (NatFacts.app2 G.beq (D.eqn n 2) (unary_typed F.zero F.succ 1)).trans (G.beqU (n % 2) 1)

/-- A test's two leaves (C1, C2, K): its discriminant computes to `c`, and the branch rows give `rT`/`rE`, which
compute (at any reflects proof `r`) to `eT`/`eE`. -/
theorem leafC (hc : Closed env) {h : BitsHoles}
    (hr : RowsOk env h.allRows)
    {T : TestTpl} {Δ as : List VExpr} (A : Args env 0 Δ as []) (hT : ∀ r ∈ T.eqnsΔ Δ, r ∈ h.allRows)
    {c : Bool} (hd : env.IsDefEq 0 [] (instArgs as as.length T.dc) (boolV c) boolTy)
    {rT rE : VExpr} {eT eE : Nat}
    (hthen : (Δ ++ [T.rt.inst (boolV true)], .app (T.th.liftN 1) (.bvar 0), rT, natTy) ∈ h.allRows)
    (helse : (Δ ++ [T.rt.inst (boolV false)], .app (T.el.liftN 1) (.bvar 0), rE, natTy) ∈ h.allRows)
    (hiT : ∀ r, env.IsDefEq 0 [] (instArgs (as ++ [r]) (as.length + 1) rT) (unary eT) natTy)
    (hiE : ∀ r, env.IsDefEq 0 [] (instArgs (as ++ [r]) (as.length + 1) rE) (unary eE) natTy) :
    env.IsDefEq 0 [] (instArgs as as.length T.dt) (unary (if c then eT else eE)) natTy := by
  have R := h.fx.rows_ok [gTy] (fx_ok hr)
  cases c
  · have ⟨h1, _⟩ := T.stepΔ hc R.boolT A (eqns_ok hr hT) (b := false) (rhs := rE) (mem_ok hr helse) hd
    simpa using h1.trans (hiE _)
  · have ⟨h1, _⟩ := T.stepΔ hc R.boolT A (eqns_ok hr hT) (b := true) (rhs := rT) (mem_ok hr hthen) hd
    simpa using h1.trans (hiT _)

/-- K (the parity test), under T2's else branch: given the recursive call's value `v`, the leaves `r + r + 1` and
`r + r` compute as `Nat.bitwise.eq_1` says. -/
theorem stepK (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    (D : Op.ModFacts env) {h : BitsHoles} {g : VExpr} {gf : Bool → Bool → Bool} (hg : env.HasType 0 [] g gTy)
    (htr : ∀ x y, env.IsDefEq 0 [] (app2V g (boolV x) (boolV y)) (boolV (gf x y)) boolTy)
    (hr : RowsOk env h.allRows) {k n m : Nat} {q : VExpr}
    (A : Args env 0 (h.S2 false) (h.a7 g k n m q) []) {v : Nat}
    (hR : env.IsDefEq 0 [] (instArgs (h.a7 g k n m q) 7 h.R0) (unary v) natTy) :
    env.IsDefEq 0 [] (instArgs (h.a7 g k n m q) (h.a7 g k n m q).length h.tk.dt)
      (unary (if gf (decide (n % 2 = 1)) (decide (m % 2 = 1)) = true then v + v + 1 else v + v)) natTy := by
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
  have cg := typed_closed hc hg
  have H := rowAt hc A (mem_ok hr (r := (h.S2 false, h.tk.dc, FixHoles.boolBeq (app2V (.bvar 6)
    (natBeq (natMod (.bvar 4) (unary 2)) (unary 1)) (natBeq (natMod (.bvar 3) (unary 2)) (unary 1))) (boolV true),
    boolTy)) (by simp [allRows, rows]))
  have H' : env.IsDefEq 0 [] (instArgs (h.a7 g k n m q) (h.a7 g k n m q).length h.tk.dc)
      (FixHoles.boolBeq (app2V g (natBeq (natMod (unary n) (unary 2)) (unary 1))
        (natBeq (natMod (unary m) (unary 2)) (unary 1))) (boolV true)) boolTy := by
    simpa [a7, a6, a5, instArgs, VExpr.inst, instVar, natBeq, natMod, app2, app2V, FixHoles.boolBeq, boolV,
      boolTy, closed_lift (cU _), closed_inst (cU _), closed_lift cg, closed_inst cg] using H
  have hd := H'.trans (discBeq hr ((gApp hg (parity F G D n) (parity F G D m)).trans (htr _ _)))
  have e : ∀ r, instArgs (h.a7 g k n m q ++ [r]) ((h.a7 g k n m q).length + 1) h.R =
      instArgs (h.a7 g k n m q) 7 h.R0 := fun r => by
    simpa [R, a7_length] using instArgs_liftN_mid (h.a7 g k n m q) [r] 0 h.R0
  have add := fun {a a' b b'} (ha : env.IsDefEq 0 [] a a' natTy) (hb : env.IsDefEq 0 [] b b' natTy) =>
    NatFacts.app2 (c := ``Nat) F.add ha hb
  refine leafC hc hr A (fun r hm => by simp [allRows, hm]) hd
    (rT := natAdd (natAdd h.R h.R) (unary 1)) (rE := natAdd h.R h.R) (eT := v + v + 1) (eE := v + v)
    (by simp [allRows, rows, S2]) (by simp [allRows, rows, S2]) (fun r => ?_) (fun r => ?_)
  · simp only [natAdd, instArgs_app, instArgs_const, instArgs_closedE (cU 1), e]
    exact (add (add hR hR) (tU 1)).trans ((add (F.addU v v) (tU 1)).trans (F.addU (v + v) 1))
  · simp only [natAdd, instArgs_app, instArgs_const, e]
    exact (add hR hR).trans (F.addU v v)

/-- The certified rows give the bits body over the shared fix layer at `P = [g]` (`BitsBody`). -/
def toBitsBody (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    (Dv : Op.DivFacts env) (M : Op.ModFacts env) {h : BitsHoles} {g : VExpr} {gf : Bool → Bool → Bool} (hg : env.HasType 0 [] g gTy)
    (htr : ∀ x y, env.IsDefEq 0 [] (app2V g (boolV x) (boolV y)) (boolV (gf x y)) boolTy)
    (hr : RowsOk env h.allRows) :
    BitsBody env 0 (h.fx.toFixGo [gTy] [g] hc F (.cons hg .nil) (fx_ok hr)) gf where
  B k n m q := instArgs (a5 g k n m q) 5 h.t1.dt
  C1 k n m q := instArgs (h.a6 g k n m q) 6 h.c1.dt
  E1 k n m q := instArgs (h.a6 g k n m q) 6 h.t2.dt
  C2 k n m q := instArgs (h.a7 g k n m q) 7 h.c2.dt
  K k n m q := instArgs (h.a7 g k n m q) 7 h.tk.dt
  R k n m q := instArgs (h.a7 g k n m q) 7 h.R0
  iota k n m q hq := by
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have cmk := typed_closed hc (h.fx.rows_ok [gTy] (fx_ok hr)).mkTy
    have cq := typed_closed hc hq
    have cg := typed_closed hc hg
    have H := rowAt hc (argsS hc F hg hr hq) (mem_ok hr (r := (h.S, .app (.app (h.fx.F.liftN 4)
      (h.fx.stE (.bvar 2) (.bvar 1))) h.fx.recT, h.t1.dt, natTy)) (by simp [allRows, rows]))
    have mF : instArgs (a5 g k n m q) 5 (h.fx.F.liftN 4) = instArgs [g] 1 h.fx.F :=
      instArgs_liftN_mid [g] [unary k, unary n, unary m, q] 0 h.fx.F
    have b2 : instArgs (a5 g k n m q) 5 (.bvar 2) = unary n := by
      simp [a5, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    have b1 : instArgs (a5 g k n m q) 5 (.bvar 1) = unary m := by
      simp [a5, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    have l5 : (a5 g k n m q).length = 5 := rfl
    simp only [l5, instArgs_app, FixHoles.stE, instArgs_closedE cmk, mF, b2, b1, natTy, instArgs_const] at H
    exact H
  t1 k n m q hq := by
    have h1 := (stepT1 hc F G hg hr hq (n == 0) rfl).1
    have l5 : (a5 g k n m q).length = 5 := rfl
    cases hb : (n == 0) <;> simpa [hb, a6, l5] using h1
  c1 k m q hq := by
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have cg := typed_closed hc hg
    have A : Args env 0 (h.S1 true) (h.a6 g k 0 m q) [] := (stepT1 hc F G hg hr hq true rfl).2
    have H := rowAt hc A (mem_ok hr (r := (h.S1 true, h.c1.dc, FixHoles.boolBeq (app2V (.bvar 5) (boolV false)
      (boolV true)) (boolV true), boolTy)) (by simp [allRows, rows]))
    have H' : env.IsDefEq 0 [] (instArgs (h.a6 g k 0 m q) (h.a6 g k 0 m q).length h.c1.dc)
        (FixHoles.boolBeq (app2V g (boolV false) (boolV true)) (boolV true)) boolTy := by
      simpa [a6, a5, instArgs, VExpr.inst, instVar, app2V, FixHoles.boolBeq, boolV, boolTy, closed_lift (cU _),
        closed_inst (cU _), closed_lift cg, closed_inst cg] using H
    have r := leafC hc hr A (fun r hm => by simp [allRows, hm])
      (H'.trans (discBeq hr (htr false true))) (rT := .bvar 3) (rE := unary 0) (eT := m) (eE := 0)
      (by simp [allRows, rows]) (by simp [allRows, rows])
      (fun r => by simpa [a6, a5, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _),
        VEnv.HasType]
        using (tU m : env.HasType 0 [] (unary m) natTy))
      (fun r => by rw [instArgs_closedE (cU 0)]; exact tU 0)
    rwa [a6_length] at r
  t2 k n m q hq hn := by
    have A : Args env 0 (h.S1 false) (h.a6 g k n m q) [] :=
      (stepT1 hc F G hg hr hq false (by simpa using hn)).2
    have h1 := (stepT2 hc F G hr A (m == 0) rfl).1
    rw [a6_length] at h1
    cases hb : (m == 0) <;> simpa [hb] using h1
  c2 k n q hq hn := by
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have cg := typed_closed hc hg
    have A1 : Args env 0 (h.S1 false) (h.a6 g k n 0 q) [] :=
      (stepT1 hc F G hg hr hq false (by simpa using hn)).2
    have A : Args env 0 (h.S2 true) (h.a7 g k n 0 q) [] := (stepT2 hc F G hr A1 true rfl).2
    have H := rowAt hc A (mem_ok hr (r := (h.S2 true, h.c2.dc, FixHoles.boolBeq (app2V (.bvar 6) (boolV true)
      (boolV false)) (boolV true), boolTy)) (by simp [allRows, rows]))
    have H' : env.IsDefEq 0 [] (instArgs (h.a7 g k n 0 q) (h.a7 g k n 0 q).length h.c2.dc)
        (FixHoles.boolBeq (app2V g (boolV true) (boolV false)) (boolV true)) boolTy := by
      simpa [a7, a6, a5, instArgs, VExpr.inst, instVar, app2V, FixHoles.boolBeq, boolV, boolTy, closed_lift (cU _),
        closed_inst (cU _), closed_lift cg, closed_inst cg] using H
    have r := leafC hc hr A (fun r hm => by simp [allRows, hm])
      (H'.trans (discBeq hr (htr true false))) (rT := .bvar 5) (rE := unary 0) (eT := n) (eE := 0)
      (by simp [allRows, rows]) (by simp [allRows, rows])
      (fun r => by simpa [a7, a6, a5, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _),
        VEnv.HasType]
        using (tU n : env.HasType 0 [] (unary n) natTy))
      (fun r => by rw [instArgs_closedE (cU 0)]; exact tU 0)
    rwa [a7_length] at r
  kU k n m q v hq hn hm hR := by
    have A1 : Args env 0 (h.S1 false) (h.a6 g k n m q) [] :=
      (stepT1 hc F G hg hr hq false (by simpa using hn)).2
    have A : Args env 0 (h.S2 false) (h.a7 g k n m q) [] :=
      (stepT2 hc F G hr A1 false (by simpa using hm)).2
    have r := stepK hc F G M hg htr hr A hR
    rwa [a7_length] at r
  recR k n m q hq hn hm := by
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have Rw := h.fx.rows_ok [gTy] (fx_ok hr)
    have cmk := typed_closed hc Rw.mkTy
    have chm := typed_closed hc Rw.hmTy
    have A1 : Args env 0 (h.S1 false) (h.a6 g k n m q) [] :=
      (stepT1 hc F G hg hr hq false (by simpa using hn)).2
    have A : Args env 0 (h.S2 false) (h.a7 g k n m q) [] :=
      (stepT2 hc F G hr A1 false (by simpa using hm)).2
    have b4 : instArgs (h.a7 g k n m q) 7 (.bvar 4) = unary n := by
      simp [a7, a6, a5, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    have b3 : instArgs (h.a7 g k n m q) 7 (.bvar 3) = unary m := by
      simp [a7, a6, a5, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
    have l7 : (h.a7 g k n m q).length = 7 := a7_length h g k n m q
    have Hk := rowAt hc A (mem_ok hr (r := (h.S2 false, h.kp, h.kp, h.fx.ltH (h.fx.stE (natDiv (.bvar 4)
      (unary 2)) (natDiv (.bvar 3) (unary 2))) (.bvar 4))) (by simp [allRows, rows]))
    simp only [l7, FixHoles.ltH, FixHoles.stE, ltT, natDiv, app2, natTy, instArgs_app, instArgs_const,
      instArgs_closedE cmk, instArgs_closedE chm, instArgs_closedE (cU 2), b4, b3] at Hk
    have mR : instArgs (h.a7 g k n m q) 7 (h.fx.recT.liftN 2) = instArgs (a5 g k n m q) 5 h.fx.recT :=
      instArgs_liftN_mid (a5 g k n m q) [instArgs (a5 g k n m q) (a5 g k n m q).length h.t1.rf,
        instArgs (h.a6 g k n m q) (h.a6 g k n m q).length h.t2.rf] 0 h.fx.recT
    have hX1 := Dv.eqn (U := 0) (Γ := []) n 2
    have hX2 := Dv.eqn (U := 0) (Γ := []) m 2
    obtain ⟨_, _, hcall⟩ := (h.fx.toFixGo [gTy] [g] hc F (.cons hg .nil) (fx_ok hr)).recCall k n m q _ _ _ hq
      hX1.hasType.1 hX2.hasType.1 Hk
    refine ⟨_, _, _, hX1, hX2, Hk, ?_⟩
    have e : instArgs (h.a7 g k n m q) 7 h.R0 = .app (.app (instArgs (a5 g k n m q) 5 h.fx.recT)
        (h.fx.stE (natDiv (unary n) (unary 2)) (natDiv (unary m) (unary 2)))) (instArgs (h.a7 g k n m q) 7 h.kp) := by
      simp only [R0, instArgs_app, mR, FixHoles.stE, natDiv, app2, instArgs_const, instArgs_closedE cmk,
        instArgs_closedE (cU 2), b4, b3]
    rw [e]
    exact hcall.hasType.1

/-- One operation computes on numerals, `op n m ≡ Nat.bitwise gf n m`: its rows, the bitwise entry row, and the
fix layer's entry with the body. -/
theorem bitsOpU (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    (Dv : Op.DivFacts env) (M : Op.ModFacts env) {h : BitsHoles} (hr : RowsOk env h.allRows) {op : Name} {g : VExpr}
    {gf : Bool → Bool → Bool} (ho : RowsOk env (opRows op g gf)) (n m : Nat) :
    env.IsDefEq 0 [] (app2 op (unary n) (unary m)) (unary (Nat.bitwise gf n m)) natTy := by
  have mo : ∀ {r}, r ∈ opRows op g gf → RowOk env r := fun hm => ho _ hm
  have hg : env.HasType 0 [] g gTy := RowOk.sound (mo (r := ([], g, g, gTy)) (by simp [opRows]))
  have htr : ∀ x y, env.IsDefEq 0 [] (app2V g (boolV x) (boolV y)) (boolV (gf x y)) boolTy := fun x y =>
    RowOk.sound (mo (r := ([], app2V g (boolV x) (boolV y), boolV (gf x y), boolTy))
      (by cases x <;> cases y <;> simp [opRows]))
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
  have cg := typed_closed hc hg
  have cmk := typed_closed hc (h.fx.rows_ok [gTy] (fx_ok hr)).mkTy
  have e := (h.fx.toFixEntry [gTy] [g] hc F G (.cons hg .nil) (fx_ok hr)).entryU (Nat.bitwise gf)
    (toBitsBody hc F G Dv M hg htr hr).bodyU n m
  have H1 := rowAt hc (FixHoles.args2 [] [] F .nil n m) (mo (r := ([natTy, natTy], app2 op (.bvar 1) (.bvar 0),
    app2V (.app (.const ``Nat.bitwise []) g) (.bvar 1) (.bvar 0), natTy)) (by simp [opRows]))
  simp [instArgs, VExpr.inst, instVar, app2, app2V, natTy, closed_lift (cU _), closed_inst (cU _), closed_lift cg,
    closed_inst cg] at H1
  have H2 := rowAt hc (FixHoles.args2 [gTy] [g] F (.cons hg .nil) n m) (mem_ok hr (r := ([gTy, natTy, natTy],
    app2V (.app (.const ``Nat.bitwise []) (.bvar 2)) (.bvar 1) (.bvar 0),
    .app (h.fx.fix.liftN 2) (h.fx.stE (.bvar 1) (.bvar 0)), natTy)) (by simp [allRows, rows]))
  have mfx : instArgs [g, unary n, unary m] 3 (h.fx.fix.liftN 2) = instArgs [g] 1 h.fx.fix :=
    instArgs_liftN_mid [g] [unary n, unary m] 0 h.fx.fix
  have v2 : instArgs [g, unary n, unary m] 3 (.bvar 2) = g := by
    simp [instArgs, VExpr.inst, instVar, closed_lift cg, closed_inst cg]
  have v1 : instArgs [g, unary n, unary m] 3 (.bvar 1) = unary n := by
    simp [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
  have v0 : instArgs [g, unary n, unary m] 3 (.bvar 0) = unary m := by
    simp [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _)]
  simp only [List.singleton_append, List.length_cons, List.length_nil, Nat.reduceAdd, instArgs_app, instArgs_const,
    app2V, FixHoles.stE, instArgs_closedE cmk, mfx, v0, v1, v2, natTy] at H2
  exact H1.trans (H2.trans e)
end BitsHoles

/-- The bits family's certificate: the three constants' types, the shared and body rows, and each operation's rows
(its Bool function's typing and truth table, and `op ≡ Nat.bitwise g`). -/
def certifyBits (env : VEnv) (cv : Conv) (h : BitsHoles) : Bool :=
  constIs env ``Nat.land natFn2 && constIs env ``Nat.lor natFn2 && constIs env ``Nat.xor natFn2 &&
    h.allRows.all (checkRow env cv) && (BitsHoles.opRows ``Nat.land h.gAnd and).all (checkRow env cv) &&
    (BitsHoles.opRows ``Nat.lor h.gOr or).all (checkRow env cv) &&
    (BitsHoles.opRows ``Nat.xor h.gXor bne).all (checkRow env cv)

theorem certifyBits_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : NatFacts env)
    (G : NatFacts2 env) (Dv : NatFactsDiv env) {h : BitsHoles} (hb : certifyBits env cv h = true) :
    NatFactsBits env := by
  simp only [certifyBits, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨hA, hO⟩, hX⟩, hr⟩, ha⟩, ho⟩, hx⟩ := hb
  have hL : ∀ c a b, (app2 c (unary a) (unary b)).instL [] = app2 c (unary a) (unary b) := by
    simp [app2, VExpr.instL, unary_instL]
  have B := @BitsHoles.bitsOpU env hc F.toAdd (NatFacts2.toBeq F G) Dv.toDiv Dv.toMod h (RowsOk.of_check hcv hr)
  exact ⟨constIs_sound hA rfl, constIs_sound hO rfl, constIs_sound hX rfl,
    fun a b => lift0 hc (hL _ a b) (unary_instL _ _) (B (RowsOk.of_check hcv ha) a b),
    fun a b => lift0 hc (hL _ a b) (unary_instL _ _) (B (RowsOk.of_check hcv ho) a b),
    fun a b => lift0 hc (hL _ a b) (unary_instL _ _) (B (RowsOk.of_check hcv hx) a b)⟩

/-- One bitwise operation's certificate (each operation at its own closure): its type, the shared rows,
and its own rows. -/
def certifyBitsOp (env : VEnv) (cv : Conv) (h : BitsHoles) (op : Name) (g : VExpr) (gf : Bool → Bool → Bool) :
    Bool :=
  constIs env op natFn2 && (h.allRows ++ BitsHoles.opRows op g gf).all (checkRow env cv)

/-- One bitwise operation's facts from its rows held semantically: the shared rows (`h.allRows`, which may be proved
at a smaller closure and lifted, `RowsOk.mono`) and its own rows. -/
theorem bitsOp_rows_sound (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env) (Dv : Op.DivFacts env)
    (M : Op.ModFacts env) {h : BitsHoles} {op : Name} {g : VExpr} {gf : Bool → Bool → Bool}
    (hA : constIs env op natFn2 = true) (hr : RowsOk env h.allRows) (ho : RowsOk env (BitsHoles.opRows op g gf)) :
    Op.BinFacts env op (Nat.bitwise gf) := by
  have hL : ∀ a b, (app2 op (unary a) (unary b)).instL [] = app2 op (unary a) (unary b) := by
    simp [app2, VExpr.instL, unary_instL]
  exact ⟨constIs_sound hA rfl,
    fun a b => lift0 hc (hL a b) (unary_instL _ _) (BitsHoles.bitsOpU hc F G Dv M hr ho a b)⟩

theorem certifyBitsOp_sound {cv : Conv} (hcv : cv.Sound env) (hc : Closed env) (F : Op.AddFacts env)
    (G : Op.BeqFacts env) (Dv : Op.DivFacts env) (M : Op.ModFacts env) {h : BitsHoles} {op : Name} {g : VExpr}
    {gf : Bool → Bool → Bool} (hb : certifyBitsOp env cv h op g gf = true) : Op.BinFacts env op (Nat.bitwise gf) := by
  simp only [certifyBitsOp, Bool.and_eq_true, List.all_append] at hb
  obtain ⟨hA, hr, ho⟩ := hb
  exact bitsOp_rows_sound hc F G Dv M hA (RowsOk.of_check hcv hr) (RowsOk.of_check hcv ho)

end Soulgem.SpecK.NatOps
