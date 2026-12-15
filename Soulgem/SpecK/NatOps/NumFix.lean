import Soulgem.SpecK.NatOps.NumEntry

/-! The shared numeral-family layers (a file that this repository does not hold §7, draft 2): tests over any
telescope (`TestTpl.testDΔ`; NumEntry's `testD` is its instance at `Δ2 = [Nat, Nat]`), and the fix layer for
functions compiled through `WellFounded.Nat.fix` over the PSigma state with measure `h ⟨n, m⟩ ≡ n` (bits, gcd).
Every hypothesis is a definitional equality or typing that a family discharges from certified rows. -/

namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr VEnv

variable {env : VEnv}

theorem Args.length {U : Nat} {D as R : List VExpr} (h : Args env U D as R) : as.length + R.length = D.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp [Ctx.instOut_length] at ih ⊢; omega

/-- One more binder left free: its type has the arguments substituted. -/
theorem Args.snocR {U : Nat} {D as R : List VExpr} (h : Args env U D as R) (hR : R = []) (X : VExpr) :
    Args env U (D ++ [X]) as [instArgs as D.length X] := by
  induction h generalizing X with
  | nil => subst hR; simp [instArgs]; exact .nil
  | @cons D as R a A ha _ ih =>
    refine .cons ha ?_
    have := ih hR (X.inst a D.length)
    simpa [List.reverse_append, Ctx.instOut, Ctx.instOut_length, instArgs] using this

/-- One more binder, given an argument at its substituted type. -/
theorem Args.snoc {U : Nat} {D as R : List VExpr} (h : Args env U D as R) (hR : R = []) {X a : VExpr}
    (ha : env.HasType U [] a (instArgs as D.length X)) : Args env U (D ++ [X]) (as ++ [a]) [] := by
  induction h generalizing X with
  | nil => subst hR; exact .cons (by simpa [instArgs] using ha) .nil
  | @cons D as R a0 A h0 _ ih =>
    refine .cons h0 ?_
    have := ih hR (X := X.inst a0 D.length) (by simpa [instArgs, Ctx.instOut_length] using ha)
    simpa [List.reverse_append, Ctx.instOut, Ctx.instOut_length] using this

theorem instArgs_snoc_bvar0 (r : VExpr) : ∀ as : List VExpr, instArgs (as ++ [r]) (as.length + 1) (.bvar 0) = r
  | [] => by simp [instArgs, VExpr.inst, instVar]
  | a :: as => by
    simp only [List.cons_append, instArgs, List.length_cons, Nat.add_sub_cancel]
    have : (VExpr.bvar 0).inst a (as.length + 1) = .bvar 0 := by simp [VExpr.inst, instVar]
    rw [this]; exact instArgs_snoc_bvar0 r as

/-- The seven rows of one test, open in `Δ` (outermost first). `TestTpl.eqns` is `eqnsΔ Δ2`. -/
def TestTpl.eqnsΔ (T : TestTpl) (Δ : List VExpr) : List (List VExpr × VExpr × VExpr × VExpr) :=
  [(Δ, T.dt, .app (T.cs.inst T.dc) T.rf, natTy),
   (Δ ++ [boolTy], T.cs, T.cs, .forallE T.rt natTy),
   (Δ ++ [boolTy], .forallE T.rt natTy, .forallE T.rt natTy, .sort T.v),
   (Δ ++ [boolTy], T.rt, T.rt, .sort T.w),
   (Δ, T.rf, T.rf, T.rt.inst T.dc),
   (Δ ++ [T.rt.inst (boolV true)], .app ((T.cs.inst (boolV true)).liftN 1) (.bvar 0), .app (T.th.liftN 1) (.bvar 0), natTy),
   (Δ ++ [T.rt.inst (boolV false)], .app ((T.cs.inst (boolV false)).liftN 1) (.bvar 0), .app (T.el.liftN 1) (.bvar 0), natTy)]

/-- `testD` over any telescope `Δ` at closed arguments `as` (BITS-1). -/
theorem TestTpl.testDΔ (T : TestTpl) (hc : Closed env)
    (hB : env.HasType 0 [] boolTy (.sort (.succ .zero))) {Δ as : List VExpr} (hA : Args env 0 Δ as [])
    (hT : RowsOk env (T.eqnsΔ Δ)) :
    TestD env 0 T.v T.w (instArgs as as.length T.dt) (instArgs as as.length T.th) (instArgs as as.length T.el)
      (instArgs as as.length T.dc) (instArgs as as.length T.rf)
      (fun d => (instArgs as (as.length + 1) T.cs).inst d) (fun d => (instArgs as (as.length + 1) T.rt).inst d) := by
  simp only [RowsOk, TestTpl.eqnsΔ, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hT
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hT
  have hn : Δ.length = as.length := by have := hA.length; simp at this; omega
  have aB : Args env 0 (Δ ++ [boolTy]) as [boolTy] := by
    simpa [boolTy, instArgs_const] using Args.snocR hA rfl boolTy
  have cB : CtxClosed [boolTy] := ⟨trivial, trivial⟩
  have cite := fun {l r T'} (H : env.IsDefEq 0 (Δ ++ [boolTy]).reverse l r T') => by
    have H1 := citeN hc aB H
    simp only [List.length_append, List.length_cons, List.length_nil, hn, List.reverse_cons,
      List.reverse_nil, List.nil_append] at H1
    exact H1
  have cite0 := fun {l r T'} (H : env.IsDefEq 0 Δ.reverse l r T') => by
    have H1 := citeN hc hA H
    simp only [hn, List.reverse_nil] at H1
    exact H1
  have hrt : env.HasType 0 [boolTy] (instArgs as (as.length + 1) T.rt) (.sort T.w) := by
    simpa [VEnv.HasType, instArgs_sort] using cite (RowOk.sound e4)
  have crt : (instArgs as (as.length + 1) T.rt).inst (.bvar 0) = instArgs as (as.length + 1) T.rt :=
    inst_bvar0_self (IsDefEq.closedN' hc hrt cB).1
  have hcs : env.HasType 0 [boolTy] (instArgs as (as.length + 1) T.cs)
      (.forallE (instArgs as (as.length + 1) T.rt) natTy) := by
    have H := cite (RowOk.sound e2)
    rw [instArgs_forallE _ _ _ _ (by omega)] at H
    simpa [VEnv.HasType, natTy, instArgs_const] using H
  have ccs : (instArgs as (as.length + 1) T.cs).inst (.bvar 0) = instArgs as (as.length + 1) T.cs :=
    inst_bvar0_self (IsDefEq.closedN' hc hcs cB).1
  have iota : ∀ (bb : Bool) (br : VExpr),
      RowOk env (Δ ++ [T.rt.inst (boolV bb)], .app ((T.cs.inst (boolV bb)).liftN 1) (.bvar 0),
        .app (br.liftN 1) (.bvar 0), natTy) →
      ∀ r, env.HasType 0 [] r ((instArgs as (as.length + 1) T.rt).inst (boolV bb)) →
      env.IsDefEq 0 [] (.app ((instArgs as (as.length + 1) T.cs).inst (boolV bb)) r)
        (.app (instArgs as as.length br) r) natTy := by
    intro bb br hrow r hr
    have hr' : env.HasType 0 [] r (instArgs as Δ.length (T.rt.inst (boolV bb))) := by
      rw [hn, instArgs_inst0 _ _ _ _ (by omega)]; simpa [instArgs_const, boolV] using hr
    have H := citeN hc (Args.snoc hA rfl hr') (RowOk.sound hrow)
    have m := fun e => instArgs_liftN_mid as [r] 0 e
    simp only [List.length_append, List.length_cons, List.length_nil, hn, instArgs_app, List.reverse_nil,
      Nat.add_zero] at H m
    rw [m, m, instArgs_snoc_bvar0, instArgs_inst0 _ _ _ _ (by omega)] at H
    simpa [instArgs_const, natTy, boolV] using H
  exact
  { boolSort := hB
    unf := by
      have H := cite0 (RowOk.sound e1)
      rw [instArgs_app, instArgs_inst0 _ _ _ _ (by omega)] at H
      simpa [instArgs_const, natTy] using H
    csTy := by simpa only [ccs, crt] using hcs
    famTy := by
      have H := cite (RowOk.sound e3)
      rw [instArgs_forallE _ _ _ _ (by omega)] at H
      simpa [VEnv.HasType, natTy, instArgs_const, instArgs_sort, crt] using H
    rflFam := by simpa only [crt] using hrt
    csSub := fun d => by simp only [ccs]
    rflSub := fun d => by simp only [crt]
    reflTy := by
      have H := cite0 (RowOk.sound e5)
      rw [instArgs_inst0 _ _ _ _ (by omega)] at H
      exact H
    iotaT := iota true T.th e6
    iotaE := iota false T.el e7 }

/-! ## Layer 1: the shared fix layer (bits and gcd), over the PSigma state with measure `h ⟨n, m⟩ ≡ n`.
Every hypothesis is a row or a congruence the real code derives; the fuel induction is the
meta proof. `go E x p` is `WellFounded.Nat.fix.go h F` at fuel `E`, state `x`, proof `p : h x < E`. -/

structure FixGo (env : VEnv) (U : Nat) where
  go : VExpr → VExpr → VExpr → VExpr
  lt : VExpr → VExpr → VExpr
  st : Nat → Nat → VExpr
  F : VExpr
  /-- the recursive function at fuel `E` below state `x` with fuel proof `q`:
  `fun y hy => go E y (lt_of_lt_of_le hy (le_of_lt_succ q))`, `hy : h y < h x` (the compiled `go`'s
  succ case) -/
  recF : VExpr → Nat → Nat → VExpr → VExpr
  /-- Nat.rec's succ step at a numeral fuel (row: `go h F (succ K) x q ≡ F x (rec K x q)`, open in K x q) -/
  stepEq : ∀ k n m q, env.HasType U [] q (lt (st n m) (unary (k + 1))) →
    env.IsDefEq U [] (go (unary (k + 1)) (st n m) q) (.app (.app F (st n m)) (recF (unary k) n m q)) natTy
  /-- the state at any `Nat` terms (the bodies' recursive calls pass `⟨n / 2, m / 2⟩`, `⟨n % m, m⟩` unevaluated) -/
  stX : VExpr → VExpr → VExpr
  st_eq : ∀ n m, st n m = stX (unary n) (unary m)
  /-- the recursive function applied (beta, row open in K x q y p; the proof it passes on is retyped below the fuel) -/
  recCall : ∀ k n m q X1 X2 p, env.HasType U [] q (lt (st n m) (unary (k + 1))) → env.HasType U [] X1 natTy →
    env.HasType U [] X2 natTy → env.HasType U [] p (lt (stX X1 X2) (unary n)) →
    ∃ p', env.HasType U [] p' (lt (stX X1 X2) (unary k)) ∧
    env.IsDefEq U [] (.app (.app (recF (unary k) n m q) (stX X1 X2)) p) (go (unary k) (stX X1 X2) p') natTy
  /-- `go` at fuel `k` is a congruence in the state (its proof argument retyped along) -/
  goCong : ∀ k X1 X2 X1' X2' p, env.IsDefEq U [] X1 X1' natTy → env.IsDefEq U [] X2 X2' natTy →
    env.HasType U [] p (lt (stX X1 X2) (unary k)) → env.HasType U [] p (lt (stX X1' X2') (unary k)) ∧
    env.IsDefEq U [] (go (unary k) (stX X1 X2) p) (go (unary k) (stX X1' X2') p) natTy

namespace FixGo
variable {U : Nat} (D : FixGo env U)

/-- What the body must show: `F x (rec K x q) ≡ spec x`, given `go` at the step's fuel `k` below the measure. -/
def Body (spec : Nat → Nat → Nat) : Prop :=
  ∀ k n m q, n < k + 1 → env.HasType U [] q (D.lt (D.st n m) (unary (k + 1))) →
    (∀ n' m' p, n' < k → env.HasType U [] p (D.lt (D.st n' m') (unary k)) →
      env.IsDefEq U [] (D.go (unary k) (D.st n' m') p) (unary (spec n' m')) natTy) →
    env.IsDefEq U [] (.app (.app D.F (D.st n m)) (D.recF (unary k) n m q)) (unary (spec n m)) natTy

/-- Fuel induction: the body, given the recursive calls at smaller measure, computes `spec` at the state. -/
theorem fixU (spec : Nat → Nat → Nat) (body : D.Body spec) :
    ∀ k n m q, n < k → env.HasType U [] q (D.lt (D.st n m) (unary k)) →
      env.IsDefEq U [] (D.go (unary k) (D.st n m) q) (unary (spec n m)) natTy
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, n, m, q, h, hq =>
    (D.stepEq k n m q hq).trans <| body k n m q h hq fun n' m' p hn hp => fixU spec body k n' m' p hn hp

/-- In a body: a recursive call at state terms computing to `⟨n', m'⟩` below the measure computes `spec n' m'`. -/
theorem callU {spec : Nat → Nat → Nat} {k n m q X1 X2 p n' m'} (hk : n < k + 1)
    (hq : env.HasType U [] q (D.lt (D.st n m) (unary (k + 1))))
    (ih : ∀ n' m' p, n' < k → env.HasType U [] p (D.lt (D.st n' m') (unary k)) →
      env.IsDefEq U [] (D.go (unary k) (D.st n' m') p) (unary (spec n' m')) natTy) (hn : n' < n)
    (h1 : env.IsDefEq U [] X1 (unary n') natTy) (h2 : env.IsDefEq U [] X2 (unary m') natTy)
    (hp : env.HasType U [] p (D.lt (D.stX X1 X2) (unary n))) :
    env.IsDefEq U [] (.app (.app (D.recF (unary k) n m q) (D.stX X1 X2)) p) (unary (spec n' m')) natTy := by
  obtain ⟨p', hp', hc⟩ := D.recCall k n m q X1 X2 p hq h1.hasType.1 h2.hasType.1 hp
  obtain ⟨hp'', hg⟩ := D.goCong k X1 X2 _ _ p' h1 h2 hp'
  have := ih n' m' p' (by omega) (by rw [D.st_eq]; exact hp'')
  rw [D.st_eq] at this
  exact hc.trans (hg.trans this)

end FixGo

/-- The entry: `fix h F ⟨n, m⟩ ≡ go (eager (h ⟨n,m⟩ + 1)) ⟨n, m⟩ pf` (row), the fuel computed to `n + 1` (eager's
test + the `h ⟨n,m⟩ + 1 ≡ succ n` row), and go congruent in its fuel with the proof retyped (derived: appDF + defeq of
`lt`). -/
structure FixEntry (env : VEnv) (U : Nat) (D : FixGo env U) where
  fixE : VExpr → VExpr
  fuelE : Nat → Nat → VExpr
  pf : Nat → Nat → VExpr
  unf : ∀ n m, env.IsDefEq U [] (fixE (D.st n m)) (D.go (fuelE n m) (D.st n m) (pf n m)) natTy
  pfTy : ∀ n m, env.HasType U [] (pf n m) (D.lt (D.st n m) (fuelE n m))
  fuelU : ∀ n m, env.IsDefEq U [] (fuelE n m) (unary (n + 1)) natTy
  fuelCong : ∀ E E' n m p, env.IsDefEq U [] E E' natTy → env.HasType U [] p (D.lt (D.st n m) E) →
    env.IsDefEq U [] (D.go E (D.st n m) p) (D.go E' (D.st n m) p) natTy ∧ env.HasType U [] p (D.lt (D.st n m) E')

theorem FixEntry.entryU {U : Nat} {D : FixGo env U} (E : FixEntry env U D) (spec : Nat → Nat → Nat)
    (body : D.Body spec) (n m : Nat) : env.IsDefEq U [] (E.fixE (D.st n m)) (unary (spec n m)) natTy :=
  have ⟨hc, hp⟩ := E.fuelCong _ _ n m _ (E.fuelU n m) (E.pfTy n m)
  (E.unf n m).trans <| hc.trans (D.fixU spec body (n + 1) n m _ (Nat.lt_succ_self n) hp)

/-- eager at a numeral: `eager k ≡ k`, both branches of its (non-dependent) test being `k` (rows: eager unfold, test,
iota, branch). -/
theorem eagerU {U : Nat} {v w : VLevel} {dite t e disc refl eg : VExpr} {cs rflT : VExpr → VExpr} {k : Nat}
    (T : TestD env U v w dite t e disc refl cs rflT) (hunf : env.IsDefEq U [] eg dite natTy)
    (hd : env.IsDefEq U [] disc (boolV true) boolTy)
    (ht : env.IsDefEq U [] (.app t refl) (unary k) natTy) : env.IsDefEq U [] eg (unary k) natTy := by
  have h := T.testU hd
  simp only [Bool.cond_true] at h
  exact hunf.trans (h.trans ht)

/-! ## The fix layer from rows (a file that this repository does not hold §11)
The holes come from Gen (untrusted); every fact used below is a checked row cited at numerals by `citeN`. `P` is the
parameter telescope (bits `[g]`, gcd `[]`) and `ps` its arguments. -/

theorem instArgs_closedE {e : VExpr} (h : e.ClosedN) : ∀ (as : List VExpr) (n : Nat), instArgs as n e = e
  | [], _ => rfl
  | _ :: as, _ => by simp only [instArgs, h.instN_eq (Nat.zero_le _)]; exact instArgs_closedE h as _

theorem instArgs_append : ∀ (as bs : List VExpr) (n : Nat) (e : VExpr),
    instArgs (as ++ bs) n e = instArgs bs (n - as.length) (instArgs as n e)
  | [], _, _, _ => by simp [instArgs]
  | _ :: as, bs, n, e => by
    simp only [List.cons_append, instArgs, List.length_cons]; rw [instArgs_append]; congr 1; omega

theorem instArgs_bvar_lt : ∀ (as : List VExpr) (n i : Nat), i + as.length < n → instArgs as n (.bvar i) = .bvar i
  | [], _, _, _ => rfl
  | _ :: as, n, i, h => by
    simp only [List.length_cons] at h
    simp only [instArgs, VExpr.inst, instVar, show i < n - 1 by omega, if_true]
    exact instArgs_bvar_lt as _ i (by omega)

theorem instArgs_tail (ps bs : List VExpr) (n i : Nat) (hn : n = ps.length + bs.length) (hi : i < bs.length) :
    instArgs (ps ++ bs) n (.bvar i) = instArgs bs bs.length (.bvar i) := by
  rw [instArgs_append, instArgs_bvar_lt ps n i (by omega)]; congr 1; omega

theorem closed_lift {e : VExpr} (h : e.ClosedN) (n j : Nat) : e.liftN n j = e := h.liftN_eq (Nat.zero_le _)
theorem closed_inst {e : VExpr} (h : e.ClosedN) (a : VExpr) (j : Nat) : e.inst a j = e := h.instN_eq (Nat.zero_le _)

namespace FixHoles
variable (h : FixHoles)

def stE (a b : VExpr) : VExpr := .app (.app h.pmk a) b
def ltH (x E : VExpr) : VExpr := ltT (.app h.hm x) E
/-- `@LT.lt Nat instLTNat`: `ltT a n = ltC a n` varies in both arguments by `appDF` (BITS12-3). -/
def ltC : VExpr := .app (.app (.const ``LT.lt [.zero]) natTy) (.const ``instLTNat [])
def app3 (f a b c : VExpr) : VExpr := .app (.app (.app f a) b) c
def goTy : VExpr := .forallE natTy (.forallE h.al (.forallE (h.ltH (.bvar 0) (.bvar 1)) natTy))
def boolBeq (a b : VExpr) : VExpr := .app (.app (.const ``Bool.beq []) a) b

/-- The rows (§11 table, revised: states are `mk n m` with `n m` telescope variables, so the measure reduces inside the
checker and the trusted side never converts a proof's type), Δ outermost first. -/
def rows (P : List VExpr) : List (List VExpr × VExpr × VExpr × VExpr) :=
  let KNMQ : List VExpr := [natTy, natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))]
  let NMP : List VExpr := [natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (.bvar 4)]
  [([], h.al, h.al, .sort (.succ .zero)),
   ([], h.pmk, h.pmk, .forallE natTy (.forallE natTy h.al)),
   ([], h.hm, h.hm, .forallE h.al natTy),
   ([], h.eg, h.eg, .forallE natTy natTy),
   ([natTy, natTy], ltT (.bvar 1) (.bvar 0), ltT (.bvar 1) (.bvar 0), .sort .zero),
   (P, h.go, h.go, h.goTy),
   (P ++ KNMQ, app3 (h.go.liftN 4) (natSucc (.bvar 3)) (h.stE (.bvar 2) (.bvar 1)) (.bvar 0),
     .app (.app (h.F.liftN 4) (h.stE (.bvar 2) (.bvar 1))) h.recT, natTy),
   (P ++ KNMQ ++ NMP, .app (.app (h.recT.liftN 3) (h.stE (.bvar 2) (.bvar 1))) (.bvar 0),
     app3 (h.go.liftN 7) (.bvar 6) (h.stE (.bvar 2) (.bvar 1)) h.recP, natTy),
   (P ++ KNMQ ++ NMP, h.recP, h.recP, h.ltH (h.stE (.bvar 2) (.bvar 1)) (.bvar 6)),
   (P ++ [natTy, natTy], .app (h.fix.liftN 2) (h.stE (.bvar 1) (.bvar 0)),
     app3 (h.go.liftN 2) (.app h.eg (natSucc (.bvar 1))) (h.stE (.bvar 1) (.bvar 0)) h.pf, natTy),
   (P ++ [natTy, natTy], h.pf, h.pf, h.ltH (h.stE (.bvar 1) (.bvar 0)) (.app h.eg (natSucc (.bvar 1)))),
   ([natTy], .app h.eg (.bvar 0), h.eagerT.dt, natTy),
   ([natTy], h.eagerT.dc, boolBeq (natBeq (.bvar 0) (.bvar 0)) (boolV true), boolTy),
   ([natTy, h.eagerT.rt.inst (boolV true)], .app (h.eagerT.th.liftN 1) (.bvar 0), .bvar 1, natTy),
   ([], boolBeq (boolV true) (boolV true), boolV true, boolTy),
   ([], natTy, natTy, .sort (.succ .zero)),
   ([], boolTy, boolTy, .sort (.succ .zero)),
   ([boolTy], boolBeq (.bvar 0) (boolV true), boolBeq (.bvar 0) (boolV true), boolTy),
   ([], ltC, ltC, .forallE natTy (.forallE natTy (.sort .zero)))] ++ h.eagerT.eqnsΔ [natTy]

variable {env : VEnv} (P ps : List VExpr)

/-- The rows as facts. -/
structure RowsOK (env : VEnv) (h : FixHoles) (P : List VExpr) : Prop where
  alTy : env.IsDefEq 0 [] h.al h.al (.sort (.succ .zero))
  mkTy : env.IsDefEq 0 [] h.pmk h.pmk (.forallE natTy (.forallE natTy h.al))
  hmTy : env.IsDefEq 0 [] h.hm h.hm (.forallE h.al natTy)
  egTy : env.IsDefEq 0 [] h.eg h.eg (.forallE natTy natTy)
  ltTy : env.IsDefEq 0 [natTy, natTy] (ltT (.bvar 1) (.bvar 0)) (ltT (.bvar 1) (.bvar 0)) (.sort .zero)
  goTy : env.IsDefEq 0 P.reverse h.go h.go h.goTy
  step : env.IsDefEq 0 (P ++ [natTy, natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))]).reverse
    (app3 (h.go.liftN 4) (natSucc (.bvar 3)) (h.stE (.bvar 2) (.bvar 1)) (.bvar 0))
    (.app (.app (h.F.liftN 4) (h.stE (.bvar 2) (.bvar 1))) h.recT) natTy
  call : env.IsDefEq 0 (P ++ [natTy, natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))] ++
      [natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (.bvar 4)]).reverse
    (.app (.app (h.recT.liftN 3) (h.stE (.bvar 2) (.bvar 1))) (.bvar 0))
    (app3 (h.go.liftN 7) (.bvar 6) (h.stE (.bvar 2) (.bvar 1)) h.recP) natTy
  recPTy : env.IsDefEq 0 (P ++ [natTy, natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))] ++
      [natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (.bvar 4)]).reverse h.recP h.recP
    (h.ltH (h.stE (.bvar 2) (.bvar 1)) (.bvar 6))
  unf : env.IsDefEq 0 (P ++ [natTy, natTy]).reverse (.app (h.fix.liftN 2) (h.stE (.bvar 1) (.bvar 0)))
    (app3 (h.go.liftN 2) (.app h.eg (natSucc (.bvar 1))) (h.stE (.bvar 1) (.bvar 0)) h.pf) natTy
  pfTy : env.IsDefEq 0 (P ++ [natTy, natTy]).reverse h.pf h.pf
    (h.ltH (h.stE (.bvar 1) (.bvar 0)) (.app h.eg (natSucc (.bvar 1))))
  egUnf : env.IsDefEq 0 [natTy] (.app h.eg (.bvar 0)) h.eagerT.dt natTy
  egDisc : env.IsDefEq 0 [natTy] h.eagerT.dc (boolBeq (natBeq (.bvar 0) (.bvar 0)) (boolV true)) boolTy
  egThen : env.IsDefEq 0 [h.eagerT.rt.inst (boolV true), natTy] (.app (h.eagerT.th.liftN 1) (.bvar 0)) (.bvar 1) natTy
  beqTT : env.IsDefEq 0 [] (boolBeq (boolV true) (boolV true)) (boolV true) boolTy
  natT : env.IsDefEq 0 [] natTy natTy (.sort (.succ .zero))
  boolT : env.IsDefEq 0 [] boolTy boolTy (.sort (.succ .zero))
  beqTy : env.IsDefEq 0 [boolTy] (boolBeq (.bvar 0) (boolV true)) (boolBeq (.bvar 0) (boolV true)) boolTy
  ltCTy : env.IsDefEq 0 [] ltC ltC (.forallE natTy (.forallE natTy (.sort .zero)))
  egT : RowsOk env (h.eagerT.eqnsΔ [natTy])

theorem rows_ok (hr : RowsOk env (h.rows P)) : RowsOK env h P := by
  simp only [RowsOk, rows, List.forall_mem_append, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hr
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18⟩, rE⟩ := hr
  exact ⟨RowOk.sound r0, RowOk.sound r1, RowOk.sound r2, RowOk.sound r3,
    RowOk.sound r4, RowOk.sound r5, RowOk.sound r6, RowOk.sound r7, RowOk.sound r8,
    RowOk.sound r9, RowOk.sound r10, RowOk.sound r11, RowOk.sound r12,
    RowOk.sound r13, RowOk.sound r14, RowOk.sound r15, RowOk.sound r16,
    RowOk.sound r17, RowOk.sound r18, rE⟩

/-- `go` at parameters `ps` has `goTy`. -/
theorem goTyped (hc : Closed env) (hP : Args env 0 P ps [])
    (hr : RowsOk env (h.rows P)) : env.HasType 0 [] (instArgs ps P.length h.go) h.goTy := by
  have R := h.rows_ok P hr
  have hpl : ps.length = P.length := by simpa using hP.length
  have cal := typed_closed hc R.alTy
  have chm := typed_closed hc R.hmTy
  have H := citeN hc hP R.goTy
  simp (disch := (simp only [hpl]; omega)) only [goTy, ltH, ltT, natTy, instArgs_forallE, instArgs_app,
    instArgs_const, instArgs_closedE cal, instArgs_closedE chm, List.reverse_nil] at H
  rw [instArgs_bvar_lt ps _ 0 (by simp only [hpl]; omega), instArgs_bvar_lt ps _ 1 (by simp only [hpl]; omega)] at H
  simpa [VEnv.HasType, goTy, ltH, ltT, natTy] using H

/-- The fix layer's `FixGo` at parameters `ps`. -/
def toFixGo (hc : Closed env) (F : Op.AddFacts env) (hP : Args env 0 P ps [])
    (hr : RowsOk env (h.rows P)) : FixGo env 0 where
  go E x q := app3 (instArgs ps P.length h.go) E x q
  lt := h.ltH
  st n m := h.stE (unary n) (unary m)
  stX := h.stE
  st_eq := fun _ _ => rfl
  F := instArgs ps P.length h.F
  recF K n m q := instArgs (ps ++ [K, unary n, unary m, q]) (P.length + 4) h.recT
  stepEq := fun k n m q hq => by
    have R := h.rows_ok P hr
    have hpl : ps.length = P.length := by simpa using hP.length
    have cmk : h.pmk.ClosedN := typed_closed hc R.mkTy
    have chm : h.hm.ClosedN := typed_closed hc R.hmTy
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have cq := typed_closed hc hq
    have nat1 : ∀ (as : List VExpr) j, instArgs as j natTy = natTy := fun as j => instArgs_const as j _ _
    have a := (((hP.snoc rfl (X := natTy) (a := unary k) (by rw [nat1]; exact tU k)).snoc rfl (X := natTy)
      (a := unary n) (by rw [nat1]; exact tU n)).snoc rfl (X := natTy) (a := unary m) (by rw [nat1]; exact tU m)).snoc
      rfl (X := h.ltH (h.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))) (a := q) (by
        simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons, List.length_nil,
          ltH, stE, ltT, natTy, natSucc, instArgs_app, instArgs_const, instArgs_closedE chm, instArgs_closedE cmk]
        rw [instArgs_tail ps _ _ 0 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 1 (by simp [hpl]) (by simp),
          instArgs_tail ps _ _ 2 (by simp [hpl]) (by simp)]
        simpa [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), ltH, stE, ltT, natTy, unary,
          natSucc] using hq)
    have H := citeN hc (by simpa [List.append_assoc] using a) R.step
    have mg := instArgs_liftN_mid ps [unary k, unary n, unary m, q] 0 h.go
    have mF := instArgs_liftN_mid ps [unary k, unary n, unary m, q] 0 h.F
    simp only [List.length_cons, List.length_nil, hpl, Nat.add_zero] at mg mF
    simp only [List.length_append, List.length_cons, List.length_nil, app3, stE, natTy, natSucc, instArgs_app,
      instArgs_const, instArgs_closedE cmk, mg, mF] at H
    rw [instArgs_tail ps _ _ 0 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 1 (by simp [hpl]) (by simp),
      instArgs_tail ps _ _ 2 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 3 (by simp [hpl]) (by simp)] at H
    simpa [app3, stE, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), closed_lift cq,
      natTy, natSucc, unary] using H
  recCall := fun k n m q X1 X2 p hq h1 h2 hp => by
    have R := h.rows_ok P hr
    have hpl : ps.length = P.length := by simpa using hP.length
    have cmk : h.pmk.ClosedN := typed_closed hc R.mkTy
    have chm : h.hm.ClosedN := typed_closed hc R.hmTy
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have cq := typed_closed hc hq
    have cp := typed_closed hc hp
    have c1 := typed_closed hc h1
    have c2 := typed_closed hc h2
    have nat1 : ∀ (as : List VExpr) j, instArgs as j natTy = natTy := fun as j => instArgs_const as j _ _
    have a := (((hP.snoc rfl (X := natTy) (a := unary k) (by rw [nat1]; exact tU k)).snoc rfl (X := natTy)
      (a := unary n) (by rw [nat1]; exact tU n)).snoc rfl (X := natTy) (a := unary m) (by rw [nat1]; exact tU m)).snoc
      rfl (X := h.ltH (h.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))) (a := q) (by
        simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons, List.length_nil,
          ltH, stE, ltT, natTy, natSucc, instArgs_app, instArgs_const, instArgs_closedE chm, instArgs_closedE cmk]
        rw [instArgs_tail ps _ _ 0 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 1 (by simp [hpl]) (by simp),
          instArgs_tail ps _ _ 2 (by simp [hpl]) (by simp)]
        simpa [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), ltH, stE, ltT, natTy, unary,
          natSucc] using hq)
    have a' := ((a.snoc rfl (X := natTy) (a := X1) (by rw [nat1]; exact h1)).snoc rfl (X := natTy)
      (a := X2) (by rw [nat1]; exact h2)).snoc rfl (X := h.ltH (h.stE (.bvar 1) (.bvar 0)) (.bvar 4))
      (a := p) (by
        simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_cons, List.length_nil,
          ltH, stE, ltT, natTy, instArgs_app, instArgs_const, instArgs_closedE chm, instArgs_closedE cmk]
        rw [instArgs_tail ps _ _ 0 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 1 (by simp [hpl]) (by simp),
          instArgs_tail ps _ _ 4 (by simp [hpl]) (by simp)]
        simpa [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), closed_lift cq,
          closed_inst cq, closed_lift c1, closed_inst c1, closed_lift c2, closed_inst c2, ltH, stE, ltT, natTy] using hp)
    have A : Args env 0 (P ++ [natTy, natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (natSucc (.bvar 2))] ++
        [natTy, natTy, h.ltH (h.stE (.bvar 1) (.bvar 0)) (.bvar 4)])
        (ps ++ [unary k, unary n, unary m, q, X1, X2, p]) [] := by
      simpa [List.append_assoc] using a'
    have H1 := citeN hc A R.call
    have H2 := citeN hc A R.recPTy
    have mg := instArgs_liftN_mid ps [unary k, unary n, unary m, q, X1, X2, p] 0 h.go
    have mr := instArgs_liftN_mid (ps ++ [unary k, unary n, unary m, q]) [X1, X2, p] 0 h.recT
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append, List.length_cons,
      List.length_nil, hpl, Nat.add_zero] at mg mr
    refine ⟨instArgs (ps ++ [unary k, unary n, unary m, q, X1, X2, p]) (P.length + 7) h.recP, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, ltH, stE, ltT, natTy, instArgs_app,
        instArgs_const, instArgs_closedE cmk, instArgs_closedE chm] at H2
      rw [instArgs_tail ps _ _ 1 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 2 (by simp [hpl]) (by simp),
        instArgs_tail ps _ _ 6 (by simp [hpl]) (by simp)] at H2
      simpa [VEnv.HasType, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), closed_lift cq,
        closed_inst cq, closed_lift cp, closed_inst cp, closed_lift c1, closed_inst c1, closed_lift c2,
        closed_inst c2, ltH, stE, ltT, natTy] using H2
    · simp only [List.length_append, List.length_cons, List.length_nil, app3, stE, natTy, instArgs_app,
        instArgs_const, instArgs_closedE cmk, mg, mr] at H1
      rw [instArgs_tail ps _ _ 0 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 1 (by simp [hpl]) (by simp),
        instArgs_tail ps _ _ 2 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 6 (by simp [hpl]) (by simp)] at H1
      simpa [app3, stE, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), closed_lift cq,
        closed_inst cq, closed_lift cp, closed_inst cp, closed_lift c1, closed_inst c1, closed_lift c2,
        closed_inst c2, natTy] using H1
  goCong := fun k X1 X2 X1' X2' p h1 h2 hp => by
    have R := h.rows_ok P hr
    have cal := typed_closed hc R.alTy
    have chm := typed_closed hc R.hmTy
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have hX : env.IsDefEq 0 [] (h.stE X1 X2) (h.stE X1' X2') h.al := by
      simpa [stE, VExpr.inst, closed_inst cal] using (R.mkTy.appDF h1).appDF h2
    have cX := (IsDefEq.closedN' hc hX trivial).1
    have hT : env.IsDefEq 0 [] (h.ltH (h.stE X1 X2) (unary k)) (h.ltH (h.stE X1' X2') (unary k)) (.sort .zero) := by
      simpa [ltH, ltT, ltC, natTy, VExpr.inst] using
        (R.ltCTy.appDF (by simpa [natTy, VExpr.inst] using R.hmTy.appDF hX)).appDF (tU k)
    refine ⟨VEnv.IsDefEq.defeqDF hT hp, ?_⟩
    have g1 := VEnv.IsDefEq.appDF (h.goTyped P ps hc hP hr) (tU k)
    have g2 := VEnv.IsDefEq.appDF g1 (by simpa [VExpr.inst, closed_inst cal] using hX)
    have g3 := VEnv.IsDefEq.appDF g2 (by
      simpa [VEnv.HasType, ltH, ltT, natTy, VExpr.inst, instVar, closed_lift (cU k), closed_inst chm,
        closed_inst cX, closed_inst (cU k)] using hp)
    simpa [app3, natTy, VExpr.inst] using g3

theorem args2 (F : Op.AddFacts env) (hP : Args env 0 P ps []) (n m : Nat) :
    Args env 0 (P ++ [natTy, natTy]) (ps ++ [unary n, unary m]) [] := by
  have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
  have a := (hP.snoc rfl (X := natTy) (a := unary n) (by simpa [natTy, instArgs_const] using tU (Γ := []) n)).snoc
    rfl (X := natTy) (a := unary m) (by simpa [natTy, instArgs_const] using tU (Γ := []) m)
  simpa [List.append_assoc] using a

/-- The fix layer's entry at parameters `ps`. -/
def toFixEntry (hc : Closed env) (F : Op.AddFacts env) (G : Op.BeqFacts env)
    (hP : Args env 0 P ps []) (hr : RowsOk env (h.rows P)) :
    FixEntry env 0 (h.toFixGo P ps hc F hP hr) where
  fixE x := .app (instArgs ps P.length h.fix) x
  fuelE n _ := .app h.eg (natSucc (unary n))
  pf n m := instArgs (ps ++ [unary n, unary m]) (P.length + 2) h.pf
  unf := fun n m => by
    have R := h.rows_ok P hr
    have hpl : ps.length = P.length := by simpa using hP.length
    have cmk := typed_closed hc R.mkTy
    have ceg := typed_closed hc R.egTy
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have H := citeN hc (args2 P ps F hP n m) R.unf
    have mf := instArgs_liftN_mid ps [unary n, unary m] 0 h.fix
    have mg := instArgs_liftN_mid ps [unary n, unary m] 0 h.go
    simp only [List.length_cons, List.length_nil, hpl, Nat.add_zero] at mf mg
    simp only [List.length_append, List.length_cons, List.length_nil, app3, stE, natTy, natSucc, instArgs_app,
      instArgs_const, instArgs_closedE cmk, instArgs_closedE ceg, mf, mg] at H
    rw [instArgs_tail ps _ _ 0 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 1 (by simp [hpl]) (by simp)] at H
    simpa [toFixGo, app3, stE, instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), natTy,
      natSucc] using H
  pfTy := fun n m => by
    have R := h.rows_ok P hr
    have hpl : ps.length = P.length := by simpa using hP.length
    have cmk := typed_closed hc R.mkTy
    have chm := typed_closed hc R.hmTy
    have ceg := typed_closed hc R.egTy
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have H := citeN hc (args2 P ps F hP n m) R.pfTy
    simp only [List.length_append, List.length_cons, List.length_nil, ltH, ltT, stE, natTy, natSucc, instArgs_app,
      instArgs_const, instArgs_closedE cmk, instArgs_closedE chm, instArgs_closedE ceg] at H
    rw [instArgs_tail ps _ _ 0 (by simp [hpl]) (by simp), instArgs_tail ps _ _ 1 (by simp [hpl]) (by simp)] at H
    simpa [VEnv.HasType, toFixGo, ltH, ltT, stE, instArgs, VExpr.inst, instVar, closed_lift (cU _),
      closed_inst (cU _), natTy, natSucc] using H
  fuelU := fun n _ => by
    have R := h.rows_ok P hr
    have ceg := typed_closed hc R.egTy
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have A1 : Args env 0 [natTy] [unary (n + 1)] [] := .cons (tU (n + 1)) .nil
    have T := h.eagerT.testDΔ hc R.boolT A1 R.egT
    have hunf : env.IsDefEq 0 [] (.app h.eg (unary (n + 1))) (instArgs [unary (n + 1)] 1 h.eagerT.dt) natTy := by
      simpa [instArgs, VExpr.inst, instVar, closed_inst ceg, closed_lift (cU _), natTy] using citeN hc A1 R.egUnf
    have hd : env.IsDefEq 0 [] (instArgs [unary (n + 1)] 1 h.eagerT.dc) (boolV true) boolTy := by
      have H := citeN hc A1 R.egDisc
      have hb : env.IsDefEq 0 [] (natBeq (unary (n + 1)) (unary (n + 1))) (boolV true) boolTy := by
        simpa using G.beqU (n + 1) (n + 1)
      have hc1 := cong1 (C := boolTy) R.boolT R.beqTy hb
      simp only [boolBeq, natBeq, boolV, VExpr.inst, instVar, if_true, Nat.lt_irrefl, if_false] at hc1
      have H' : env.IsDefEq 0 [] (instArgs [unary (n + 1)] 1 h.eagerT.dc)
          (boolBeq (natBeq (unary (n + 1)) (unary (n + 1))) (boolV true)) boolTy := by
        simpa [boolBeq, natBeq, boolV, instArgs, VExpr.inst, instVar, closed_lift (cU _), boolTy] using H
      exact H'.trans ((by simpa [boolBeq, natBeq, boolV] using hc1 : env.IsDefEq 0 [] _ _ boolTy).trans R.beqTT)
    have hr1 := T.reflAt hd
    have A2 := A1.snoc rfl (X := h.eagerT.rt.inst (boolV true)) (a := instArgs [unary (n + 1)] 1 h.eagerT.rf) (by
      simp only [List.length_singleton]
      rw [instArgs_inst0 [unary (n + 1)] 1 _ _ (by simp)]
      simpa [boolV, instArgs_const] using hr1)
    have H := citeN hc A2 R.egThen
    have mt := instArgs_liftN_mid [unary (n + 1)] [instArgs [unary (n + 1)] 1 h.eagerT.rf] 0 h.eagerT.th
    simp only [List.length_cons, List.length_nil, Nat.add_zero, Nat.reduceAdd] at mt
    simp only [List.length_cons, List.length_nil, List.singleton_append, Nat.reduceAdd, instArgs_app] at H
    simp only [List.singleton_append] at mt
    rw [mt] at H
    have ht : env.IsDefEq 0 [] (.app (instArgs [unary (n + 1)] 1 h.eagerT.th) (instArgs [unary (n + 1)] 1 h.eagerT.rf))
        (unary (n + 1)) natTy := by
      have b0 := instArgs_snoc_bvar0 (instArgs [unary (n + 1)] 1 h.eagerT.rf) [unary (n + 1)]
      simp only [List.singleton_append, List.length_singleton] at b0
      rw [b0] at H
      simpa [instArgs, VExpr.inst, instVar, closed_lift (cU _), closed_inst (cU _), natTy] using H
    simpa [unary] using eagerU T hunf hd ht
  fuelCong := fun E E' n m p hE hp => by
    have R := h.rows_ok P hr
    have hpl : ps.length = P.length := by simpa using hP.length
    have cal := typed_closed hc R.alTy
    have cmk := typed_closed hc R.mkTy
    have chm := typed_closed hc R.hmTy
    have tU : ∀ {Γ} n, env.HasType 0 Γ (unary n) natTy := unary_typed F.zero F.succ
    have cU : ∀ n, (unary n).ClosedN := fun n => typed_closed hc (tU (Γ := []) n)
    have cE := (IsDefEq.closedN' hc hE trivial).1
    have cE' := (IsDefEq.closedN' hc hE trivial).2.1
    have hst : env.HasType 0 [] (h.stE (unary n) (unary m)) h.al := by
      have := (R.mkTy.appDF (tU n)).appDF (tU m)
      simpa [VEnv.HasType, stE, VExpr.inst, closed_inst cal] using this
    have cst := typed_closed hc hst
    have hgo := h.goTyped P ps hc hP hr
    have h1 := VEnv.IsDefEq.appDF hgo hE
    have h2 := VEnv.IsDefEq.appDF h1 (by simpa [VEnv.HasType, VExpr.inst, closed_inst cal] using hst)
    have h3 := VEnv.IsDefEq.appDF h2 (by
      simpa [VEnv.HasType, toFixGo, ltH, ltT, natTy, VExpr.inst, instVar, closed_lift cE, closed_inst chm,
        closed_inst cst, closed_inst cE] using hp)
    have hm : env.HasType 0 [] (.app h.hm (h.stE (unary n) (unary m))) natTy := by
      simpa [VEnv.HasType, natTy, VExpr.inst] using R.hmTy.appDF hst
    have cm := typed_closed hc hm
    have A : Args env 0 [natTy, natTy] [.app h.hm (h.stE (unary n) (unary m))] _ := .cons hm .nil
    have hb := citeN hc A R.ltTy
    simp only [Ctx.instOut, List.reverse_cons, List.reverse_nil, List.nil_append, List.length_cons,
      List.length_nil, natTy, ltT, instArgs, VExpr.inst, instVar, closed_lift cm] at hb
    have hT := cong1 (C := .sort .zero) (body := ltT (.app h.hm (h.stE (unary n) (unary m))) (.bvar 0)) R.natT
      (by simpa [VEnv.HasType, natTy, ltT, VExpr.lift, VExpr.liftN] using hb) hE
    refine ⟨by simpa [toFixGo, app3, natTy, VExpr.inst] using h3, ?_⟩
    have hT' : env.IsDefEq 0 [] (ltT (.app h.hm (h.stE (unary n) (unary m))) E)
        (ltT (.app h.hm (h.stE (unary n) (unary m))) E') (.sort .zero) := by
      simpa [ltT, natTy, VExpr.inst, instVar, closed_inst cm, closed_inst chm, closed_inst cst] using hT
    simpa [VEnv.HasType, toFixGo, ltH] using VEnv.IsDefEq.defeqDF hT' (by simpa [VEnv.HasType, toFixGo, ltH] using hp)

end FixHoles

end Soulgem.SpecK.NatOps
