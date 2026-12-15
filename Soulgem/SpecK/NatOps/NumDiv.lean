import Soulgem.SpecK.NatOps.NumCert
import Soulgem.SpecK.NatOps.NumTest
import Soulgem.SpecK.NatOps.NumFacts

/-!
# `Nat.div` / `Nat.mod` family: templates (a file that this repository does not hold §5 item 3)

The family's equations are checked once, open in a telescope, on templates built from the environment's own
compiled terms (the holes). `citeN` instantiates them at closed arguments. Every `FuelGo` field is *defined* as
an instantiation of a template, so its laws are `citeN` of a checked equation plus the substitution lemmas here:
`instArgs` passes through `app` and fixes constants; a variable becomes its argument.
-/

namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr VEnv

theorem instArgs_app : ∀ (as : List VExpr) (n : Nat) (f a : VExpr),
    instArgs as n (.app f a) = .app (instArgs as n f) (instArgs as n a)
  | [], _, _, _ => rfl
  | _ :: as, n, f, a => instArgs_app as (n - 1) _ _

theorem instArgs_const : ∀ (as : List VExpr) (n : Nat) (c : Name) (ls : List VLevel),
    instArgs as n (.const c ls) = .const c ls
  | [], _, _, _ => rfl
  | _ :: as, n, c, ls => instArgs_const as (n - 1) c ls

theorem instArgs_sort : ∀ (as : List VExpr) (n : Nat) (u : VLevel),
    instArgs as n (.sort u) = .sort u
  | [], _, _ => rfl
  | _ :: as, n, u => instArgs_sort as (n - 1) u

theorem instArgs_forallE : ∀ (as : List VExpr) (n : Nat) (A B : VExpr), as.length ≤ n →
    instArgs as n (.forallE A B) = .forallE (instArgs as n A) (instArgs as (n + 1) B)
  | [], _, _, _, _ => rfl
  | a :: as, n, A, B, h => by
    have hn : n - 1 + 1 = n := by simp at h; omega
    simp only [instArgs, VExpr.inst, Nat.add_sub_cancel]
    rw [instArgs_forallE as (n - 1) _ _ (by simp at h; omega), hn]

/-- A lift by `bs.length` at `k`, instantiated by `bs` from the top of the gap down, is undone. -/
theorem instArgs_liftN_selfK : ∀ (bs : List VExpr) (k : Nat) (e : VExpr),
    instArgs bs (bs.length + k) (e.liftN bs.length k) = e
  | [], k, e => by simp [instArgs]
  | b :: bs, k, e => by
    show instArgs bs (bs.length + 1 + k - 1) ((e.liftN (bs.length + 1) k).inst b (bs.length + 1 + k - 1)) = e
    have h : bs.length + 1 + k - 1 = bs.length + k := by omega
    rw [h, inst_liftN_lo']; exact instArgs_liftN_selfK bs k e

/-- The middle lift (§9): outer arguments, then `bs` for the binders a lift inserted below `k` inner ones. -/
theorem instArgs_liftN_mid : ∀ (as bs : List VExpr) (k : Nat) (e : VExpr),
    instArgs (as ++ bs) (as.length + bs.length + k) (e.liftN bs.length k) = instArgs as (as.length + k) e
  | [], bs, k, e => by
    show instArgs bs (0 + bs.length + k) _ = instArgs [] (0 + k) e
    rw [Nat.zero_add, Nat.zero_add, instArgs_liftN_selfK]; rfl
  | a :: as, bs, k, e => by
    have h1 : as.length + 1 + bs.length + k - 1 = bs.length + (as.length + k) := by omega
    have h2 : as.length + 1 + k - 1 = as.length + k := by omega
    simp only [List.cons_append, instArgs, List.length_cons]
    rw [h1, h2, ← liftN_instN_lo bs.length e a (as.length + k) k (Nat.le_add_left _ _),
      show bs.length + (as.length + k) = as.length + bs.length + k by omega]
    exact instArgs_liftN_mid as bs k _

/-- Outer arguments commute with an inner instantiation (the innermost binder of `e`). -/
theorem instArgs_inst0 : ∀ (as : List VExpr) (n : Nat) (e X : VExpr), as.length ≤ n →
    instArgs as n (e.inst X) = (instArgs as (n + 1) e).inst (instArgs as n X)
  | [], _, _, _, _ => rfl
  | a :: as, n, e, X, h => by
    have hn : n - 1 + 1 = n := by simp at h; omega
    simp only [instArgs, Nat.add_sub_cancel]
    rw [show (e.inst X).inst a (n - 1) = (e.inst a (n - 1 + 1)).inst (X.inst a (n - 1)) from inst0_inst_hi ..,
      instArgs_inst0 as (n - 1) _ _ (by simp at h; omega), hn]

/-- A term closed but for its innermost variable is fixed by instantiating that variable with itself. -/
theorem inst_bvar0_self {e : VExpr} (h : e.ClosedN 1) : e.inst (.bvar 0) = e := by
  have := instN_bvar0 e 0
  rwa [h.liftN_eq (Nat.le_refl 1)] at this

/-- A term typed in the empty context of a closed environment is closed. -/
theorem typed_closed (hc : Closed env) {e T : VExpr} (h : env.HasType U [] e T) : e.ClosedN :=
  (IsDefEq.closedN' hc h trivial).1

/-! ## The template (a file that this repository does not hold §9) -/

/-- `@LT.lt.{0} Nat instLTNat a n`. -/
def ltT (a n : VExpr) : VExpr :=
  .app (.app (.app (.app (.const ``LT.lt [.zero]) natTy) (.const ``instLTNat [])) a) n


namespace DivHoles
variable (h : DivHoles) (mod : Bool)

def goT (y hy f x q : VExpr) : VExpr := .app (.app (.app (.app (.app (.const h.go []) y) hy) f) x) q
def goP (y hy f : VExpr) : VExpr := .app (.app (.app (.const h.go []) y) hy) f
def stepF (a : VExpr) : VExpr := if mod then a else natSucc a
def Δ3 : List VExpr := [natTy, h.hyT, natTy]
def Δ5 : List VExpr := h.Δ3 ++ [natTy, ltT (.bvar 1) (natSucc (.bvar 0))]
def rT (b : Bool) : VExpr := (h.rt.inst (boolV b)).liftN 2
def Δ6 (b : Bool) : List VExpr := h.Δ5 ++ [h.rT b]
def csTyT : VExpr := .forallE (h.rt.liftN 2 1) natTy

/-- The checked equations `(Δ, l, r, T)`, Δ outermost first (§9's table, in order). -/
def eqns : List (List VExpr × VExpr × VExpr × VExpr) :=
  [(h.Δ5, h.goT (.bvar 4) (.bvar 3) (natSucc (.bvar 1)) (.bvar 2) (.bvar 0), h.dt, natTy),
   (h.Δ5, h.dt, .app (h.cs.inst (h.dc.liftN 2)) (h.rf.liftN 2), natTy),
   (h.Δ5 ++ [boolTy], h.cs, h.cs, h.csTyT),
   (h.Δ5 ++ [boolTy], h.csTyT, h.csTyT, .sort h.v),
   (h.Δ3 ++ [boolTy], h.rt, h.rt, .sort h.w),
   (h.Δ3, h.rf, h.rf, h.rt.inst h.dc),
   (h.Δ6 true, .app ((h.cs.inst (boolV true)).liftN 1) (.bvar 0), .app (h.th.liftN 1) (.bvar 0), natTy),
   (h.Δ6 false, .app ((h.cs.inst (boolV false)).liftN 1) (.bvar 0), .app (h.el.liftN 1) (.bvar 0), natTy),
   (h.Δ3, h.dc, natBle (.bvar 2) (.bvar 0), boolTy),
   (h.Δ3, h.sb, natSub (.bvar 0) (.bvar 2), natTy),
   (h.Δ6 true, .app (h.th.liftN 1) (.bvar 0),
     stepF mod (h.goT (.bvar 5) (.bvar 4) (.bvar 2) (h.sb.liftN 3) h.rp), natTy),
   (h.Δ6 false, .app (h.el.liftN 1) (.bvar 0), if mod then .bvar 3 else natZero, natTy),
   (h.Δ6 true, h.rp, h.rp, ltT (h.sb.liftN 3) (.bvar 2)),
   ([natTy, natTy], ltT (.bvar 0) (.bvar 1), ltT (.bvar 0) (.bvar 1), .sort .zero),
   ([natTy, h.hyT, natTy], h.goP (.bvar 2) (.bvar 1) (.bvar 0), h.goP (.bvar 2) (.bvar 1) (.bvar 0),
     .forallE natTy (.forallE (ltT (.bvar 0) (.bvar 1)) natTy))]

end DivHoles

/-- One template equation `(Δ, l, r, T)` (Δ outermost first), accepted with native steps off, link by link
(`chainOk`: Split.lean; a link's type may differ from `T` by a conversion, which `leafCheck` checks at a sort). -/
def checkRow (env : VEnv) (cv : Conv) : List VExpr × VExpr × VExpr × VExpr → Bool
  | (Δ, l, r, T) => chainOk env cv Δ.reverse l r T

theorem checkRow_sound {env : VEnv} {cv : Conv} (hcv : cv.Sound env) {Δ : List VExpr} {l r T : VExpr}
    (h : checkRow env cv (Δ, l, r, T) = true) : env.IsDefEq 0 Δ.reverse l r T :=
  chainOk_sound ⟨hcv.1, (fun _ h => nomatch h), hcv.2.2⟩ h

/-- A row `(Δ, l, r, T)` holds in `env`: `Δ.reverse ⊢ l ≡ r : T`. The families read their rows through this
proposition, which is monotone in the environment (`RowsOk.mono`), so rows proved at one
closure serve every larger one. Two ways establish it: a `checkRow` certificate (`RowsOk.of_check`, the checker's)
and a derivation replayed at elaboration time (`replay_rows`, Replay.lean). -/
def RowOk (env : VEnv) : List VExpr × VExpr × VExpr × VExpr → Prop
  | (Δ, l, r, T) => env.IsDefEq 0 Δ.reverse l r T

/-- Every row of `rs` holds in `env`. -/
def RowsOk (env : VEnv) (rs : List (List VExpr × VExpr × VExpr × VExpr)) : Prop := ∀ x ∈ rs, RowOk env x

theorem RowOk.sound {Δ : List VExpr} {l r T : VExpr} (h : RowOk env (Δ, l, r, T)) :
    env.IsDefEq 0 Δ.reverse l r T := h

theorem RowsOk.of_check {cv : Conv} (hcv : cv.Sound env) {rs : List (List VExpr × VExpr × VExpr × VExpr)}
    (h : rs.all (checkRow env cv) = true) : RowsOk env rs :=
  fun ⟨_, _, _, _⟩ hm => checkRow_sound hcv (List.all_eq_true.mp h _ hm)

theorem RowsOk.mono {env' : VEnv} {rs : List (List VExpr × VExpr × VExpr × VExpr)} (h : RowsOk env rs)
    (le : env ≤ env') : RowsOk env' rs :=
  fun ⟨_, _, _, _⟩ hm => (h _ hm).mono le

theorem RowsOk.append {rs rs' : List (List VExpr × VExpr × VExpr × VExpr)} :
    RowsOk env (rs ++ rs') ↔ RowsOk env rs ∧ RowsOk env rs' := by
  simp only [RowsOk, List.forall_mem_append]

variable (env : VEnv) (cv : Conv) in
/-- `Nat, Bool : Type` and every template equation, checked with native steps off (as `certifyEqns`). -/
def certifyDiv (h : DivHoles) (mod : Bool) : Bool :=
  constIs env ``Nat (.sort (.succ .zero)) && constIs env ``Bool (.sort (.succ .zero)) &&
    (h.eqns mod).all (checkRow env cv)

/-- What `certifyDiv_goU` reads, from the checked form. -/
theorem certifyDiv_rows {cv : Conv} (hcv : cv.Sound env) {h : DivHoles} {mod : Bool}
    (hd : certifyDiv env cv h mod = true) :
    env.HasType 0 [] natTy (.sort (.succ .zero)) ∧ env.HasType 0 [] boolTy (.sort (.succ .zero)) ∧
      RowsOk env (h.eqns mod) := by
  simp only [certifyDiv, Bool.and_eq_true] at hd
  exact ⟨constIs_sound hd.1.1 rfl, constIs_sound hd.1.2 rfl, RowsOk.of_check hcv hd.2⟩

/-- The normal form every template fact is read in: telescopes' lengths, shapes unfolded, `instArgs` unfolded
(after the structural rewrites), closed arguments fixed by lifts and instantiations. -/
macro "div_simpa " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" " using " t:term : tactic => `(tactic| simpa [DivHoles.Δ6, DivHoles.Δ5,
  DivHoles.Δ3, DivHoles.rT, DivHoles.goT, VEnv.HasType, DivHoles.goP, DivHoles.stepF, DivHoles.csTyT, instArgs, VExpr.inst,
  instVar, natSucc, natTy, natZero, natBle, natSub, boolTy, boolV, ltT, unary, unary_liftN, unary_inst1, $xs,*]
  using $t)

/-- The family's result: `go y hy f x q ≡ x / y` (or `x % y`) for every fuel above `x`. -/
theorem certifyDiv_goU (hc : Closed env) (F : Op.AddFacts env)
    (G : Op.BleFacts env) (S : NatFactsSub env) {h : DivHoles} {mod : Bool}
    (tN : env.HasType 0 [] natTy (.sort (.succ .zero))) (tB : env.HasType 0 [] boolTy (.sort (.succ .zero)))
    (hd : RowsOk env (h.eqns mod)) {y : Nat} (hy0 : 0 < y) {hy : VExpr}
    (hhy : env.HasType 0 [] hy (h.hyT.inst (unary y))) :
    ∀ f x, x < f → ∀ q, env.HasType 0 [] q (ltT (unary x) (unary f)) →
    env.IsDefEq 0 [] (h.goT (unary y) hy (unary f) (unary x) q) (unary (if mod then x % y else x / y)) natTy := by
  simp only [RowsOk, DivHoles.eqns, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true,
    and_true] at hd
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hd
  have tU : ∀ {U Γ} n, env.HasType U Γ (unary n) natTy := unary_typed F.zero F.succ
  have chy : hy.ClosedN := typed_closed hc hhy
  have lhy : ∀ n k, hy.liftN n k = hy := fun _ _ => chy.liftN_eq (Nat.zero_le _)
  have ihy : ∀ e k, hy.inst e k = hy := fun _ _ => chy.instN_eq (Nat.zero_le _)
  -- the argument lists, typed at their telescopes
  have a3 : ∀ x, Args env 0 (h.Δ3 ++ [boolTy]) [unary y, hy, unary x] [boolTy] := fun x => by
    exact .cons (tU y) (.cons hhy (.cons (tU x) .nil))
  have hqT : ∀ x f q, env.HasType 0 [] q (ltT (unary x) (unary (f + 1))) →
      env.HasType 0 [] q ((((ltT (.bvar 1) (natSucc (.bvar 0))).inst (unary y) 3).inst hy 2).inst (unary x) 1
        |>.inst (unary f) 0) := fun x f q hq => by
    simpa [ltT, natSucc, natTy, unary, VExpr.inst, instVar, unary_liftN, unary_inst1] using hq
  have a5 : ∀ x f q, env.HasType 0 [] q (ltT (unary x) (unary (f + 1))) →
      Args env 0 h.Δ5 [unary y, hy, unary x, unary f, q] [] := fun x f q hq =>
    .cons (tU y) (.cons hhy (.cons (tU x) (.cons (tU f) (.cons (hqT x f q hq) .nil))))
  have a3' : ∀ x, Args env 0 h.Δ3 [unary y, hy, unary x] [] := fun x => .cons (tU y) (.cons hhy (.cons (tU x) .nil))
  have cl : ∀ {q T : VExpr}, env.HasType 0 [] q T → (∀ n k, q.liftN n k = q) ∧ ∀ e k, q.inst e k = q :=
    fun hq => ⟨fun _ _ => (typed_closed hc hq).liftN_eq (Nat.zero_le _),
      fun _ _ => (typed_closed hc hq).instN_eq (Nat.zero_le _)⟩

  have rTeq : ∀ x f q b, instArgs [unary y, hy, unary x, unary f, q] 5 (h.rT b) =
      (instArgs [unary y, hy, unary x] 4 h.rt).inst (boolV b) := fun x f q b => by
    have m := instArgs_liftN_mid [unary y, hy, unary x] [unary f, q] 0 (h.rt.inst (boolV b))
    have i := instArgs_inst0 [unary y, hy, unary x] 3 h.rt (boolV b) (by simp)
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd] at m
    rw [DivHoles.rT, m, i]; congr 1
  have a6 : ∀ x f q b r, env.HasType 0 [] q (ltT (unary x) (unary (f + 1))) →
      env.HasType 0 [] r ((instArgs [unary y, hy, unary x] 4 h.rt).inst (boolV b)) →
      Args env 0 (h.Δ6 b) [unary y, hy, unary x, unary f, q, r] [] := fun x f q b r hq hr =>
    .cons (tU y) (.cons hhy (.cons (tU x) (.cons (tU f) (.cons (hqT x f q hq) (.cons (by rw [← rTeq x f q b] at hr; exact hr) .nil)))))
  have m6 : ∀ x f q r e, instArgs [unary y, hy, unary x, unary f, q, r] 6 (e.liftN 1) =
      instArgs [unary y, hy, unary x, unary f, q] 5 e := fun x f q r e => by
    have m := instArgs_liftN_mid [unary y, hy, unary x, unary f, q] [r] 0 e
    simpa using m
  have m63 : ∀ x f q r e, instArgs [unary y, hy, unary x, unary f, q, r] 6 (e.liftN 3) =
      instArgs [unary y, hy, unary x] 3 e := fun x f q r e => by
    have m := instArgs_liftN_mid [unary y, hy, unary x] [unary f, q, r] 0 e
    simpa using m
  have m52 : ∀ x f q e, instArgs [unary y, hy, unary x, unary f, q] 5 (e.liftN 2) =
      instArgs [unary y, hy, unary x] 3 e := fun x f q e => by
    have m := instArgs_liftN_mid [unary y, hy, unary x] [unary f, q] 0 e
    simpa using m
  have m521 : ∀ x f q e, instArgs [unary y, hy, unary x, unary f, q] 6 (e.liftN 2 1) =
      instArgs [unary y, hy, unary x] 4 e := fun x f q e => by
    have m := instArgs_liftN_mid [unary y, hy, unary x] [unary f, q] 1 e
    simpa using m
  have cB : CtxClosed [boolTy] := ⟨trivial, trivial⟩
  -- the Reflects family and the casesOn type, in `[b : Bool]`
  have hrt : ∀ x, env.HasType 0 [boolTy] (instArgs [unary y, hy, unary x] 4 h.rt) (.sort h.w) := fun x => by
    have H := citeN hc (a3 x) (e5.sound)
    simpa [VEnv.HasType, DivHoles.Δ3, instArgs_sort] using H
  have crt : ∀ x, (instArgs [unary y, hy, unary x] 4 h.rt).inst (.bvar 0) = instArgs [unary y, hy, unary x] 4 h.rt :=
    fun x => inst_bvar0_self (IsDefEq.closedN' hc (hrt x) cB).1
  have a5b : ∀ x f q, env.HasType 0 [] q (ltT (unary x) (unary (f + 1))) →
      Args env 0 (h.Δ5 ++ [boolTy]) [unary y, hy, unary x, unary f, q] [boolTy] := fun x f q hq =>
    .cons (tU y) (.cons hhy (.cons (tU x) (.cons (tU f) (.cons (hqT x f q hq) .nil))))
  have hcs : ∀ x f q, env.HasType 0 [] q (ltT (unary x) (unary (f + 1))) →
      env.HasType 0 [boolTy] (instArgs [unary y, hy, unary x, unary f, q] 6 h.cs)
        (.forallE (instArgs [unary y, hy, unary x] 4 h.rt) natTy) := fun x f q hq => by
    have H := citeN hc (a5b x f q hq) (e3.sound)
    simp only [DivHoles.Δ5, DivHoles.Δ3, DivHoles.csTyT, List.length_append, List.length_cons, List.length_nil,
      Nat.reduceAdd, List.reverse_cons, List.reverse_nil, List.nil_append] at H
    rw [instArgs_forallE _ _ _ _ (by simp), m521] at H
    simpa [VEnv.HasType, natTy, instArgs_const] using H
  have ccs : ∀ x f q, env.HasType 0 [] q (ltT (unary x) (unary (f + 1))) →
      (instArgs [unary y, hy, unary x, unary f, q] 6 h.cs).inst (.bvar 0) =
        instArgs [unary y, hy, unary x, unary f, q] 6 h.cs :=
    fun x f q hq => inst_bvar0_self (IsDefEq.closedN' hc (hcs x f q hq) cB).1
  let D : FuelGo env 0 y :=
  { go := fun f xe q => h.goT (unary y) hy (unary f) xe q
    lt := fun xe n => ltT xe (unary n)
    dite := fun f x q => instArgs [unary y, hy, unary x, unary f, q] 5 h.dt
    thenB := fun f x q => instArgs [unary y, hy, unary x, unary f, q] 5 h.th
    elseB := fun f x q => instArgs [unary y, hy, unary x, unary f, q] 5 h.el
    disc := fun x => instArgs [unary y, hy, unary x] 3 h.dc
    cs := fun f x q e => (instArgs [unary y, hy, unary x, unary f, q] 6 h.cs).inst e
    rflT := fun x e => (instArgs [unary y, hy, unary x] 4 h.rt).inst e
    refl := fun x => instArgs [unary y, hy, unary x] 3 h.rf
    subT := fun x => instArgs [unary y, hy, unary x] 3 h.sb
    recP := fun f x q r => instArgs [unary y, hy, unary x, unary f, q, r] 6 h.rp
    stepF := DivHoles.stepF mod
    sv := fun n => if mod then n else n + 1
    base := fun x => if mod then x else 0
    spec := fun x => if mod then x % y else x / y
    v := h.v
    w := h.w
    stepEq := fun f x q hq => by
      have ⟨lq, iq⟩ := cl hq
      div_simpa [lhy, ihy, lq, iq] using citeN hc (a5 x f q hq) (e1.sound)
    test := fun f x q hq => by
      have ⟨lq, iq⟩ := cl hq
      refine
      { boolSort := tB
        unf := ?_
        csTy := by simpa only [ccs x f q hq, crt x] using hcs x f q hq
        famTy := ?_
        rflFam := by simpa only [crt x] using hrt x
        csSub := fun d => by simp only [ccs x f q hq]
        rflSub := fun d => by simp only [crt x]
        reflTy := ?_
        iotaT := fun r hr => ?_
        iotaE := fun r hr => ?_ }
      · have H := citeN hc (a5 x f q hq) (e2.sound)
        simp only [DivHoles.Δ5, DivHoles.Δ3, List.length_append, List.length_cons, List.length_nil,
          Nat.reduceAdd] at H
        rw [instArgs_app, instArgs_inst0 _ _ _ _ (by simp), m52, m52] at H
        simpa [instArgs_const, natTy] using H
      · have H := citeN hc (a5b x f q hq) (e4.sound)
        simp only [DivHoles.Δ5, DivHoles.Δ3, DivHoles.csTyT, List.length_append, List.length_cons,
          List.length_nil, Nat.reduceAdd, List.reverse_cons, List.reverse_nil, List.nil_append] at H
        rw [instArgs_forallE _ _ _ _ (by simp), m521] at H
        simpa [VEnv.HasType, natTy, instArgs_const, instArgs_sort, crt x] using H
      · have H := citeN hc (a3' x) (e6.sound)
        simp only [DivHoles.Δ3, List.length_cons, List.length_nil, Nat.reduceAdd] at H
        rw [instArgs_inst0 _ _ _ _ (by simp)] at H
        exact H
      · have ⟨lr, ir⟩ := cl hr
        have H := citeN hc (a6 x f q true r hq hr) (e7.sound)
        simp only [DivHoles.Δ6, DivHoles.Δ5, DivHoles.Δ3, List.length_append, List.length_cons, List.length_nil,
          Nat.reduceAdd, instArgs_app, m6] at H
        rw [instArgs_inst0 _ _ _ _ (by simp)] at H
        div_simpa [lhy, ihy, lq, iq, lr, ir, instArgs_const] using H
      · have ⟨lr, ir⟩ := cl hr
        have H := citeN hc (a6 x f q false r hq hr) (e8.sound)
        simp only [DivHoles.Δ6, DivHoles.Δ5, DivHoles.Δ3, List.length_append, List.length_cons, List.length_nil,
          Nat.reduceAdd, instArgs_app, m6] at H
        rw [instArgs_inst0 _ _ _ _ (by simp)] at H
        div_simpa [lhy, ihy, lq, iq, lr, ir, instArgs_const] using H
    discU := fun x => by
      have H := citeN hc (a3' x) (e9.sound)
      simp only [DivHoles.Δ3, List.length_cons, List.length_nil, Nat.reduceAdd] at H
      have H2 : env.IsDefEq 0 [] (instArgs [unary y, hy, unary x] 3 h.dc) (natBle (unary y) (unary x)) boolTy := by
        div_simpa [lhy, ihy] using H
      exact H2.trans (G.bleU y x)
    thenBeta := fun f x q r _ hq hr => by
      have ⟨lq, iq⟩ := cl hq
      have ⟨lr, ir⟩ := cl hr
      have H := citeN hc (a6 x f q true r hq hr) (e11.sound)
      cases mod <;>
      simp only [DivHoles.Δ6, DivHoles.Δ5, DivHoles.Δ3, List.length_append, List.length_cons, List.length_nil,
        Nat.reduceAdd, DivHoles.stepF, Bool.false_eq_true, ite_false, ite_true, natSucc, instArgs_app,
        instArgs_const, DivHoles.goT, m6, m63] at H <;>
      div_simpa [lhy, ihy, lq, iq, lr, ir] using H
    elseBeta := fun f x q r _ hq hr => by
      have ⟨lq, iq⟩ := cl hq
      have ⟨lr, ir⟩ := cl hr
      have H := citeN hc (a6 x f q false r hq hr) (e12.sound)
      simp only [DivHoles.Δ6, DivHoles.Δ5, DivHoles.Δ3, List.length_append, List.length_cons, List.length_nil,
        Nat.reduceAdd, instArgs_app, m6] at H
      cases mod <;> div_simpa [lhy, ihy, lq, iq, lr, ir] using H
    subU := fun x => by
      have H := citeN hc (a3' x) (e10.sound)
      simp only [DivHoles.Δ3, List.length_cons, List.length_nil, Nat.reduceAdd] at H
      have H2 : env.IsDefEq 0 [] (instArgs [unary y, hy, unary x] 3 h.sb) (natSub (unary x) (unary y)) natTy := by
        div_simpa [lhy, ihy] using H
      exact H2.trans (S.subU x y)
    stepCong := fun a a' e => by
      cases mod
      · simpa [DivHoles.stepF, natSucc, natTy, VExpr.inst] using VEnv.IsDefEq.appDF F.succ e
      · simpa [DivHoles.stepF] using e
    stepU := fun n => by
      cases mod
      · exact tU (n + 1)
      · exact tU n
    recTy := fun f x q r _ hq hr => by
      have ⟨lq, iq⟩ := cl hq
      have ⟨lr, ir⟩ := cl hr
      have H := citeN hc (a6 x f q true r hq hr) (e13.sound)
      simp only [DivHoles.Δ6, DivHoles.Δ5, DivHoles.Δ3, List.length_append, List.length_cons, List.length_nil,
        Nat.reduceAdd, ltT, instArgs_app, instArgs_const, m63] at H
      div_simpa [lhy, ihy, lq, iq, lr, ir] using H
    ltConv := fun f xe xe' q hx hq => by
      have H := citeN hc (D := [natTy, natTy]) (as := [unary f]) (R := [natTy]) (.cons (tU f) .nil)
        (e14.sound)
      have hb : env.HasType 0 [natTy] (ltT (.bvar 0) (unary f)) (.sort .zero) := by div_simpa [] using H
      have hl := cong1 (C := .sort .zero) tN hb hx
      have hl' : env.IsDefEq 0 [] (ltT xe (unary f)) (ltT xe' (unary f)) (.sort .zero) := by
        simpa [ltT, natTy, VExpr.inst, instVar, unary_inst1] using hl
      exact .defeqDF hl' hq
    goArg := fun f xe xe' q hx hq => by
      have H := citeN hc (D := [natTy, h.hyT, natTy]) (as := [unary y, hy, unary f]) (R := [])
        (.cons (tU y) (.cons hhy (.cons (tU f) .nil))) (e15.sound)
      have hg : env.HasType 0 [] (h.goP (unary y) hy (unary f))
          (.forallE natTy (.forallE (ltT (.bvar 0) (unary f)) natTy)) := by div_simpa [lhy, ihy] using H
      have h1 := VEnv.IsDefEq.appDF hg hx
      have h1' : env.IsDefEq 0 [] (.app (h.goP (unary y) hy (unary f)) xe) (.app (h.goP (unary y) hy (unary f)) xe')
          (.forallE (ltT xe (unary f)) natTy) := by
        simpa [ltT, natTy, VExpr.inst, instVar, unary_inst1] using h1
      simpa [DivHoles.goT, DivHoles.goP, natTy, VExpr.inst] using VEnv.IsDefEq.appDF h1' hq
    spec_le := fun x hx => by
      cases mod
      · simpa using (div_spec hy0).1 x hx
      · simpa using (mod_spec (y := y)).1 x hx
    spec_gt := fun x hx => by
      cases mod
      · simpa using (div_spec hy0).2 x hx
      · simpa using (mod_spec (y := y)).2 x hx }
  exact fun f x hx q hq => D.goU hy0 f x hx q hq

end Soulgem.SpecK.NatOps
