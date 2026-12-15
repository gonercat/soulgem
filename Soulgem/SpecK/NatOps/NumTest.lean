import Soulgem.SpecK.NatOps.Num2
/-!
# Decided tests and fuel recursions

Meta-level lemmas, stated where certification can deliver their hypotheses:
- everything at `Γ = []`; the final weakening to any `Γ` is `weak0C`, once, outside this file;
- `dite`'s `Bool.casesOn` motive is dependent, `fun b => Bool.Reflects b c → Nat`: the casesOn term
  `cs b` has a
  Π-type whose domain mentions `b`, so the test needs a dependent congruence (`congD`) and the reflected proof is
  retyped along the decided discriminant (`TestD.reflAt`);
- the recursive proof is the compiled one, taking the reflected `r` (no abstracted `q'`);
- the fuel induction is generic in the result (`stepF`, `sv`, `base`, `spec`), so `Nat.div.go` and `Nat.modCore.go`
  share it.
Nothing here is certified: the family checks (certifyDiv) deliver each hypothesis.
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr Soulgem.SpecK.NatOps

variable {env : VEnv} {U : Nat} {Γ : List VExpr}

/-- Congruence through a one-variable body whose typing is certified with that variable free (non-dependent). -/
theorem cong1 {A body C d d' : VExpr} {u : VLevel}
    (hA : env.HasType U Γ A (.sort u)) (hb : env.HasType U (A :: Γ) body C.lift) (hd : env.IsDefEq U Γ d d' A) :
    env.IsDefEq U Γ (body.inst d) (body.inst d') C := by
  have h1 := VEnv.IsDefEq.appDF (.lamDF hA hb) hd
  have b1 := VEnv.IsDefEq.beta hb (hd.trans hd.symm)
  have b2 := VEnv.IsDefEq.beta hb (hd.symm.trans hd)
  simp only [VExpr.inst_lift] at h1 b1 b2
  exact b1.symm.trans (h1.trans b2)

/-- Dependent congruence: `instDF`'s argument without `Ordered`, the type family's congruence given by `cong1` at
sort type from its certified typing. -/
theorem congD {A body B d d' : VExpr} {u v : VLevel}
    (hA : env.HasType U Γ A (.sort u)) (hb : env.HasType U (A :: Γ) body B)
    (hB : env.HasType U (A :: Γ) B (.sort v)) (hd : env.IsDefEq U Γ d d' A) :
    env.IsDefEq U Γ (body.inst d) (body.inst d') (B.inst d) :=
  have hi : env.IsDefEq U Γ (B.inst d) (B.inst d') (.sort v) := cong1 (C := .sort v) hA hB hd
  (VEnv.IsDefEq.beta hb (hd.trans hd.symm)).symm.trans <|
    (VEnv.IsDefEq.appDF (.lamDF hA hb) hd).trans <|
      .defeqDF hi.symm (VEnv.IsDefEq.beta hb (hd.symm.trans hd))

/-- A decided test, `dite` unfolded to `Bool.casesOn` with its dependent motive. `cs b : Reflects b c → Nat` is the
casesOn term at discriminant `b`; `rflT b` is `Reflects b c`. The iota facts are open in `r`, delivered for every
closed `r` (citeN's partial form at use). -/
structure TestD (env : VEnv) (U : Nat) (v w : VLevel) (dite t e disc refl : VExpr) (cs rflT : VExpr → VExpr) :
    Prop where
  boolSort : env.HasType U [] boolTy (.sort (.succ .zero))
  unf : env.IsDefEq U [] dite (.app (cs disc) refl) natTy
  csTy : env.HasType U [boolTy] (cs (.bvar 0)) (.forallE (rflT (.bvar 0)) natTy)
  famTy : env.HasType U [boolTy] (.forallE (rflT (.bvar 0)) natTy) (.sort v)
  rflFam : env.HasType U [boolTy] (rflT (.bvar 0)) (.sort w)
  csSub : ∀ d, (cs (.bvar 0)).inst d = cs d
  rflSub : ∀ d, (rflT (.bvar 0)).inst d = rflT d
  reflTy : env.HasType U [] refl (rflT disc)
  iotaT : ∀ r, env.HasType U [] r (rflT (boolV true)) →
    env.IsDefEq U [] (.app (cs (boolV true)) r) (.app t r) natTy
  iotaE : ∀ r, env.HasType U [] r (rflT (boolV false)) →
    env.IsDefEq U [] (.app (cs (boolV false)) r) (.app e r) natTy

namespace TestD
variable {v w : VLevel} {dite t e disc refl : VExpr} {cs rflT : VExpr → VExpr}

/-- The reflected proof, retyped along the decided discriminant. -/
theorem reflAt (T : TestD env U v w dite t e disc refl cs rflT) {b : Bool}
    (hb : env.IsDefEq U [] disc (boolV b) boolTy) : env.HasType U [] refl (rflT (boolV b)) := by
  have h := cong1 (C := .sort w) T.boolSort T.rflFam hb
  rw [T.rflSub, T.rflSub] at h
  exact .defeqDF h T.reflTy

/-- `testU`: once the discriminant is decided, `dite` is the branch applied to the reflected proof. -/
theorem testU (T : TestD env U v w dite t e disc refl cs rflT) {b : Bool}
    (hb : env.IsDefEq U [] disc (boolV b) boolTy) :
    env.IsDefEq U [] dite (.app (cond b t e) refl) natTy := by
  have hc := congD T.boolSort T.csTy T.famTy hb
  rw [T.csSub, T.csSub] at hc
  simp only [VExpr.inst, T.rflSub, natTy] at hc
  have ha := VEnv.IsDefEq.appDF hc T.reflTy
  simp only [VExpr.inst] at ha
  cases b
  · exact T.unf.trans (ha.trans (T.iotaE _ (T.reflAt hb)))
  · exact T.unf.trans (ha.trans (T.iotaT _ (T.reflAt hb)))

end TestD

/-- Atomic facts for a fuel recursion `go y hy f x q` at `Γ = []` (`Nat.div.go`: `stepF a = a + 1`, `base = 0`;
`Nat.modCore.go`: `stepF a = a`, `base x = x`). The recursive proof `recP f x q r` is the compiled one, taking the
reflected `r : y ≤ x`. -/
structure FuelGo (env : VEnv) (U y : Nat) where
  go : Nat → VExpr → VExpr → VExpr
  lt : VExpr → Nat → VExpr
  dite : Nat → Nat → VExpr → VExpr
  thenB : Nat → Nat → VExpr → VExpr
  elseB : Nat → Nat → VExpr → VExpr
  disc : Nat → VExpr
  cs : Nat → Nat → VExpr → VExpr → VExpr
  rflT : Nat → VExpr → VExpr
  refl : Nat → VExpr
  subT : Nat → VExpr
  recP : Nat → Nat → VExpr → VExpr → VExpr
  stepF : VExpr → VExpr
  sv : Nat → Nat
  base : Nat → Nat
  spec : Nat → Nat
  v : VLevel
  w : VLevel
  stepEq : ∀ f x q, env.HasType U [] q (lt (unary x) (f + 1)) →
    env.IsDefEq U [] (go (f + 1) (unary x) q) (dite f x q) natTy
  test : ∀ f x q, env.HasType U [] q (lt (unary x) (f + 1)) →
    TestD env U v w (dite f x q) (thenB f x q) (elseB f x q) (disc x) (refl x) (cs f x q) (rflT x)
  discU : ∀ x, env.IsDefEq U [] (disc x) (boolV (decide (y ≤ x))) boolTy
  thenBeta : ∀ f x q r, y ≤ x → env.HasType U [] q (lt (unary x) (f + 1)) →
    env.HasType U [] r (rflT x (boolV true)) →
    env.IsDefEq U [] (.app (thenB f x q) r) (stepF (go f (subT x) (recP f x q r))) natTy
  elseBeta : ∀ f x q r, ¬ y ≤ x → env.HasType U [] q (lt (unary x) (f + 1)) →
    env.HasType U [] r (rflT x (boolV false)) →
    env.IsDefEq U [] (.app (elseB f x q) r) (unary (base x)) natTy
  subU : ∀ x, env.IsDefEq U [] (subT x) (unary (x - y)) natTy
  stepCong : ∀ a a', env.IsDefEq U [] a a' natTy → env.IsDefEq U [] (stepF a) (stepF a') natTy
  stepU : ∀ n, env.IsDefEq U [] (stepF (unary n)) (unary (sv n)) natTy
  recTy : ∀ f x q r, y ≤ x → env.HasType U [] q (lt (unary x) (f + 1)) →
    env.HasType U [] r (rflT x (boolV true)) → env.HasType U [] (recP f x q r) (lt (subT x) f)
  ltConv : ∀ f xe xe' q, env.IsDefEq U [] xe xe' natTy → env.HasType U [] q (lt xe f) →
    env.HasType U [] q (lt xe' f)
  goArg : ∀ f xe xe' q, env.IsDefEq U [] xe xe' natTy → env.HasType U [] q (lt xe f) →
    env.IsDefEq U [] (go f xe q) (go f xe' q) natTy
  spec_le : ∀ x, y ≤ x → spec x = sv (spec (x - y))
  spec_gt : ∀ x, ¬ y ≤ x → spec x = base x

namespace FuelGo
variable {y : Nat} (D : FuelGo env U y)

/-- `goU`: `go y _ f x q ≡ spec x` for every fuel above `x`, by induction on the fuel. -/
theorem goU (hy : 0 < y) : ∀ f x, x < f → ∀ q, env.HasType U [] q (D.lt (unary x) f) →
    env.IsDefEq U [] (D.go f (unary x) q) (unary (D.spec x)) natTy
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, x, h, q, hq => by
    have T := D.test f x q hq
    by_cases hle : y ≤ x
    · have hb : env.IsDefEq U [] (D.disc x) (boolV true) boolTy := by
        simpa [decide_eq_true hle] using D.discU x
      have hr := D.recTy f x q _ hle hq (T.reflAt hb)
      have ih := goU hy f (x - y) (by omega) _ (D.ltConv f _ _ _ (D.subU x) hr)
      have hg := D.goArg f _ _ _ (D.subU x) hr
      have ht := T.testU hb
      simp only [Bool.cond_true] at ht
      rw [D.spec_le x hle]
      exact (D.stepEq f x q hq).trans <| ht.trans <| (D.thenBeta f x q _ hle hq (T.reflAt hb)).trans <|
        (D.stepCong _ _ (hg.trans ih)).trans (D.stepU _)
    · have hb : env.IsDefEq U [] (D.disc x) (boolV false) boolTy := by
        simpa [decide_eq_false hle] using D.discU x
      have ht := T.testU hb
      simp only [Bool.cond_false] at ht
      rw [D.spec_gt x hle]
      exact (D.stepEq f x q hq).trans (ht.trans (D.elseBeta f x q _ hle hq (T.reflAt hb)))

end FuelGo

/-- The two instances' arithmetic: `Nat.div.go` and `Nat.modCore.go` meet `spec_le`/`spec_gt`. -/
theorem div_spec {y : Nat} (hy : 0 < y) : (∀ x, y ≤ x → x / y = (x - y) / y + 1) ∧ (∀ x, ¬ y ≤ x → x / y = 0) :=
  ⟨fun _ h => Nat.div_eq_sub_div hy h, fun _ h => Nat.div_eq_of_lt (by omega)⟩

theorem mod_spec {y : Nat} : (∀ x : Nat, y ≤ x → x % y = (x - y) % y) ∧ (∀ x : Nat, ¬ y ≤ x → x % y = x) :=
  ⟨fun _ h => Nat.mod_eq_sub_mod h, fun _ h => Nat.mod_eq_of_lt (by omega)⟩

end Soulgem.SpecK.NatOps

