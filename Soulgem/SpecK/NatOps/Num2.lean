import Soulgem.SpecK.NatOps.Num3
import Soulgem.Spec.Lit
/-!
# Native comparison and power steps

The kernel reduces `Nat.pow`, `Nat.ble` and `Nat.beq` on literals natively. As with `NatFacts`
(succ, add, mul), the checker certifies each operation's equations once in the environment,
stated at closed unary arguments so they are monotone, and every native step is then a derivation
by induction on the meta-level numbers (`bleU`, `beqU`, `powU`): no `instN`, no `Ordered`.
Prelude: `Nat.pow m 0 = 1`, `Nat.pow m (succ n) = Nat.mul (Nat.pow m n) m`; `Nat.beq` four
cases; `Nat.ble zero _ = true`, `ble (succ _) zero = false`, `ble (succ n) (succ m) = ble n m`.

Operations are grouped in families (`NumFam`); a step needs only its family's facts, so the checker
carries one list of certified families, and a new family is a constructor, not a new field.
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

def boolTy : VExpr := .const ``Bool []
def boolV (b : Bool) : VExpr := .const (if b then ``Bool.true else ``Bool.false) []
def natPow (a b : VExpr) : VExpr := .app (.app (.const ``Nat.pow []) a) b
def natBle (a b : VExpr) : VExpr := .app (.app (.const ``Nat.ble []) a) b
def natBeq (a b : VExpr) : VExpr := .app (.app (.const ``Nat.beq []) a) b

/-- What the checker knows about `Nat.pow`, `Nat.ble`, `Nat.beq` once their equations are
certified; stated at closed arguments, so monotone like `NatFacts`. -/
structure NatFacts2 (env : VEnv) : Prop where
  pow : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.pow []) (.forallE natTy (.forallE natTy natTy))
  ble : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.ble []) (.forallE natTy (.forallE natTy boolTy))
  beq : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.beq []) (.forallE natTy (.forallE natTy boolTy))
  pow_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natPow (unary a) natZero) (unary 1) natTy
  pow_succ : ∀ {U Γ a b}, env.IsDefEq U Γ (natPow (unary a) (natSucc (unary b)))
    (natMul (natPow (unary a) (unary b)) (unary a)) natTy
  ble_zero : ∀ {U Γ b}, env.IsDefEq U Γ (natBle natZero (unary b)) (boolV true) boolTy
  ble_succ_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natBle (natSucc (unary a)) natZero) (boolV false) boolTy
  ble_succ_succ : ∀ {U Γ a b}, env.IsDefEq U Γ (natBle (natSucc (unary a)) (natSucc (unary b)))
    (natBle (unary a) (unary b)) boolTy
  beq_zero_zero : ∀ {U Γ}, env.IsDefEq U Γ (natBeq natZero natZero) (boolV true) boolTy
  beq_zero_succ : ∀ {U Γ b}, env.IsDefEq U Γ (natBeq natZero (natSucc (unary b))) (boolV false) boolTy
  beq_succ_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natBeq (natSucc (unary a)) natZero) (boolV false) boolTy
  beq_succ_succ : ∀ {U Γ a b}, env.IsDefEq U Γ (natBeq (natSucc (unary a)) (natSucc (unary b)))
    (natBeq (unary a) (unary b)) boolTy

namespace NatFacts2
variable {env : VEnv} {U : Nat} {Γ : List VExpr} (F : NatFacts env) (G : NatFacts2 env)
include F G

omit F in
theorem mono {env' : VEnv} (le : env ≤ env') : NatFacts2 env' :=
  ⟨G.pow.mono le, G.ble.mono le, G.beq.mono le, G.pow_zero.mono le, G.pow_succ.mono le,
    G.ble_zero.mono le, G.ble_succ_zero.mono le, G.ble_succ_succ.mono le, G.beq_zero_zero.mono le,
    G.beq_zero_succ.mono le, G.beq_succ_zero.mono le, G.beq_succ_succ.mono le⟩

omit F in
theorem bleU : ∀ a b, env.IsDefEq U Γ (natBle (unary a) (unary b)) (boolV (decide (a ≤ b))) boolTy
  | 0, b => by simpa [unary] using G.ble_zero (b := b)
  | a + 1, 0 => by simpa [unary] using G.ble_succ_zero (a := a)
  | a + 1, b + 1 => by simpa [unary] using G.ble_succ_succ.trans (bleU a b)

omit F in
theorem beqU : ∀ a b, env.IsDefEq U Γ (natBeq (unary a) (unary b)) (boolV (decide (a = b))) boolTy
  | 0, 0 => by simpa [unary] using G.beq_zero_zero
  | 0, b + 1 => by simpa [unary] using G.beq_zero_succ (b := b)
  | a + 1, 0 => by simpa [unary] using G.beq_succ_zero (a := a)
  | a + 1, b + 1 => by simpa [unary] using G.beq_succ_succ.trans (beqU a b)

theorem powU (a : Nat) : ∀ b, env.IsDefEq U Γ (natPow (unary a) (unary b)) (unary (a ^ b)) natTy
  | 0 => G.pow_zero
  | b + 1 => G.pow_succ.trans ((NatFacts.app2 F.mul (powU a b) (F.unary_ty a)).trans (F.mulU _ _))

end NatFacts2


/-! ## Division and remainder: the facts and the untrusted holes (a file that this repository does not hold; the holes ride in
`Conv`, so they are defined before it, and nothing here is proved about them) -/

def app2 (c : Name) (a b : VExpr) : VExpr := .app (.app (.const c []) a) b

/-- What the native step on `Nat.div`/`Nat.mod` reads (a file that this repository does not hold §2). -/
structure NatFactsDiv (env : VEnv) : Prop where
  div : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.div []) (.forallE natTy (.forallE natTy natTy))
  mod : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.mod []) (.forallE natTy (.forallE natTy natTy))
  divU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.div (unary a) (unary b)) (unary (a / b)) natTy
  modU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.mod (unary a) (unary b)) (unary (a % b)) natTy

theorem NatFactsDiv.mono {env env' : VEnv} (D : NatFactsDiv env) (le : env ≤ env') : NatFactsDiv env' :=
  ⟨D.div.mono le, D.mod.mono le, fun a b => (D.divU a b).mono le, fun a b => (D.modU a b).mono le⟩

/-- What the native step on `Nat.shiftLeft`/`Nat.shiftRight` reads (a file that this repository does not hold). -/
structure NatFactsShift (env : VEnv) : Prop where
  shl : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.shiftLeft []) (.forallE natTy (.forallE natTy natTy))
  shr : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.shiftRight []) (.forallE natTy (.forallE natTy natTy))
  shlU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.shiftLeft (unary a) (unary b)) (unary (a <<< b)) natTy
  shrU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.shiftRight (unary a) (unary b)) (unary (a >>> b)) natTy

theorem NatFactsShift.mono {env env' : VEnv} (H : NatFactsShift env) (le : env ≤ env') : NatFactsShift env' :=
  ⟨H.shl.mono le, H.shr.mono le, fun a b => (H.shlU a b).mono le, fun a b => (H.shrU a b).mono le⟩

/-- `Nat.land`, `Nat.lor` and `Nat.xor` compute on numerals (the bits family, a file that this repository does not hold). -/
structure NatFactsBits (env : VEnv) : Prop where
  land : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.land []) (.forallE natTy (.forallE natTy natTy))
  lor : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.lor []) (.forallE natTy (.forallE natTy natTy))
  xor : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.xor []) (.forallE natTy (.forallE natTy natTy))
  landU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.land (unary a) (unary b)) (unary (a &&& b)) natTy
  lorU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.lor (unary a) (unary b)) (unary (a ||| b)) natTy
  xorU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.xor (unary a) (unary b)) (unary (a ^^^ b)) natTy

theorem NatFactsBits.mono {env env' : VEnv} (H : NatFactsBits env) (le : env ≤ env') : NatFactsBits env' :=
  ⟨H.land.mono le, H.lor.mono le, H.xor.mono le, fun a b => (H.landU a b).mono le,
    fun a b => (H.lorU a b).mono le, fun a b => (H.xorU a b).mono le⟩

/-- The untrusted parts of the template, read off the compiled terms by Gen. Soundness never reads where they came
from: every use is behind a checked equation, so a wrong hole only fails certification. Telescopes are written
outermost first: Δ3 = [y, hy, x], Δ5 = Δ3 ++ [f, q], Δ6 = Δ5 ++ [r]. -/
structure DivHoles where
  /-- `Nat.div.go` or `Nat.modCore.go`. -/
  go : Name
  /-- `hy`'s binder type, open in [y]. -/
  hyT : VExpr
  /-- The unfolded step (open in Δ5), the casesOn at `b` (Δ5 ++ [b]), the two branches (Δ5). -/
  dt : VExpr
  cs : VExpr
  th : VExpr
  el : VExpr
  /-- The discriminant, the reflected proof, `x - y` (Δ3), and `Reflects b (y ≤ x)` (Δ3 ++ [b]). -/
  dc : VExpr
  rf : VExpr
  sb : VExpr
  rt : VExpr
  /-- The recursive call's proof (Δ6). -/
  rp : VExpr
  v : VLevel
  w : VLevel
  deriving Inhabited

/-- One `dite` test open in `[Nat, Nat]`: `cs` and `rt` are open in `[Nat, Nat, Bool]`, the rest in `[Nat, Nat]`.
The holes are untrusted (Gen reads them off the compiled terms); every use is behind a checked equation. -/
structure TestTpl where
  dt : VExpr
  cs : VExpr
  th : VExpr
  el : VExpr
  dc : VExpr
  rf : VExpr
  rt : VExpr
  v : VLevel
  w : VLevel
  deriving Inhabited

/-- The family's holes: the two go templates, the two entries and `Nat.mod`'s test (all from Gen, untrusted). -/
structure DivModHoles where
  div : DivHoles
  modc : DivHoles
  eDiv : TestTpl
  eMod : TestTpl
  mTest : TestTpl
  deriving Inhabited

/-- The shared fix layer's holes (a file that this repository does not hold §11; lemmas in NumFix.lean): functions compiled through
`WellFounded.Nat.fix` over the PSigma state. Untrusted, every use behind a checked row. -/
structure FixHoles where
  al : VExpr
  pmk : VExpr
  hm : VExpr
  go : VExpr
  F : VExpr
  fix : VExpr
  recT : VExpr
  recP : VExpr
  fuel : VExpr
  pf : VExpr
  eg : VExpr
  eagerT : TestTpl
  deriving Inhabited

/-- The bits holes (Gen fills them from the compiled `Nat.bitwise`): the fix layer's, the five
  tests' (T1 `n = 0`,
C1 `f false true`, T2 `m = 0`, C2 `f true false`, K the parity test), the recursive call's proof `kp`, and the
Bool functions `Nat.land`, `Nat.lor`, `Nat.xor` pass to `Nat.bitwise` (read off their compiled values). -/
structure BitsHoles where
  fx : FixHoles
  t1 : TestTpl
  c1 : TestTpl
  t2 : TestTpl
  c2 : TestTpl
  tk : TestTpl
  kp : VExpr
  gAnd : VExpr
  gOr : VExpr
  gXor : VExpr
  deriving Inhabited

/-- What the native step on `Nat.gcd` reads (a file that this repository does not hold §14). -/
structure NatFactsGcd (env : VEnv) : Prop where
  gcd : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.gcd []) (.forallE natTy (.forallE natTy natTy))
  gcdU : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 ``Nat.gcd (unary a) (unary b)) (unary (Nat.gcd a b)) natTy

theorem NatFactsGcd.mono {env env' : VEnv} (H : NatFactsGcd env) (le : env ≤ env') : NatFactsGcd env' :=
  ⟨H.gcd.mono le, fun a b => (H.gcdU a b).mono le⟩

/-- The gcd holes (Gen fills them from the compiled `Nat.gcd`): the fix layer's, the test `a = 0`,
  and the tail
call's proof `kp`. -/
structure GcdHoles where
  fx : FixHoles
  t : TestTpl
  kp : VExpr
  deriving Inhabited

/-- A literal's image `natB n` (Spec/Lit.lean) is its unary chain: what the `lit` family needs. It holds once the
Nat block is in the environment (`natB_defeq_unary`, from `NatIn`). -/
def LitFacts (env : VEnv) : Prop :=
  ∀ {U : Nat} {Γ : List VExpr} (n : Nat), env.IsDefEq U Γ (Soulgem.Spec.natB n) (unary n) natTy

/-- Operation families the checker certifies natively. A step needs only its family's facts, so
a new family is a new constructor here, not a new field in `Conv` or `St` (Moses). -/
inductive NumFam where
  | arith  -- succ, add, mul (THM-10)
  | cmp    -- pow, ble, beq
  | sub    -- pred, sub
  | divmod -- div, mod (a file that this repository does not hold)
  | shifts -- shiftLeft, shiftRight (a file that this repository does not hold)
  | bits -- land, lor, xor (a file that this repository does not hold)
  | gcd -- gcd (a file that this repository does not hold §14)
  /-- Spec_K's literal image `natB n` (Spec/Lit.lean) as the steps' literal (`Cert.natB`): holds once the Nat block
  is in the environment (`NatIn`), which the driver reads from the admitted records (`AdmitsK.natIn`), so no
  environment check certifies it and it is not in `NumFam.all`. -/
  | lit
  deriving DecidableEq

/-- What a family needs from the environment. -/
def NumFam.Facts (env : VEnv) : NumFam → Prop
  | .arith => NatFacts env
  | .cmp => NatFacts env ∧ NatFacts2 env
  | .sub => NatFacts env ∧ NatFactsSub env
  | .divmod => NatFacts env ∧ NatFacts2 env ∧ NatFactsSub env ∧ NatFactsDiv env
  | .shifts => NatFacts env ∧ NatFactsShift env
  | .bits => NatFacts env ∧ NatFactsBits env
  | .gcd => NatFacts env ∧ NatFactsGcd env
  | .lit => LitFacts env

/-- Each family's operations, the one map from operations to families: a family is certified when
one of its operations (or `Nat.mul`, which its equations' numerals need) is admitted, and the
fold's FAMS lines report by it. -/
def NumFam.ops : NumFam → List Name
  | .arith => [``Nat.add, ``Nat.mul]
  | .cmp => [``Nat.pow, ``Nat.ble, ``Nat.beq]
  | .sub => [``Nat.pred, ``Nat.sub]
  | .divmod => [``Nat.div, ``Nat.mod]
  | .shifts => [``Nat.shiftLeft, ``Nat.shiftRight]
  | .bits => [``Nat.land, ``Nat.lor, ``Nat.xor]
  | .gcd => [``Nat.gcd]
  | .lit => []

def NumFam.all : List NumFam := [.arith, .cmp, .sub, .divmod, .shifts, .bits, .gcd]

/-- The families whose facts a family's certification uses (M2A-7): certified only once they hold. -/
def NumFam.needs : NumFam → List NumFam
  | .arith => [] | .cmp => [.arith] | .sub => [.arith] | .divmod => [.arith, .cmp, .sub]
  | .shifts => [.arith, .divmod]
  | .bits => [.arith, .cmp, .divmod]
  | .gcd => [.arith, .cmp, .divmod]
  | .lit => []

def NumFam.label : NumFam → String
  | .arith => "arith" | .cmp => "cmp" | .sub => "sub" | .divmod => "divmod" | .shifts => "shifts" | .bits => "bits"
  | .gcd => "gcd" | .lit => "lit"

/-- Whether admitting `n` should attempt to certify `f`: at any family's operation, so a family whose own operations
were admitted before the families it needs is retried when they arrive. -/
def NumFam.trigger (_ : NumFam) (n : Name) : Bool := NumFam.all.any (·.ops.contains n)

theorem NumFam.Facts.mono {env env' : VEnv} (le : env ≤ env') : ∀ {f : NumFam}, f.Facts env → f.Facts env'
  | .arith, h => NatFacts.mono h le
  | .cmp, h => ⟨h.1.mono le, NatFacts2.mono h.2 le⟩
  | .sub, h => ⟨h.1.mono le, NatFactsSub.mono h.2 le⟩
  | .divmod, h => ⟨h.1.mono le, NatFacts2.mono h.2.1 le, NatFactsSub.mono h.2.2.1 le, h.2.2.2.mono le⟩
  | .shifts, h => ⟨h.1.mono le, h.2.mono le⟩
  | .bits, h => ⟨h.1.mono le, h.2.mono le⟩
  | .gcd, h => ⟨h.1.mono le, h.2.mono le⟩
  | .lit, h => fun n => (h n).mono le

/-- A native step on numerals: the literal-to-constructor step, the arithmetic, and the comparisons
and powers, each at the price of an equality test against `num`. -/
inductive NatStep where
  | succ (n : Nat)
  | add (a b : Nat)
  | mul (a b : Nat)
  | pow (a b : Nat)
  | ble (a b : Nat)
  | beq (a b : Nat)
  | sub (a b : Nat)
  | div (a b : Nat)
  | mod (a b : Nat)
  | shl (a b : Nat)
  | shr (a b : Nat)
  | land (a b : Nat)
  | lor (a b : Nat)
  | xor (a b : Nat)
  | gcd (a b : Nat)
  deriving Inhabited

def NatStep.fam : NatStep → NumFam
  | .succ _ | .add .. | .mul .. => .arith
  | .sub .. => .sub
  | .div .. | .mod .. => .divmod
  | .shl .. | .shr .. => .shifts
  | .land .. | .lor .. | .xor .. => .bits
  | .gcd .. => .gcd
  | _ => .cmp

def NatStep.lhs : NatStep → VExpr
  | .succ n => num (n + 1)
  | .add a b => natAdd (num a) (num b)
  | .mul a b => natMul (num a) (num b)
  | .pow a b => natPow (num a) (num b)
  | .ble a b => natBle (num a) (num b)
  | .beq a b => natBeq (num a) (num b)
  | .sub a b => natSub (num a) (num b)
  | .div a b => app2 ``Nat.div (num a) (num b)
  | .mod a b => app2 ``Nat.mod (num a) (num b)
  | .shl a b => app2 ``Nat.shiftLeft (num a) (num b)
  | .shr a b => app2 ``Nat.shiftRight (num a) (num b)
  | .land a b => app2 ``Nat.land (num a) (num b)
  | .lor a b => app2 ``Nat.lor (num a) (num b)
  | .xor a b => app2 ``Nat.xor (num a) (num b)
  | .gcd a b => app2 ``Nat.gcd (num a) (num b)

def NatStep.rhs : NatStep → VExpr
  | .succ n => natSucc (num n)
  | .add a b => num (a + b)
  | .mul a b => num (a * b)
  | .pow a b => num (a ^ b)
  | .ble a b => boolV (decide (a ≤ b))
  | .beq a b => boolV (decide (a = b))
  | .sub a b => num (a - b)
  | .div a b => num (a / b)
  | .mod a b => num (a % b)
  | .shl a b => num (a <<< b)
  | .shr a b => num (a >>> b)
  | .land a b => num (a &&& b)
  | .lor a b => num (a ||| b)
  | .xor a b => num (a ^^^ b)
  | .gcd a b => num (Nat.gcd a b)

def NatStep.ty : NatStep → VExpr
  | .ble .. | .beq .. => boolTy
  | _ => natTy

/-- The step for operation `op` on numerals `a`, `b`, if the checker has one: the single map from
operations to steps (and so to families) that the search uses. It declines powers and shifts
with count above 2^24, the search's cap, so it declines more than the kernel, whose bounds are a
count up to 2^32 - 1 (type_checker.cpp 308-313; on a shift, only of a nonzero value, 651-654) and
a result under `LEAN_NAT_MAX_SIZE` (626-656); `NatStep.ofOpB?` (Step.lean) takes the kernel's.
Spec has no such bound: such a step is still sound. -/
def NatStep.ofOp? (op : Name) (a b : Nat) : Option NatStep :=
  if op == ``Nat.add then some (.add a b) else if op == ``Nat.mul then some (.mul a b)
  else if op == ``Nat.sub then some (.sub a b)
  else if op == ``Nat.div then some (.div a b) else if op == ``Nat.mod then some (.mod a b)
  else if op == ``Nat.ble then some (.ble a b) else if op == ``Nat.beq then some (.beq a b)
  else if op == ``Nat.pow && b ≤ 2 ^ 24 then some (.pow a b)
  else if op == ``Nat.shiftLeft && b ≤ 2 ^ 24 then some (.shl a b)
  else if op == ``Nat.shiftRight then some (.shr a b)
  else if op == ``Nat.land then some (.land a b)
  else if op == ``Nat.lor then some (.lor a b)
  else if op == ``Nat.xor then some (.xor a b)
  else if op == ``Nat.gcd then some (.gcd a b) else none

/-- A step is a derivation once its family's facts hold. -/
theorem NatStep.sound {env : VEnv} {U : Nat} {Γ : List VExpr} :
    ∀ q : NatStep, q.fam.Facts env → env.IsDefEq U Γ q.lhs q.rhs q.ty
  | .succ n, (F : NatFacts env) => (F.num_eq (n + 1)).trans (.appDF F.succ (F.num_eq n).symm)
  | .add a b, (F : NatFacts env) =>
    (NatFacts.app2 F.add (F.num_eq a) (F.num_eq b)).trans ((F.addU a b).trans (F.num_eq _).symm)
  | .mul a b, (F : NatFacts env) =>
    (NatFacts.app2 F.mul (F.num_eq a) (F.num_eq b)).trans ((F.mulU a b).trans (F.num_eq _).symm)
  | .pow a b, ⟨F, G⟩ =>
    (NatFacts.app2 G.pow (F.num_eq a) (F.num_eq b)).trans ((G.powU F a b).trans (F.num_eq _).symm)
  | .ble a b, ⟨F, G⟩ => (NatFacts.app2 G.ble (F.num_eq a) (F.num_eq b)).trans (G.bleU a b)
  | .beq a b, ⟨F, G⟩ => (NatFacts.app2 G.beq (F.num_eq a) (F.num_eq b)).trans (G.beqU a b)
  | .sub a b, ⟨F, S⟩ =>
    (NatFacts.app2 S.sub (F.num_eq a) (F.num_eq b)).trans ((S.subU a b).trans (F.num_eq _).symm)
  | .div a b, ⟨F, _, _, D⟩ =>
    (NatFacts.app2 D.div (F.num_eq a) (F.num_eq b)).trans ((D.divU a b).trans (F.num_eq _).symm)
  | .mod a b, ⟨F, _, _, D⟩ =>
    (NatFacts.app2 D.mod (F.num_eq a) (F.num_eq b)).trans ((D.modU a b).trans (F.num_eq _).symm)
  | .shl a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.shl (F.num_eq a) (F.num_eq b)).trans ((H.shlU a b).trans (F.num_eq _).symm)
  | .shr a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.shr (F.num_eq a) (F.num_eq b)).trans ((H.shrU a b).trans (F.num_eq _).symm)
  | .land a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.land (F.num_eq a) (F.num_eq b)).trans ((H.landU a b).trans (F.num_eq _).symm)
  | .lor a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.lor (F.num_eq a) (F.num_eq b)).trans ((H.lorU a b).trans (F.num_eq _).symm)
  | .xor a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.xor (F.num_eq a) (F.num_eq b)).trans ((H.xorU a b).trans (F.num_eq _).symm)
  | .gcd a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.gcd (F.num_eq a) (F.num_eq b)).trans ((H.gcdU a b).trans (F.num_eq _).symm)

/-- The checker's view: the families certified so far (a list in `Conv`/`St`, one field). -/
def certified (fams : List NumFam) (q : NatStep) : Bool := fams.contains q.fam

theorem certified_sound {env : VEnv} {fams : List NumFam} (H : ∀ f ∈ fams, f.Facts env)
    {U Γ} {q : NatStep} (h : certified fams q = true) : env.IsDefEq U Γ q.lhs q.rhs q.ty :=
  q.sound (H _ (by simpa [certified] using h))

/-- The left side of a step at literal images. -/
def NatStep.lhsB : NatStep → VExpr
  | .succ n => Soulgem.Spec.natB (n + 1)
  | .add a b => natAdd (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .mul a b => natMul (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .pow a b => natPow (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .ble a b => natBle (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .beq a b => natBeq (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .sub a b => natSub (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .div a b => app2 ``Nat.div (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .mod a b => app2 ``Nat.mod (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .shl a b => app2 ``Nat.shiftLeft (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .shr a b => app2 ``Nat.shiftRight (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .land a b => app2 ``Nat.land (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .lor a b => app2 ``Nat.lor (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .xor a b => app2 ``Nat.xor (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)
  | .gcd a b => app2 ``Nat.gcd (Soulgem.Spec.natB a) (Soulgem.Spec.natB b)

/-- The right side of a step at literal images. -/
def NatStep.rhsB : NatStep → VExpr
  | .succ n => natSucc (Soulgem.Spec.natB n)
  | .add a b => Soulgem.Spec.natB (a + b)
  | .mul a b => Soulgem.Spec.natB (a * b)
  | .pow a b => Soulgem.Spec.natB (a ^ b)
  | .ble a b => boolV (decide (a ≤ b))
  | .beq a b => boolV (decide (a = b))
  | .sub a b => Soulgem.Spec.natB (a - b)
  | .div a b => Soulgem.Spec.natB (a / b)
  | .mod a b => Soulgem.Spec.natB (a % b)
  | .shl a b => Soulgem.Spec.natB (a <<< b)
  | .shr a b => Soulgem.Spec.natB (a >>> b)
  | .land a b => Soulgem.Spec.natB (a &&& b)
  | .lor a b => Soulgem.Spec.natB (a ||| b)
  | .xor a b => Soulgem.Spec.natB (a ^^^ b)
  | .gcd a b => Soulgem.Spec.natB (Nat.gcd a b)

/-- Every native step is a Spec defeq at the literals' images `natB` once its family holds and `natB n ≡ unary n`
(`LitFacts`): `NatStep.sound` with `hL` for `num_eq`. -/
theorem NatStep.soundL {env : VEnv} {U : Nat} {Γ : List VExpr} (hL : LitFacts env) :
    ∀ q : NatStep, q.fam.Facts env → env.IsDefEq U Γ q.lhsB q.rhsB q.ty
  | .succ n, (F : NatFacts env) =>
    (hL (n + 1)).trans (.appDF F.succ (hL n).symm)
  | .add a b, (F : NatFacts env) =>
    (NatFacts.app2 F.add (hL a) (hL b)).trans
      ((F.addU a b).trans (hL _).symm)
  | .mul a b, (F : NatFacts env) =>
    (NatFacts.app2 F.mul (hL a) (hL b)).trans
      ((F.mulU a b).trans (hL _).symm)
  | .pow a b, ⟨F, G⟩ =>
    (NatFacts.app2 G.pow (hL a) (hL b)).trans
      ((G.powU F a b).trans (hL _).symm)
  | .ble a b, ⟨F, G⟩ =>
    (NatFacts.app2 G.ble (hL a) (hL b)).trans (G.bleU a b)
  | .beq a b, ⟨F, G⟩ =>
    (NatFacts.app2 G.beq (hL a) (hL b)).trans (G.beqU a b)
  | .sub a b, ⟨F, S⟩ =>
    (NatFacts.app2 S.sub (hL a) (hL b)).trans
      ((S.subU a b).trans (hL _).symm)
  | .div a b, ⟨F, _, _, D⟩ =>
    (NatFacts.app2 D.div (hL a) (hL b)).trans
      ((D.divU a b).trans (hL _).symm)
  | .mod a b, ⟨F, _, _, D⟩ =>
    (NatFacts.app2 D.mod (hL a) (hL b)).trans
      ((D.modU a b).trans (hL _).symm)
  | .shl a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.shl (hL a) (hL b)).trans
      ((H.shlU a b).trans (hL _).symm)
  | .shr a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.shr (hL a) (hL b)).trans
      ((H.shrU a b).trans (hL _).symm)
  | .land a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.land (hL a) (hL b)).trans
      ((H.landU a b).trans (hL _).symm)
  | .lor a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.lor (hL a) (hL b)).trans
      ((H.lorU a b).trans (hL _).symm)
  | .xor a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.xor (hL a) (hL b)).trans
      ((H.xorU a b).trans (hL _).symm)
  | .gcd a b, ⟨F, H⟩ =>
    (NatFacts.app2 H.gcd (hL a) (hL b)).trans
      ((H.gcdU a b).trans (hL _).symm)

/-- A certified family set with the `lit` family gives every step it covers, at literal images. -/
theorem certified_soundL {env : VEnv} {fams : List NumFam} (hL : LitFacts env)
    (H : ∀ f ∈ fams, f.Facts env) {U Γ} {q : NatStep} (h : certified fams q = true) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundL hL (H _ (by simpa [certified] using h))

end Soulgem.SpecK.NatOps
