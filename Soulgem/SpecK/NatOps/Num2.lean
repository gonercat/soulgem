module

public import Soulgem.SpecK.NatOps.Num3
public import Soulgem.Spec.Lit
import all Init.Data.Format.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Data.String.Legacy
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Native comparison and power steps -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

def boolTy : VExpr := .const ``Bool []
def boolV (b : Bool) : VExpr := .const (if b then ``Bool.true else ``Bool.false) []
def natPow (a b : VExpr) : VExpr := .app (.app (.const ``Nat.pow []) a) b
def natBle (a b : VExpr) : VExpr := .app (.app (.const ``Nat.ble []) a) b
def natBeq (a b : VExpr) : VExpr := .app (.app (.const ``Nat.beq []) a) b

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


/-! ## Division and remainder: the facts and the untrusted holes (a file that this repository does not hold; the holes ride in -/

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

structure DivHoles where
  go : Name
  hyT : VExpr
  dt : VExpr
  cs : VExpr
  th : VExpr
  el : VExpr
  dc : VExpr
  rf : VExpr
  sb : VExpr
  rt : VExpr
  rp : VExpr
  v : VLevel
  w : VLevel
  deriving Inhabited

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

structure GcdHoles where
  fx : FixHoles
  t : TestTpl
  kp : VExpr
  deriving Inhabited

def LitFacts (env : VEnv) : Prop :=
  ∀ {U : Nat} {Γ : List VExpr} (n : Nat), env.IsDefEq U Γ (Soulgem.Spec.natB n) (unary n) natTy

namespace Op

/-- `Nat.zero` and `Nat.succ` typed: every unit's own rows are checked against them. -/
structure NatBase (env : VEnv) : Prop where
  zero : ∀ {U Γ}, env.HasType U Γ natZero natTy
  succ : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.succ []) (.forallE natTy natTy)

theorem NatBase.mono {env env' : VEnv} (B : NatBase env) (le : env ≤ env') : NatBase env' :=
  ⟨B.zero.mono le, B.succ.mono le⟩

/-- What a native `Nat.add` step needs. -/
structure AddFacts (env : VEnv) : Prop where
  zero : ∀ {U Γ}, env.HasType U Γ natZero natTy
  succ : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.succ []) (.forallE natTy natTy)
  add : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.add []) (.forallE natTy (.forallE natTy natTy))
  add_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natAdd (unary a) natZero) (unary a) natTy
  add_succ : ∀ {U Γ a b},
    env.IsDefEq U Γ (natAdd (unary a) (natSucc (unary b))) (natSucc (natAdd (unary a) (unary b))) natTy

theorem AddFacts.mono {env env' : VEnv} (F : AddFacts env) (le : env ≤ env') : AddFacts env' :=
  ⟨F.zero.mono le, F.succ.mono le, F.add.mono le, F.add_zero.mono le, F.add_succ.mono le⟩

theorem AddFacts.addU {env : VEnv} {U : Nat} {Γ : List VExpr} (F : AddFacts env) (a : Nat) :
    ∀ b, env.IsDefEq U Γ (natAdd (unary a) (unary b)) (unary (a + b)) natTy
  | 0 => F.add_zero
  | b + 1 => F.add_succ.trans (.appDF F.succ (F.addU a b))

/-- What a native `Nat.ble` step needs. -/
structure BleFacts (env : VEnv) : Prop where
  ble : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.ble []) (.forallE natTy (.forallE natTy boolTy))
  ble_zero : ∀ {U Γ b}, env.IsDefEq U Γ (natBle natZero (unary b)) (boolV true) boolTy
  ble_succ_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natBle (natSucc (unary a)) natZero) (boolV false) boolTy
  ble_succ_succ : ∀ {U Γ a b}, env.IsDefEq U Γ (natBle (natSucc (unary a)) (natSucc (unary b)))
    (natBle (unary a) (unary b)) boolTy

theorem BleFacts.mono {env env' : VEnv} (G : BleFacts env) (le : env ≤ env') : BleFacts env' :=
  ⟨G.ble.mono le, G.ble_zero.mono le, G.ble_succ_zero.mono le, G.ble_succ_succ.mono le⟩

theorem BleFacts.bleU {env : VEnv} {U : Nat} {Γ : List VExpr} (G : BleFacts env) :
    ∀ a b, env.IsDefEq U Γ (natBle (unary a) (unary b)) (boolV (decide (a ≤ b))) boolTy
  | 0, b => by simpa [unary] using G.ble_zero (b := b)
  | a + 1, 0 => by simpa [unary] using G.ble_succ_zero (a := a)
  | a + 1, b + 1 => by simpa [unary] using G.ble_succ_succ.trans (G.bleU a b)

structure BeqFacts (env : VEnv) : Prop where
  zero : ∀ {U Γ}, env.HasType U Γ natZero natTy
  succ : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.succ []) (.forallE natTy natTy)
  beq : ∀ {U Γ}, env.HasType U Γ (.const ``Nat.beq []) (.forallE natTy (.forallE natTy boolTy))
  beq_zero_zero : ∀ {U Γ}, env.IsDefEq U Γ (natBeq natZero natZero) (boolV true) boolTy
  beq_zero_succ : ∀ {U Γ b}, env.IsDefEq U Γ (natBeq natZero (natSucc (unary b))) (boolV false) boolTy
  beq_succ_zero : ∀ {U Γ a}, env.IsDefEq U Γ (natBeq (natSucc (unary a)) natZero) (boolV false) boolTy
  beq_succ_succ : ∀ {U Γ a b}, env.IsDefEq U Γ (natBeq (natSucc (unary a)) (natSucc (unary b)))
    (natBeq (unary a) (unary b)) boolTy

theorem BeqFacts.mono {env env' : VEnv} (F : BeqFacts env) (le : env ≤ env') : BeqFacts env' :=
  ⟨F.zero.mono le, F.succ.mono le, F.beq.mono le, F.beq_zero_zero.mono le, F.beq_zero_succ.mono le,
    F.beq_succ_zero.mono le, F.beq_succ_succ.mono le⟩

theorem BeqFacts.beqU {env : VEnv} {U : Nat} {Γ : List VExpr} (G : BeqFacts env) :
    ∀ a b, env.IsDefEq U Γ (natBeq (unary a) (unary b)) (boolV (decide (a = b))) boolTy
  | 0, 0 => by simpa [unary] using G.beq_zero_zero
  | 0, b + 1 => by simpa [unary] using G.beq_zero_succ (b := b)
  | a + 1, 0 => by simpa [unary] using G.beq_succ_zero (a := a)
  | a + 1, b + 1 => by simpa [unary] using G.beq_succ_succ.trans (G.beqU a b)

structure BinFacts (env : VEnv) (c : Name) (f : Nat → Nat → Nat) : Prop where
  ty : ∀ {U Γ}, env.HasType U Γ (.const c []) (.forallE natTy (.forallE natTy natTy))
  eqn : ∀ {U Γ} a b, env.IsDefEq U Γ (app2 c (unary a) (unary b)) (unary (f a b)) natTy

theorem BinFacts.mono {env env' : VEnv} {c : Name} {f : Nat → Nat → Nat} (D : BinFacts env c f)
    (le : env ≤ env') : BinFacts env' c f :=
  ⟨D.ty.mono le, fun a b => (D.eqn a b).mono le⟩

abbrev DivFacts (env : VEnv) : Prop := BinFacts env ``Nat.div (· / ·)
abbrev ModFacts (env : VEnv) : Prop := BinFacts env ``Nat.mod (· % ·)
abbrev ShrFacts (env : VEnv) : Prop := BinFacts env ``Nat.shiftRight (· >>> ·)
abbrev GcdFacts (env : VEnv) : Prop := BinFacts env ``Nat.gcd Nat.gcd
abbrev LandFacts (env : VEnv) : Prop := BinFacts env ``Nat.land (· &&& ·)
abbrev LorFacts (env : VEnv) : Prop := BinFacts env ``Nat.lor (· ||| ·)
abbrev XorFacts (env : VEnv) : Prop := BinFacts env ``Nat.xor (· ^^^ ·)

end Op

inductive NumFam where
  | succ | add | mul | pow | ble | beq | sub | div | mod | shl | shr | land | lor | xor | gcd
  | lit
  deriving DecidableEq, Repr

def NumFam.Facts (env : VEnv) : NumFam → Prop
  | .succ => Op.NatBase env
  | .add => Op.AddFacts env
  | .mul => Op.BinFacts env ``Nat.mul (· * ·)
  | .pow => Op.BinFacts env ``Nat.pow (· ^ ·)
  | .ble => Op.BleFacts env
  | .beq => Op.BeqFacts env
  | .sub => NatFactsSub env
  | .div => Op.DivFacts env
  | .mod => Op.ModFacts env
  | .shl => Op.BinFacts env ``Nat.shiftLeft (· <<< ·)
  | .shr => Op.ShrFacts env
  | .land => Op.LandFacts env
  | .lor => Op.LorFacts env
  | .xor => Op.XorFacts env
  | .gcd => Op.GcdFacts env
  | .lit => LitFacts env

/-- The certifiable units, each after the units its rows read, so one pass of `certNow` certifies a chain. -/
def NumFam.all : List NumFam :=
  [.succ, .add, .mul, .pow, .ble, .beq, .sub, .div, .mod, .shl, .shr, .land, .lor, .xor, .gcd]

theorem NumFam.mem_all : ∀ f : NumFam, f ≠ .lit → f ∈ NumFam.all := by
  intro f; cases f <;> decide

def NumFam.label (f : NumFam) : String := ((toString (repr f)).splitOn ".").getLastD ""

theorem NumFam.Facts.mono {env env' : VEnv} (le : env ≤ env') : ∀ {f : NumFam}, f.Facts env → f.Facts env'
  | .succ, h => Op.NatBase.mono h le
  | .add, h => Op.AddFacts.mono h le
  | .ble, h => Op.BleFacts.mono h le
  | .beq, h => Op.BeqFacts.mono h le
  | .sub, h => NatFactsSub.mono h le
  | .mul, h | .pow, h | .div, h | .mod, h | .shl, h | .shr, h | .land, h | .lor, h | .xor, h | .gcd, h =>
    Op.BinFacts.mono h le
  | .lit, h => fun n => (h n).mono le

theorem Op.BinFacts.stepAt {env : VEnv} {U : Nat} {Γ : List VExpr} {c : Name} {f : Nat → Nat → Nat}
    (D : Op.BinFacts env c f) {lit : Nat → VExpr} (hL : ∀ n, env.IsDefEq U Γ (lit n) (unary n) natTy)
    (a b : Nat) : env.IsDefEq U Γ (app2 c (lit a) (lit b)) (lit (f a b)) natTy :=
  (NatFacts.app2 D.ty (hL a) (hL b)).trans ((D.eqn a b).trans (hL _).symm)

theorem NatFacts.ofUnits {env : VEnv} (A : Op.AddFacts env) (M : Op.BinFacts env ``Nat.mul (· * ·)) :
    NatFacts env where
  zero := A.zero
  succ := A.succ
  add := A.add
  mul := M.ty
  add_zero := A.add_zero
  add_succ := A.add_succ
  mul_zero := fun {U Γ a} => by
    have h := M.eqn (U := U) (Γ := Γ) a 0
    rw [Nat.mul_zero] at h; exact h
  mul_succ := fun {U Γ a b} => by
    have h1 := M.eqn (U := U) (Γ := Γ) a (b + 1)
    have h2 := (NatFacts.app2 A.add (M.eqn (U := U) (Γ := Γ) a b) (unary_typed A.zero A.succ a)).trans
      (A.addU (a * b) a)
    rw [Nat.mul_add_one] at h1
    exact h1.trans h2.symm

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
  | .succ _ => .succ | .add .. => .add | .mul .. => .mul | .pow .. => .pow | .ble .. => .ble | .beq .. => .beq
  | .sub .. => .sub | .div .. => .div | .mod .. => .mod | .shl .. => .shl | .shr .. => .shr | .land .. => .land
  | .lor .. => .lor | .xor .. => .xor | .gcd .. => .gcd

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

theorem NatStep.sound {env : VEnv} {U : Nat} {Γ : List VExpr} (F : NatFacts env) :
    ∀ q : NatStep, q.fam.Facts env → env.IsDefEq U Γ q.lhs q.rhs q.ty
  | .succ n, (B : Op.NatBase env) => (F.num_eq (n + 1)).trans (.appDF B.succ (F.num_eq n).symm)
  | .add a b, (A : Op.AddFacts env) =>
    (NatFacts.app2 A.add (F.num_eq a) (F.num_eq b)).trans ((A.addU a b).trans (F.num_eq _).symm)
  | .ble a b, (G : Op.BleFacts env) => (NatFacts.app2 G.ble (F.num_eq a) (F.num_eq b)).trans (G.bleU a b)
  | .beq a b, (G : Op.BeqFacts env) => (NatFacts.app2 G.beq (F.num_eq a) (F.num_eq b)).trans (G.beqU a b)
  | .sub a b, (S : NatFactsSub env) =>
    (NatFacts.app2 S.sub (F.num_eq a) (F.num_eq b)).trans ((S.subU a b).trans (F.num_eq _).symm)
  | .mul a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .pow a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .div a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .mod a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .shl a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .shr a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .land a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .lor a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .xor a b, D => D.stepAt (fun n => F.num_eq n) a b
  | .gcd a b, D => D.stepAt (fun n => F.num_eq n) a b

/-- The checker's view: the units certified so far (a list in `Conv`/`St`, one field). -/
def certified (fams : List NumFam) (q : NatStep) : Bool := fams.contains q.fam

/-- A step at numerals `num` also reads `add` and `mul` (for `num_eq`). -/
def certifiedN (fams : List NumFam) (q : NatStep) : Bool :=
  certified fams q && fams.contains .add && fams.contains .mul

theorem certified_sound {env : VEnv} {fams : List NumFam} (H : ∀ f ∈ fams, f.Facts env)
    {U Γ} {q : NatStep} (h : certifiedN fams q = true) : env.IsDefEq U Γ q.lhs q.rhs q.ty := by
  simp only [certifiedN, certified, Bool.and_eq_true] at h
  obtain ⟨⟨hq, ha⟩, hm⟩ := h
  exact q.sound (NatFacts.ofUnits (H .add (List.contains_iff_mem.1 ha)) (H .mul (List.contains_iff_mem.1 hm)))
    (H _ (List.contains_iff_mem.1 hq))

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

theorem NatStep.soundL {env : VEnv} {U : Nat} {Γ : List VExpr} (hL : LitFacts env) :
    ∀ q : NatStep, q.fam.Facts env → env.IsDefEq U Γ q.lhsB q.rhsB q.ty
  | .succ n, (B : Op.NatBase env) => (hL (n + 1)).trans (.appDF B.succ (hL n).symm)
  | .add a b, (A : Op.AddFacts env) =>
    (NatFacts.app2 A.add (hL a) (hL b)).trans ((A.addU a b).trans (hL _).symm)
  | .ble a b, (G : Op.BleFacts env) => (NatFacts.app2 G.ble (hL a) (hL b)).trans (G.bleU a b)
  | .beq a b, (G : Op.BeqFacts env) => (NatFacts.app2 G.beq (hL a) (hL b)).trans (G.beqU a b)
  | .sub a b, (S : NatFactsSub env) =>
    (NatFacts.app2 S.sub (hL a) (hL b)).trans ((S.subU a b).trans (hL _).symm)
  | .mul a b, D => D.stepAt (fun n => hL n) a b
  | .pow a b, D => D.stepAt (fun n => hL n) a b
  | .div a b, D => D.stepAt (fun n => hL n) a b
  | .mod a b, D => D.stepAt (fun n => hL n) a b
  | .shl a b, D => D.stepAt (fun n => hL n) a b
  | .shr a b, D => D.stepAt (fun n => hL n) a b
  | .land a b, D => D.stepAt (fun n => hL n) a b
  | .lor a b, D => D.stepAt (fun n => hL n) a b
  | .xor a b, D => D.stepAt (fun n => hL n) a b
  | .gcd a b, D => D.stepAt (fun n => hL n) a b

theorem certified_soundL {env : VEnv} {fams : List NumFam} (hL : LitFacts env)
    (H : ∀ f ∈ fams, f.Facts env) {U Γ} {q : NatStep} (h : certified fams q = true) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundL hL (H _ (by simpa [certified] using h))

end Soulgem.SpecK.NatOps
