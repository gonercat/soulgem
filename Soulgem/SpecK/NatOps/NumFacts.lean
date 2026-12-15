import Soulgem.SpecK.NatOps.Num2
/-!
# The narrow fact bundles, one per operation

A native step's family lemmas (NumDiv, NumEntry, ...) read only some operations' facts. The bundles `NatFacts` and
`NatFacts2` also carry `Nat.mul` and `Nat.pow`, which no well-founded operation's closure holds, so those lemmas take
the per-operation bundles below instead. `AddFacts`, `BleFacts` and `BeqFacts` are the structural tier's (defined
here so that the family files below `Certify` can read them). `DivFacts` and `ModFacts`, `NatFactsDiv`'s two halves,
are instances of the generic `BinFacts`. The `to*` conversions let the `fuelCoreEnv` route, which still holds the wide
bundles, call the narrowed lemmas.
-/
namespace Soulgem.SpecK.NatOps.Op
open Lean Lean4Lean VExpr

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

/-- What a native `Nat.beq` step needs: `Nat`'s constructors and `Nat.beq` typed, and `beq`'s four equations at
unary numerals. -/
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

/-- A binary operation `c`'s facts: its type, and `c a b ≡ f a b` at all numerals. Each of the WF tier's seven
operations has one (`DivFacts` and `ModFacts`, `NatFactsDiv`'s halves, and so on); `WFOp.step` (WFStep.lean) turns
it into the native step. -/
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

/-! The wide bundles give the narrow ones (the `fuelCoreEnv` route's calls). -/

theorem _root_.Soulgem.SpecK.NatOps.NatFacts.toAdd {env : VEnv} (F : NatFacts env) : AddFacts env :=
  ⟨F.zero, F.succ, F.add, F.add_zero, F.add_succ⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFacts2.toBle {env : VEnv} (G : NatFacts2 env) : BleFacts env :=
  ⟨G.ble, G.ble_zero, G.ble_succ_zero, G.ble_succ_succ⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFacts2.toBeq {env : VEnv} (F : NatFacts env) (G : NatFacts2 env) :
    BeqFacts env :=
  ⟨F.zero, F.succ, G.beq, G.beq_zero_zero, G.beq_zero_succ, G.beq_succ_zero, G.beq_succ_succ⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFactsDiv.toDiv {env : VEnv} (D : NatFactsDiv env) : DivFacts env :=
  ⟨D.div, D.divU⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFactsDiv.toMod {env : VEnv} (D : NatFactsDiv env) : ModFacts env :=
  ⟨D.mod, D.modU⟩

theorem _root_.Soulgem.SpecK.NatOps.NatFactsDiv.ofHalves {env : VEnv} (D : DivFacts env) (M : ModFacts env) :
    NatFactsDiv env :=
  ⟨D.ty, M.ty, D.eqn, M.eqn⟩

end Soulgem.SpecK.NatOps.Op
