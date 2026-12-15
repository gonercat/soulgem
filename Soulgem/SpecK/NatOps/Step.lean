import Soulgem.SpecK.NatOps.Num2
import Soulgem.SpecK.Sound

/-!
# Native Nat steps on Spec_K's literal image (SPECK-NAT section 4, step 3b)

the earlier `NatStep` (Num2) states each native step on its own numeral `num n`. Spec_K's image of a literal is
`natB n` (Defs.lean), so the step is restated with `natB` and proved from the same family facts: the only change
to the derivation is that `num_eq` (`num n ≡ unary n`, from `NatFacts`) is replaced by `natB_defeq_unary`
(`natB n ≡ succⁿ zero`, from the Nat block's iota rules alone, `NatIn`).
-/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

/-- The earlier `unary n` is Spec_K's unary chain. -/
theorem unary_eq_repeat (n : Nat) :
    unary n = Nat.repeat Soulgem.Spec.natSuccV n Soulgem.Spec.natZeroV := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unary, Nat.repeat, ih]; rfl

/-- `natB n` means `succⁿ zero` in every context and at every universe bound, given the Nat block. -/
theorem natB_unary {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : Soulgem.SpecK.NatIn env) (n : Nat) :
    env.IsDefEq U Γ (Soulgem.Spec.natB n) (unary n) natTy := by
  rw [unary_eq_repeat]; exact Soulgem.SpecK.natB_defeq_unary hN n

/-- L7: every native step the kernel takes is a Spec defeq once its family holds, with the literals' images
`natB` (`NatStep.soundL` at `natB_unary`). -/
theorem NatStep.soundB {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : Soulgem.SpecK.NatIn env) (q : NatStep)
    (hf : q.fam.Facts env) : env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundL (fun n => natB_unary hN n) hf

/-- The kernel's count bound (type_checker.cpp 308-313: `UINT_MAX`), checked on every `Nat.pow` (633) and on a
`Nat.shiftLeft` of a nonzero value (651-654); the kernel reduces `Nat.shiftLeft 0 n` to `0` at every `n`. The numeral
size limit (`LEAN_NAT_MAX_SIZE`, 128 MB, lines 36 and 298-303) is checked where the result is computed. Spec derives
the step at every count, so the bound only limits what the checker proposes. -/
def natCountMax : Nat := 2 ^ 32 - 1

/-- The step for operation `op` on literals `a`, `b`, as the kernel's `reduce_nat` has it (type_checker.cpp 668-699;
the count checks are in `reduce_pow` 626-641 and `reduce_shiftLeft` 643-656):
the earlier `ofOp?` with the 2^24 count cap replaced by the kernel's own, but for `Nat.shiftLeft 0 b` with `b` above
`natCountMax`, which the kernel reduces to `0` (651-655) and this map declines. -/
def NatStep.ofOpB? (op : Name) (a b : Nat) : Option NatStep :=
  if op == ``Nat.add then some (.add a b) else if op == ``Nat.mul then some (.mul a b)
  else if op == ``Nat.sub then some (.sub a b)
  else if op == ``Nat.div then some (.div a b) else if op == ``Nat.mod then some (.mod a b)
  else if op == ``Nat.ble then some (.ble a b) else if op == ``Nat.beq then some (.beq a b)
  else if op == ``Nat.pow && b ≤ natCountMax then some (.pow a b)
  else if op == ``Nat.shiftLeft && b ≤ natCountMax then some (.shl a b)
  else if op == ``Nat.shiftRight then some (.shr a b)
  else if op == ``Nat.land then some (.land a b)
  else if op == ``Nat.lor then some (.lor a b)
  else if op == ``Nat.xor then some (.xor a b)
  else if op == ``Nat.gcd then some (.gcd a b) else none

/-- A certified family set gives every step it covers, at literal images. -/
theorem certified_soundB {env : VEnv} {fams : List NumFam} (hN : Soulgem.SpecK.NatIn env)
    (H : ∀ f ∈ fams, f.Facts env) {U Γ} {q : NatStep} (h : certified fams q = true) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundB hN (H _ (by simpa [certified] using h))

end Soulgem.SpecK.NatOps
