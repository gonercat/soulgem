module

public import Soulgem.SpecK.NatOps.Num2
public meta import Soulgem.SpecK.Sound
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Native Nat steps on Spec_K's literal image (SPECK-NAT section 4, step 3b) -/
namespace Soulgem.SpecK.NatOps
open Lean4Lean VExpr

theorem unary_eq_repeat (n : Nat) :
    unary n = Nat.repeat Soulgem.Spec.natSuccV n Soulgem.Spec.natZeroV := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unary, Nat.repeat, ih]; rfl

theorem natB_unary {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : Soulgem.SpecK.NatIn kp env) (n : Nat) :
    env.IsDefEq U Γ (Soulgem.Spec.natB n) (unary n) natTy := by
  rw [unary_eq_repeat]; exact Soulgem.SpecK.natB_defeq_unary hN n

theorem NatStep.soundB {kp : Soulgem.Spec.KProfile} {env : VEnv} {U : Nat} {Γ : List VExpr} (hN : Soulgem.SpecK.NatIn kp env) (q : NatStep)
    (hf : q.fam.Facts env) : env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundL (fun n => natB_unary hN n) hf

def natCountMax : Nat := 2 ^ 32 - 1

def NatStep.ofOpB? (op : Name) (a b : Nat) : Option NatStep :=
  if op == ``Nat.add then some (.add a b) else if op == ``Nat.mul then some (.mul a b)
  else if op == ``Nat.sub then some (.sub a b)
  else if op == ``Nat.div then some (.div a b) else if op == ``Nat.mod then some (.mod a b)
  else if op == ``Nat.ble then some (.ble a b) else if op == ``Nat.beq then some (.beq a b)
  else if op == ``Nat.pow && b ≤ natCountMax then some (.pow a b)
  else if op == ``Nat.shiftLeft && (a == 0 || b ≤ natCountMax) then some (.shl a b)
  else if op == ``Nat.shiftRight then some (.shr a b)
  else if op == ``Nat.land then some (.land a b)
  else if op == ``Nat.lor then some (.lor a b)
  else if op == ``Nat.xor then some (.xor a b)
  else if op == ``Nat.gcd then some (.gcd a b) else none

theorem certified_soundB {kp : Soulgem.Spec.KProfile} {env : VEnv} {fams : List NumFam} (hN : Soulgem.SpecK.NatIn kp env)
    (H : ∀ f ∈ fams, f.Facts env) {U Γ} {q : NatStep} (h : certified fams q = true) :
    env.IsDefEq U Γ q.lhsB q.rhsB q.ty :=
  q.soundB hN (H _ (by simpa [certified] using h))

end Soulgem.SpecK.NatOps
