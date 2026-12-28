module

public import Soulgem.Rules.Truth.Height
public meta import Lean.Elab.Command

/-! A proof of `HasHeight` for each numeral.

`height_theorem B` adds `height_B : HasHeight.{B + 1} B`. The steps are combined by doubling:
`heightPow_k : ∀ n, HasHeight.{u} n → HasHeight.{u + 2 ^ k} (n + 2 ^ k)`. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

universe u

theorem HasHeight.cast {n m k : Nat} (h : HasHeight.{u} (n + m + m)) (e : m + m = k) : HasHeight.{u} (n + k) := by
  subst e; exact Nat.add_assoc n m m ▸ h

meta section
open Lean Meta Elab Command

def addLevel (l : Lean.Level) : Nat → Lean.Level
  | 0 => l
  | n + 1 => .succ (addLevel l n)

def powName (k : Nat) : Lean.Name := (`OwnTheory).str s!"heightPow_{k}"

def addHeight (l : Lean.Level) (n : Expr) : Expr := mkApp (.const ``HasHeight [l]) n

def addPow (k : Nat) : MetaM Unit := do
  if (← getEnv).contains (powName k) then return
  let u := Lean.Level.param `u
  let P := 2 ^ k
  let lit := mkRawNatLit
  let add (a b : Expr) := mkApp2 (mkConst ``Nat.add) a b
  let nat := mkConst ``Nat
  let type (l : Lean.Level) := Expr.forallE `n nat (.forallE `h (addHeight u (.bvar 0)) (addHeight l (add (.bvar 1) (lit P))) .default) .default
  let value ← match k with
    | 0 => pure <| Expr.lam `n nat (.lam `h (addHeight u (.bvar 0)) (mkApp2 (.const ``HasHeight.succ [u]) (.bvar 1) (.bvar 0)) .default) .default
    | k + 1 =>
      let Q := 2 ^ k
      let uQ := addLevel u Q
      let h1 := mkApp2 (.const (powName k) [u]) (.bvar 1) (.bvar 0)
      let h2 := mkApp2 (.const (powName k) [uQ]) (add (.bvar 1) (lit Q)) h1
      let rfl := mkApp2 (.const ``Eq.refl [1]) nat (lit P)
      pure <| .lam `n nat (.lam `h (addHeight u (.bvar 0))
        (mkApp5 (.const ``HasHeight.cast [addLevel uQ Q]) (.bvar 1) (lit Q) (lit P) h2 rfl) .default) .default
  addDecl <| .thmDecl { name := powName k, levelParams := [`u], type := type (addLevel u P), value }

elab "height_theorem " b:num : command => liftTermElabM do
  let B := b.getNat
  let mut n := 0
  let mut l := Lean.Level.succ .zero
  let mut h := Expr.const ``hasHeight_zero [.zero]
  for k in [0 : B.log2 + 1] do
    addPow k
    if B.testBit k then
      h := mkApp2 (.const (powName k) [l]) (mkRawNatLit n) h
      n := n + 2 ^ k
      l := addLevel l (2 ^ k)
  addDecl <| .thmDecl { name := (`OwnTheory).str s!"height_{B}", levelParams := [], type := addHeight l (mkRawNatLit B), value := h }
end

end OwnTheory
