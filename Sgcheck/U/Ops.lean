module

public import Sgcheck.U.Store
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Std.Data.HashMap.Basic

@[expose] public section

/-! # Term operations on store ids -/

namespace Sgcheck.U
open Lean Lean4Lean

@[inline] def lt32 (i : Nat) : Bool := decide (i ≤ 4294967295)

theorem lt32_iff (i : Nat) : lt32 i = true ↔ i < 4294967296 := by
  simp only [lt32, decide_eq_true_eq]; omega

/-- Pack `(i, k)` into an unboxed `UInt64` (injective for `i < 2^32`, `k < 2^32`). -/
@[inline] def pack2 (i k : Nat) : UInt64 := (i.toUInt64 <<< 32) + k.toUInt64

/-- Pack `(n, i, k)` into an unboxed `UInt64` (injective for `n < 2^16`, `i < 2^32`, `k < 2^16`). -/
@[inline] def pack3 (n i k : Nat) : UInt64 :=
  (i.toUInt64 <<< 32) + (n.toUInt64 <<< 16) + k.toUInt64

abbrev MS := Store × Std.HashMap UInt64 Nat × Std.HashMap UInt64 Nat

abbrev OpM := EStateM Unit MS

@[inline] def mkM (x : Node) : OpM Nat := fun (s, m, l) => let (s', j) := s.intern x; .ok j (s', m, l)

@[inline] def rd {α : Type} (f : MS → α) : OpM α := fun st => .ok (f st) st

/-- `inst e a k` of ids `i`, `a`: `a` substituted for variable `k`, lifted by `k`. Leaves skip memoization. -/
def instGo (a : Nat) (i k : Nat) : OpM Nat := do
  if (← rd (·.1.rng i)) ≤ k then return i
  match (← rd (·.1.nodes[i]?)) with
  | some (.bvar b) =>
    if b < k then pure i
    else if b = k then (if (← rd (·.1.rng a)) = 0 then pure a else throw ())
    else mkM (.bvar (b - 1))
  | some (.sort _) | some (.const ..) | some (.fvar ..) | some (.lit _) => pure i
  | some (.app f x) =>
    if hb : f < i ∧ x < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let f' ← instGo a f k; let x' ← instGo a x k; let j ← mkM (.app f' x')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | some (.lam A b) =>
    if hb : A < i ∧ b < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let A' ← instGo a A k; let b' ← instGo a b (k + 1); let j ← mkM (.lam A' b')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | some (.pi A b) =>
    if hb : A < i ∧ b < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let A' ← instGo a A k; let b' ← instGo a b (k + 1); let j ← mkM (.pi A' b')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | none => throw ()
termination_by i
decreasing_by all_goals omega

/-- A whole telescope's arguments substituted in one walk, the kernel's `instantiate`. Leaves skip memoization. -/
def instManyGo (rs : Array Nat) (i k : Nat) : OpM Nat := do
  if (← rd (·.1.rng i)) ≤ k then return i
  match (← rd (·.1.nodes[i]?)) with
  | some (.bvar b) =>
    if b < k then pure i
    else if h : b - k < rs.size then (if (← rd (·.1.rng rs[b - k])) = 0 then pure rs[b - k] else throw ())
    else mkM (.bvar (b - rs.size))
  | some (.sort _) | some (.const ..) | some (.fvar ..) | some (.lit _) => pure i
  | some (.app f x) =>
    if hb : f < i ∧ x < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let f' ← instManyGo rs f k; let x' ← instManyGo rs x k; let j ← mkM (.app f' x')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | some (.lam A b) =>
    if hb : A < i ∧ b < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let A' ← instManyGo rs A k; let b' ← instManyGo rs b (k + 1); let j ← mkM (.lam A' b')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | some (.pi A b) =>
    if hb : A < i ∧ b < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let A' ← instManyGo rs A k; let b' ← instManyGo rs b (k + 1); let j ← mkM (.pi A' b')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | none => throw ()
termination_by i
decreasing_by all_goals omega

/-- `instL ls` of id `i` (memo by packed `UInt64` id; `.bvar`/`.sort` skip memoization). -/
def instLGo (ls : List VLevel) (i : Nat) : OpM Nat := do
  match (← rd (·.1.nodes[i]?)) with
  | some (.bvar _) | some (.lit _) => pure i
  | some (.fvar ..) => throw ()
  | some (.sort u) => mkM (.sort (u.inst ls))
  | some (.const c us) =>
    let useMemo := lt32 i
    if useMemo then
      if let some j := (← rd (·.2.1[i.toUInt64]?)) then return j
    let j ← mkM (.const c (us.map (VLevel.inst ls)))
    if useMemo then modify fun (s, m, l) => (s, m.insert i.toUInt64 j, l)
    return j
  | some (.app f x) =>
    if hb : f < i ∧ x < i then
      let useMemo := lt32 i
      if useMemo then
        if let some j := (← rd (·.2.1[i.toUInt64]?)) then return j
      let f' ← instLGo ls f; let x' ← instLGo ls x; let j ← mkM (.app f' x')
      if useMemo then modify fun (s, m, l) => (s, m.insert i.toUInt64 j, l)
      return j
    else throw ()
  | some (.lam A b) =>
    if hb : A < i ∧ b < i then
      let useMemo := lt32 i
      if useMemo then
        if let some j := (← rd (·.2.1[i.toUInt64]?)) then return j
      let A' ← instLGo ls A; let b' ← instLGo ls b; let j ← mkM (.lam A' b')
      if useMemo then modify fun (s, m, l) => (s, m.insert i.toUInt64 j, l)
      return j
    else throw ()
  | some (.pi A b) =>
    if hb : A < i ∧ b < i then
      let useMemo := lt32 i
      if useMemo then
        if let some j := (← rd (·.2.1[i.toUInt64]?)) then return j
      let A' ← instLGo ls A; let b' ← instLGo ls b; let j ← mkM (.pi A' b')
      if useMemo then modify fun (s, m, l) => (s, m.insert i.toUInt64 j, l)
      return j
    else throw ()
  | none => throw ()
termination_by i
decreasing_by all_goals omega

def absGo (d : Nat) (i k : Nat) : OpM Nat := do
  if (← rd (·.1.lvl i)) ≤ d then return i
  match (← rd (·.1.nodes[i]?)) with
  | some (.fvar l _) => if l = d then mkM (.bvar k) else throw ()
  | some (.app f x) =>
    if hb : f < i ∧ x < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let f' ← absGo d f k; let x' ← absGo d x k; let j ← mkM (.app f' x')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | some (.lam A b) =>
    if hb : A < i ∧ b < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let A' ← absGo d A k; let b' ← absGo d b (k + 1); let j ← mkM (.lam A' b')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | some (.pi A b) =>
    if hb : A < i ∧ b < i then
      let useMemo := lt32 i && lt32 k
      if useMemo then
        if let some j := (← rd (·.2.1[pack2 i k]?)) then return j
      let A' ← absGo d A k; let b' ← absGo d b (k + 1); let j ← mkM (.pi A' b')
      if useMemo then modify fun (s, m, l) => (s, m.insert (pack2 i k) j, l)
      return j
    else throw ()
  | _ => throw ()
termination_by i
decreasing_by all_goals omega

namespace Store

@[inline] def runOp (s : Store) (x : OpM Nat) : Option Nat × Store :=
  match x.run (s, {}, {}) with
  | .ok j (s', _) => (some j, s')
  | .error _ (s', _) => (none, s')

def inst (s : Store) (i a : Nat) (k : Nat := 0) : Option Nat × Store := s.runOp (instGo a i k)
def instMany (s : Store) (i : Nat) (rs : Array Nat) : Option Nat × Store := s.runOp (instManyGo rs i 0)
def instManyAt (s : Store) (i : Nat) (rs : Array Nat) (k : Nat) : Option Nat × Store := s.runOp (instManyGo rs i k)
def abs (s : Store) (i d : Nat) : Option Nat × Store := s.runOp (absGo d i 0)
def instL (s : Store) (ls : List VLevel) (i : Nat) : Option Nat × Store :=
  if ls.isEmpty then (some i, s) else s.runOp (instLGo ls i)

def spine (s : Store) (i : Nat) : Nat × List Nat := go i [] (s.size + 1)
where
  go (i : Nat) (acc : List Nat) : Nat → Nat × List Nat
    | 0 => (i, acc)
    | n + 1 => match s.nodes[i]? with
      | some (.app f a) => go f (a :: acc) n
      | _ => (i, acc)

def mkApps (s : Store) (f : Nat) : List Nat → Store × Nat
  | [] => (s, f)
  | a :: as => let (s', g) := s.intern (.app f a); s'.mkApps g as

def ofV (s : Store) : VExpr → Store × Nat
  | .bvar i => s.intern (.bvar i)
  | .sort u => s.intern (.sort u)
  | .const c us => s.intern (.const c us)
  | .app f a => let (s, f') := s.ofV f; let (s, a') := s.ofV a; s.intern (.app f' a')
  | .lam A b => let (s, A') := s.ofV A; let (s, b') := s.ofV b; s.intern (.lam A' b')
  | .forallE A b => let (s, A') := s.ofV A; let (s, b') := s.ofV b; s.intern (.pi A' b')

end Store

/-! The specifications (`inst_spec`, `instL_spec`, `ofV_spec`) are proved in OpsSpec.lean. -/

end Sgcheck.U
