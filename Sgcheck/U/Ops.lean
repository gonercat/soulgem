import Sgcheck.U.Store

/-! # Term operations on store ids

`liftN`, `inst` and `instL` of `VExpr`, computed on ids: a node whose loose range is at most the cutoff is returned
as is (`ClosedN.liftN_eq`, `ClosedN.instN_eq`: the kernel's `looseBVarRange` test), and each call memoizes its
results by (id, cutoff), so a shared subterm is rebuilt once per cutoff. Recursion is on the id: a child id is
checked below its parent at run time (`Node.Below`, which `Store.Inv` guarantees), so termination needs no
invariant and a broken store gives `none`. -/

namespace Sgcheck.U
open Lean Lean4Lean

/-- A store, one call's memo table, and its `liftN` memo by (amount, id, cutoff). The state threads through
`EStateM`, so a failure keeps the store, and the store is never referenced from outside while an operation changes
it (c34u log 5: an operation on a store the caller's state still held copied all of it at every new node). -/
abbrev MS := Store × Std.HashMap (Nat × Nat) Nat × Std.HashMap (Nat × Nat × Nat) Nat

abbrev OpM := EStateM Unit MS

@[inline] def mkM (x : Node) : OpM Nat := fun (s, m, l) => let (s', j) := s.intern x; .ok j (s', m, l)

/-- A read of the operation's state. Unlike `get`, the state never has a second reference, so the next change to
the store happens in place (log 5: reads by `get` before `mkM` copied the store at every new node). -/
@[inline] def rd {α : Type} (f : MS → α) : OpM α := fun st => .ok (f st) st

/-- `liftN n e k` of id `i`; `none` if the store is broken. -/
def liftGo (n : Nat) (i k : Nat) : OpM Nat := do
  if (← rd (·.1.rng i)) ≤ k then return i
  if let some j := (← rd (·.2.2[(n, i, k)]?)) then return j
  let j ← match (← rd (·.1.nodes[i]?)) with
    | some (.bvar b) => (mkM (.bvar (liftVar n b k)))
    | some (.app f a) =>
      if hb : f < i ∧ a < i then do
        let f' ← liftGo n f k; let a' ← liftGo n a k; (mkM (.app f' a'))
      else throw ()
    | some (.lam A b) =>
      if hb : A < i ∧ b < i then do
        let A' ← liftGo n A k; let b' ← liftGo n b (k + 1); (mkM (.lam A' b'))
      else throw ()
    | some (.pi A b) =>
      if hb : A < i ∧ b < i then do
        let A' ← liftGo n A k; let b' ← liftGo n b (k + 1); (mkM (.pi A' b'))
      else throw ()
    | some (.sort _) | some (.const ..) => pure i
    | none => throw ()
  modify fun (s, m, l) => (s, m, l.insert (n, i, k) j)
  return j
termination_by i
decreasing_by all_goals omega

/-- `inst e a k` of ids `i`, `a`: `a` substituted for variable `k`, lifted by `k`. -/
def instGo (a : Nat) (i k : Nat) : OpM Nat := do
  if (← rd (·.1.rng i)) ≤ k then return i
  if let some j := (← rd (·.2.1[(i, k)]?)) then return j
  let j ← match (← rd (·.1.nodes[i]?)) with
    | some (.bvar b) =>
      if b < k then pure i
      else if b = k then liftGo k a 0
      else (mkM (.bvar (b - 1)))
    | some (.app f x) =>
      if hb : f < i ∧ x < i then do
        let f' ← instGo a f k; let x' ← instGo a x k; (mkM (.app f' x'))
      else throw ()
    | some (.lam A b) =>
      if hb : A < i ∧ b < i then do
        let A' ← instGo a A k; let b' ← instGo a b (k + 1); (mkM (.lam A' b'))
      else throw ()
    | some (.pi A b) =>
      if hb : A < i ∧ b < i then do
        let A' ← instGo a A k; let b' ← instGo a b (k + 1); (mkM (.pi A' b'))
      else throw ()
    | some (.sort _) | some (.const ..) => pure i
    | none => throw ()
  modify fun (s, m, l) => (s, m.insert (i, k) j, l)
  return j
termination_by i
decreasing_by all_goals omega

/-- A whole telescope's arguments substituted in one walk, the kernel's `instantiate`: `rs` holds them innermost
first, so variable `k + t` (`t < rs.size`) becomes `rs[t]` lifted by `k` and the variables above drop by `rs.size`
(spec `instSeq`, the one-argument passes in order). `betaGo` substituted one argument per pass, walking a k-argument
body k times: 25 of 30 backtrace samples on Mathlib's heaviest value (c34u log 34). -/
def instManyGo (rs : Array Nat) (i k : Nat) : OpM Nat := do
  if (← rd (·.1.rng i)) ≤ k then return i
  if let some j := (← rd (·.2.1[(i, k)]?)) then return j
  let j ← match (← rd (·.1.nodes[i]?)) with
    | some (.bvar b) =>
      if b < k then pure i
      else if h : b - k < rs.size then liftGo k rs[b - k] 0
      else (mkM (.bvar (b - rs.size)))
    | some (.app f x) =>
      if hb : f < i ∧ x < i then do
        let f' ← instManyGo rs f k; let x' ← instManyGo rs x k; (mkM (.app f' x'))
      else throw ()
    | some (.lam A b) =>
      if hb : A < i ∧ b < i then do
        let A' ← instManyGo rs A k; let b' ← instManyGo rs b (k + 1); (mkM (.lam A' b'))
      else throw ()
    | some (.pi A b) =>
      if hb : A < i ∧ b < i then do
        let A' ← instManyGo rs A k; let b' ← instManyGo rs b (k + 1); (mkM (.pi A' b'))
      else throw ()
    | some (.sort _) | some (.const ..) => pure i
    | none => throw ()
  modify fun (s, m, l) => (s, m.insert (i, k) j, l)
  return j
termination_by i
decreasing_by all_goals omega

/-- `instL ls` of id `i` (memo by id; key `(i, 0)`). -/
def instLGo (ls : List VLevel) (i : Nat) : OpM Nat := do
  if let some j := (← rd (·.2.1[(i, 0)]?)) then return j
  let j ← match (← rd (·.1.nodes[i]?)) with
    | some (.bvar _) => pure i
    | some (.sort u) => (mkM (.sort (u.inst ls)))
    | some (.const c us) => (mkM (.const c (us.map (VLevel.inst ls))))
    | some (.app f x) =>
      if hb : f < i ∧ x < i then do
        let f' ← instLGo ls f; let x' ← instLGo ls x; (mkM (.app f' x'))
      else throw ()
    | some (.lam A b) =>
      if hb : A < i ∧ b < i then do
        let A' ← instLGo ls A; let b' ← instLGo ls b; (mkM (.lam A' b'))
      else throw ()
    | some (.pi A b) =>
      if hb : A < i ∧ b < i then do
        let A' ← instLGo ls A; let b' ← instLGo ls b; (mkM (.pi A' b'))
      else throw ()
    | none => throw ()
  modify fun (s, m, l) => (s, m.insert (i, 0) j, l)
  return j
termination_by i
decreasing_by all_goals omega

namespace Store

/-- Run one memoized operation from fresh tables; the store comes back either way (`none`: a broken store). -/
@[inline] def runOp (s : Store) (x : OpM Nat) : Option Nat × Store :=
  match x.run (s, {}, {}) with
  | .ok j (s', _) => (some j, s')
  | .error _ (s', _) => (none, s')

/-- `runOp` with the `liftN` memo carried in and out: an argument lifted at one depth is lifted again at the next
β step (c34u log 48: 28 of 50 samples in `liftGo`). -/
@[inline] def runOpL (s : Store) (l0 : Std.HashMap (Nat × Nat × Nat) Nat) (x : OpM Nat) :
    Option Nat × Store × Std.HashMap (Nat × Nat × Nat) Nat :=
  match x.run (s, {}, l0) with
  | .ok j (s', _, l') => (some j, s', l')
  | .error _ (s', _, l') => (none, s', l')

def liftL (s : Store) (l0 : Std.HashMap (Nat × Nat × Nat) Nat) (n i k : Nat) :=
  if n = 0 then (some i, s, l0) else s.runOpL l0 (liftGo n i k)
def instLm (s : Store) (l0 : Std.HashMap (Nat × Nat × Nat) Nat) (i a : Nat) (k : Nat := 0) :=
  s.runOpL l0 (instGo a i k)
def instManyL (s : Store) (l0 : Std.HashMap (Nat × Nat × Nat) Nat) (i : Nat) (rs : Array Nat) :=
  s.runOpL l0 (instManyGo rs i 0)
/-- `instManyL` under `k` binders: the variables below `k` kept (lowering at a cutoff, one walk). -/
def instManyAtL (s : Store) (l0 : Std.HashMap (Nat × Nat × Nat) Nat) (i : Nat) (rs : Array Nat) (k : Nat) :=
  s.runOpL l0 (instManyGo rs i k)

def lift (s : Store) (n i k : Nat) : Option Nat × Store := if n = 0 then (some i, s) else s.runOp (liftGo n i k)
def inst (s : Store) (i a : Nat) (k : Nat := 0) : Option Nat × Store := s.runOp (instGo a i k)
def instMany (s : Store) (i : Nat) (rs : Array Nat) : Option Nat × Store := s.runOp (instManyGo rs i 0)
def instL (s : Store) (ls : List VLevel) (i : Nat) : Option Nat × Store :=
  if ls.isEmpty then (some i, s) else s.runOp (instLGo ls i)

/-- Head and arguments of an application spine (outermost argument last). -/
def spine (s : Store) (i : Nat) : Nat × List Nat := go i [] (s.size + 1)
where
  go (i : Nat) (acc : List Nat) : Nat → Nat × List Nat
    | 0 => (i, acc)
    | n + 1 => match s.nodes[i]? with
      | some (.app f a) => go f (a :: acc) n
      | _ => (i, acc)

/-- `f a₁ … aₙ`. -/
def mkApps (s : Store) (f : Nat) : List Nat → Store × Nat
  | [] => (s, f)
  | a :: as => let (s', g) := s.intern (.app f a); s'.mkApps g as

/-- The ids of a `VExpr`, interned bottom-up (for terms built outside the store: Spec tables, `natB`). -/
def ofV (s : Store) : VExpr → Store × Nat
  | .bvar i => s.intern (.bvar i)
  | .sort u => s.intern (.sort u)
  | .const c us => s.intern (.const c us)
  | .app f a => let (s, f') := s.ofV f; let (s, a') := s.ofV a; s.intern (.app f' a')
  | .lam A b => let (s, A') := s.ofV A; let (s, b') := s.ofV b; s.intern (.lam A' b')
  | .forallE A b => let (s, A') := s.ofV A; let (s, b') := s.ofV b; s.intern (.pi A' b')

end Store

/-! The specifications (`Store.lift_spec`, `inst_spec`, `instL_spec`, `ofV_spec`) are proved in OpsSpec.lean. -/

end Sgcheck.U
