module

public import Sgcheck.U.Ops
public import Sgcheck.U.LevelFast
public import Sgcheck.Search.Replay
public import Soulgem.Spec.Lit
public import Soulgem.Spec.Profile
public import Soulgem.SpecK.NatOps.Step
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The untyped checker on store ids -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem.SpecK.NatOps Sgcheck.Search

/-- Lightweight constructor metadata (zero `Expr`s pinned). -/
structure CtorMeta where
  induct : Name
  numParams : Nat
  numFields : Nat

/-- Lightweight inductive metadata (zero `Expr`s pinned). -/
structure InductMeta where
  ctors : List Name
  numIndices : Nat

/-- Lightweight declaration metadata read by the U checker (`MetaEnv`, zero `Expr`s). -/
inductive MetaEntry where
  | defn (hints : ReducibilityHints)
  | ctor (cv : CtorMeta)
  | induct (iv : InductMeta)

/-- Declaration metadata table for the U checker: stores only definition hints, constructors, and inductives. -/
structure MetaEnv where
  m : Std.HashMap Name MetaEntry := {}
  kp : Soulgem.Spec.KProfile := .k436
  hasEta : Std.HashSet Name := {}

@[inline] def MetaEnv.find? (env : MetaEnv) (n : Name) : Option MetaEntry := env.m[n]?

def MetaEnv.hintHeight (env : MetaEnv) (n : Name) : Option Nat :=
  match env.find? n with
  | some (.defn hints) =>
    if Search.extrinsicFixSwitch && n.getPrefix == `WellFounded && n.isStr && n.getString!.startsWith "extrinsicFix" then
      some 0
    else
      match hints with
      | .regular h => some (h.toNat + 1)
      | .abbrev => some (1 <<< 30)
      | .opaque => some 0
  | _ => none

/-- The environment as the checker reads it; terms are store ids. -/
structure Cx where
  cty : Name → Option (Nat × Nat)
  ds : Name → Option (Nat × Nat × Nat)
  ht : Name → Option Nat
  recs : Name → Option RecShape
  env : MetaEnv
  fams : List NumFam
  projs : Name → Option (Nat × Array (Option Nat)) := fun _ => none
  cap : Nat := 10000000
  eager : Bool := false

/-- `k`'s η rule; with stated flags, only when `k`'s inductive has `hasEta`. -/
def etaDs (cx : Cx) (k : Name) : Option (Nat × Nat × Nat) :=
  match cx.env.find? k with
  | some (.ctor cv) =>
    if !cx.env.kp.statedFlags || cx.env.hasEta.contains cv.induct then cx.ds (etaKey k) else none
  | _ => none

def ctorOf (cx : Cx) (nI : Name) : Option (Name × Nat × Nat) :=
  match cx.env.find? nI with
  | some (.induct iv) =>
    match iv.ctors with
    | [k] => match cx.env.find? k with
      | some (.ctor cv) => some (k, cv.numParams, cv.numFields)
      | _ => none
    | _ => none
  | _ => none

/-- Loose-variable masks by store id (`etaHead`), cleared with the caches. -/
structure Hx where
  lv : Std.HashMap Nat Nat := {}

namespace Hx

def lvGo (s : Store) (i : Nat) (m : Std.HashMap Nat Nat) : Nat × Std.HashMap Nat Nat :=
  if s.rng i = 0 then (0, m) else
  match m[i]? with
  | some v => (v, m)
  | none =>
    let (v, m) : Nat × Std.HashMap Nat Nat := match s.nodes[i]? with
      | some (.bvar b) => (1 <<< b, m)
      | some (.app f a) =>
        if hb : f < i ∧ a < i then
          let (x, m) := lvGo s f m
          let (y, m) := lvGo s a m
          (x ||| y, m)
        else (0, m)
      | some (.lam A b) | some (.pi A b) =>
        if hb : A < i ∧ b < i then
          let (x, m) := lvGo s A m
          let (y, m) := lvGo s b m
          (x ||| (y >>> 1), m)
        else (0, m)
      | _ => (0, m)
    (v, m.insert i v)
termination_by i
decreasing_by all_goals omega

/-- Trailing zeros: the least loose variable of a mask. -/
def tz (m : Nat) : Nat :=
  if h : m = 0 then 0 else if m % 2 = 1 then 0 else 1 + tz (m / 2)
termination_by m
decreasing_by omega

end Hx

structure St where
  s : Store := {}
  zero : Nat := 0
  succ : Nat := 0
  btrue : Nat := 0
  dbl : Nat := 0
  wc : Std.HashMap Nat Nat := {}
  wh : Std.HashMap Nat Nat := {}
  inf : Std.HashMap Nat Nat := {}
  chk : Std.HashMap Nat Nat := {}
  eqv : Std.HashSet (Nat × Nat) := {}
  il : Std.HashMap (Nat × List VLevel) Nat := {}
  nat : Std.HashMap Nat Nat := {}
  lit : Std.HashMap Nat Nat := {}
  fail : Std.HashSet (Nat × Nat) := {}
  neg : Std.HashSet (Nat × Nat) := {}
  steps : Nat := 0
  hx : Hx := {}

def St.init (s : Store) : St :=
  let (s, z) := s.ofV (.const ``Nat.zero [])
  let (s, sc) := s.ofV (.const ``Nat.succ [])
  let (s, bt) := s.ofV (.const ``Bool.true [])
  let (s, d) := s.ofV Soulgem.Spec.dblV
  { s, zero := z, succ := sc, btrue := bt, dbl := d }

abbrev M := EStateM String St

namespace M

@[inline] def tick (cx : Cx) : M Unit := do
  let n ← modifyGet fun s => (s.steps, { s with steps := s.steps + 1 })
  if n ≥ cx.cap then throw "fuel"

@[inline] def node (i : Nat) : M Node := do
  match (← get).s.nodes[i]? with
  | some x => pure x
  | none => throw s!"no node {i}"

@[inline] def onStore {α : Type} (f : Store → α × Store) : M α := fun st =>
  let s := st.s
  let st := { st with s := {} }
  let (a, s) := f s
  .ok a { st with s := s }

@[inline] def intern (x : Node) : M Nat := onStore fun s => let (s', j) := s.intern x; (j, s')

def compactTo (m : Nat) (roots : Array Nat) : M (Array Nat) := fun st =>
  let s := st.s
  let st : St := { st with
    s := {}, wc := {}, wh := {}, inf := {}, chk := {}, eqv := {}, il := {}, nat := {}, lit := {}, fail := {}, hx := {} }
  match s.compact m roots with
  | some (s, rs) => .ok rs { st with s := s }
  | none => .error s!"compaction lost a child at mark {m}" st

def freeze : M Unit := fun st =>
  let s := st.s
  let st : St := { st with s := {} }
  .ok () { st with s := s.freeze }

@[inline] def storeOp (what : String) (f : Store → Option Nat × Store) : M Nat := do
  match ← onStore f with
  | some j => pure j
  | none => throw s!"store {what}"
def inst (i a : Nat) (k : Nat := 0) : M Nat := storeOp "inst" fun s => s.inst i a k
def instL (ls : List VLevel) (i : Nat) : M Nat := storeOp "instL" fun s => s.instL ls i
def instMany (i : Nat) (rs : Array Nat) : M Nat := storeOp "instMany" fun s => s.instMany i rs
def instManyAt (i : Nat) (rs : Array Nat) (k : Nat) : M Nat := storeOp "instManyAt" fun s => s.instManyAt i rs k

/-- `i` under `pend.length` binders, their values `pend` (innermost first) substituted. -/
def flushInst (i : Nat) (pend : List Nat) : M Nat :=
  if pend.isEmpty then pure i else instMany i pend.toArray

/-- `instL` through the cache `St.il`. -/
def instLC (ls : List VLevel) (i : Nat) : M Nat := do
  if let some j := (← get).il[(i, ls)]? then return j
  let j ← instL ls i
  modify fun st => let m := st.il; let st := { st with il := {} }; { st with il := m.insert (i, ls) j }
  return j
def ofV (e : VExpr) : M Nat := onStore fun s => let (s', j) := s.ofV e; (j, s')
def spine (i : Nat) : M (Nat × List Nat) := return (← get).s.spine i
def apps (f : Nat) (as : List Nat) : M Nat := onStore fun s => let (s', j) := s.mkApps f as; (j, s')
@[inline] def rng (i : Nat) : M Nat := return (← get).s.rng i
/-- `i` itself when it has no loose bvar (its lift under any binders). -/
@[inline] def closedId (i : Nat) : M Nat := do if (← rng i) = 0 then return i else throw "open term"
def openL (i : Nat) (xs : Array Nat) : M Nat := do
  if (← rng i) ≤ xs.size then (if xs.isEmpty then pure i else instMany i xs) else throw "open term"
/-- the level a question about `i` runs at (one past its highest context variable). -/
@[inline] def lvlOf (i : Nat) : M Nat := return (← get).s.lvl i
/-- `b` (a binder's body) opened with the context variable at level `d` of type `A`. -/
@[inline] def openAt (b A d : Nat) : M Nat := do inst b (← intern (.fvar d A)) 0
/-- context variable `d` of `T` closed into `bvar 0`. -/
def absAt (T d : Nat) : M Nat := storeOp "abs" fun s => s.abs T d

/-- Numerals at or above it are one `.lit` node, below it their `natB` image; `Hashable Nat` is `n mod 2^64`. -/
def litBelow : Nat := 2 ^ 64

/-- `St.lit`'s entry for `i`, read only at a successor or doubling node. -/
def litHit (st : St) (i : Nat) : Option Nat :=
  match st.s.nodes[i]? with
  | some (.app g _) => if g = st.succ || g = st.dbl then st.lit[i]? else none
  | _ => none

/-- `n` if id `i` is `natB n` in canonical form. -/
def litOf? (i : Nat) : M (Option Nat) := do
  let st ← get
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | f + 1, i =>
      if i = st.zero then some 0 else
      match st.s.nodes[i]? with
      | some (.app g x) =>
        if g = st.succ then (go f x).bind fun k =>
          if (k + 1 < Soulgem.Spec.natUnaryBelow || (Soulgem.Spec.natUnaryBelow ≤ k && k % 2 == 0)) ∧
            k + 1 < litBelow then some (k + 1)
          else none
        else if g = st.dbl then (go f x).bind fun k =>
          if Soulgem.Spec.natUnaryBelow ≤ 2 * k ∧ 2 * k < litBelow then some (2 * k) else none
        else none
      | some (.lit n) => some n
      | _ => none
  return (litHit st i).orElse fun _ => go (i + 1) i

def natB (n : Nat) : M Nat := if n < litBelow then ofV (Soulgem.Spec.natB n) else intern (.lit n)

def natSet (n : Nat) (m : M Nat) : M Nat := do
  let i ← m
  modify fun st => let m := st.nat; let l := st.lit; let st := { st with nat := {}, lit := {} }
    { st with nat := m.insert n i, lit := l.insert i n }
  return i

/-- `natB n` through the cache `St.nat`, each numeral built on the one below it. -/
def natGo : Nat → Nat → M Nat
  | 0, n => natB n
  | f + 1, n => do
    if let some i := (← get).nat[n]? then return i
    natSet n <| if n = 0 then intern (.const ``Nat.zero [])
      else if n < Soulgem.Spec.natUnaryBelow then do
        let a ← natGo f (n - 1)
        let s ← intern (.const ``Nat.succ [])
        intern (.app s a)
      else do
        let a ← natGo f (n / 2)
        let d ← ofV Soulgem.Spec.dblV
        let x ← intern (.app d a)
        if n % 2 = 0 then pure x else do
          let s ← intern (.const ``Nat.succ [])
          intern (.app s x)

def natC (n : Nat) : M Nat := if n < litBelow then natGo (n + 1) n else natB n

def stepVal? : NatStep → Option Nat
  | .add a b => some (a + b) | .mul a b => some (a * b) | .pow a b => some (a ^ b) | .sub a b => some (a - b)
  | .div a b => some (a / b) | .mod a b => some (a % b) | .shl a b => some (a <<< b) | .shr a b => some (a >>> b)
  | .land a b => some (a &&& b) | .lor a b => some (a ||| b) | .xor a b => some (a ^^^ b)
  | .gcd a b => some (Nat.gcd a b) | _ => none

def rhsC (q : NatStep) : M Nat := match stepVal? q with
  | some v => natC v
  | none => ofV q.rhsB

def isConst (i : Nat) (c : Name) : M Bool := do
  return match (← get).s.nodes[i]? with
    | some (.const c' []) => c' == c
    | _ => false

/-- `a` is `eagerReduce _ x` (lean4lean's `isAppOfArity ``eagerReduce 2`). -/
def isEagerReduce (a : Nat) : M Bool := do
  let (h, args) ← spine a
  return args.length == 2 && (← node h) matches .const ``eagerReduce _

/-- The head of `i`'s spine, for refusal messages (a refusal is classified by the constant it stopped at). -/
def headName (i : Nat) : M String := do
  let (h, _) ← spine i
  return match ← node h with
    | .const c _ => c.toString | .bvar k => s!"#{k}" | .sort _ => "Sort" | .lam .. => "fun" | .pi .. => "Pi"
    | .app .. => "app" | .fvar l _ => s!"x{l}" | .lit _ => "Nat literal"

def levelsEq : List VLevel → List VLevel → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEqU a b && levelsEq as bs
  | _, _ => false

/-- The δ-unfoldable head of `i` and its height; a numeral is a value. -/
def isDelta (cx : Cx) (i : Nat) : M (Option (Name × Nat)) := do
  let (h, _) ← spine i
  match ← node h with
  | .const n _ => if (← litOf? i).isSome then return none else return (cx.ht n).map (n, ·)
  | _ => return none

/-- `ls` is `[.param k, .param (k+1), …]`: `ownLevels` from `k`. -/
def isOwnLevels : List VLevel → Nat → Bool
  | [], _ => true
  | .param i :: ls, k => i == k && isOwnLevels ls (k + 1)
  | _ :: _, _ => false

/-- δ of the head constant. -/
def unfold (cx : Cx) (i : Nat) : M (Option Nat) := do
  let (h, args) ← spine i
  let .const n ls ← node h | return none
  if (cx.ht n).isNone || (← litOf? i).isSome then return none
  let some (uv, l, rhs) := cx.ds n | return none
  if uv != ls.length then return none
  let .const n' lps ← node l | return none
  if n' != n || lps.length != uv || !isOwnLevels lps 0 then return none
  return some (← apps (← instLC ls rhs) args)

/-- At most `m` leading λ's of `h`: how many, and the body under them. -/
def lamPeel : Nat → Nat → M (Nat × Nat)
  | 0, h => return (0, h)
  | m + 1, h => do
    let .lam _ b ← node h | return (0, h)
    let (c, body) ← lamPeel m b
    return (c + 1, body)

def betaGo : Nat → Nat → M Nat
  | 0, _ => throw "beta"
  | n + 1, e => do
    let (h, args) ← spine e
    let (m, b) ← lamPeel args.length h
    if m = 0 then return e
    betaGo n (← apps (← instMany b (args.take m).reverse.toArray) (args.drop m))

def betaHead (i : Nat) : M Nat := betaGo 1000000 i

def betaExact (f : Nat) (as : List Nat) : M (Option Nat) := do
  let (k, b) ← lamPeel (as.length + 1) f
  if k != as.length then return none
  return some (← instMany b as.reverse.toArray)

/-- `x` as a successor's argument, by `natB (n+1) ≡ succ (natB n)`. -/
def succOf? (cx : Cx) (i : Nat) : M (Option Nat) := do
  let st ← get
  if let some (.app g x) := st.s.nodes[i]? then if g = st.succ then return some x
  if !cx.fams.contains .lit then return none
  match ← litOf? i with
  | some (n + 1) => return some (← natC n)
  | _ => return none

def argPairs (t s : Nat) : M (Option (Nat × Nat × List (Nat × Nat))) := do
  let (f, as) ← spine t
  let (g, bs) ← spine s
  return if as.length == bs.length then some (f, g, as.zip bs) else none

/-- `t = s`, or the pair in `eqv` in either orientation. -/
def eqvMem (t s : Nat) : M Bool := do
  if t = s then return true
  let m := (← get).eqv
  return m.contains (t, s) || m.contains (s, t)

/-- `eqv` closed under congruence along the head spine, arguments by `eqvMem`, and symmetry; a success is recorded. -/
def eqvC : Nat → Nat → Nat → M Bool
  | 0, _, _ => pure false
  | n + 1, t, s => do
    if t = s then return true
    let m := (← get).eqv
    if m.contains (t, s) || m.contains (s, t) then return true
    match ← node t, ← node s with
    | .app f a, .app g b =>
      unless ← eqvC n f g do return false
      unless ← eqvMem a b do return false
      modify fun st => let m := st.eqv; let st := { st with eqv := {} }; { st with eqv := m.insert (t, s) }
      return true
    | _, _ => return false

def projSplit (cx : Cx) (t s : Nat) : M (Option (Nat × Nat × List (Nat × Nat))) := do
  let (h, as) ← spine t
  let (h', bs) ← spine s
  let .const rec _ ← node h | return none
  let some sh := cx.recs rec | return none
  if (cx.projs rec).isNone then return none
  if as.length != bs.length || as.length ≤ sh.nPre + 1 then return none
  let f ← apps h (as.take (sh.nPre + 1))
  let g ← apps h' (bs.take (sh.nPre + 1))
  return some (f, g, (as.drop (sh.nPre + 1)).zip (bs.drop (sh.nPre + 1)))

/-- A field-selector minor `λ x₁ … xₙ. xⱼ` (`isSelector`). -/
def isSelector (nf i : Nat) : M Bool := do
  let st ← get
  let rec go : Nat → Nat → Bool
    | 0, j => match st.s.nodes[j]? with | some (.bvar k) => decide (k < nf) | _ => false
    | n + 1, j => match st.s.nodes[j]? with | some (.lam _ b) => go n b | _ => false
  return go nf i

/-- The field a selector minor `λ x₁ … xₙ. xⱼ` reads: `some (j - 1)`. -/
def selIdx (nf i : Nat) : M (Option Nat) := do
  let st ← get
  let rec go : Nat → Nat → Option Nat
    | 0, j => match st.s.nodes[j]? with | some (.bvar k) => if k < nf then some (nf - 1 - k) else none | _ => none
    | n + 1, j => match st.s.nodes[j]? with | some (.lam _ b) => go n b | _ => none
  return go nf i

def peelLam (s : Store) : Nat → Nat → Option (List Nat × Nat)
  | 0, i => some ([], i)
  | n + 1, i => match s.nodes[i]? with
    | some (.lam A b) => (peelLam s n b).map fun r => (A :: r.1, r.2)
    | _ => none

def peelPi (s : Store) : Nat → Nat → Option (List Nat × Nat)
  | 0, i => some ([], i)
  | n + 1, i => match s.nodes[i]? with
    | some (.pi A b) => (peelPi s n b).map fun r => (A :: r.1, r.2)
    | _ => none

def isVars (s : Store) : List Nat → Bool
  | [] => true
  | x :: xs => s.nodes[x]? == some (.bvar xs.length) && isVars s xs

def isVarsAbove (s : Store) (k : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => s.nodes[x]? == some (.bvar (xs.length + k)) && isVarsAbove s k xs

def headVarsB (s : Store) (S : Name) (np d X : Nat) : Bool :=
  let (h, xs) := s.spine X
  (match s.nodes[h]? with | some (.const S' _) => S' == S | _ => false) &&
    np ≤ xs.length && np ≤ d && isVarsAbove s (d - np) (xs.take np)

def recMajB (cx : Cx) (s : Store) (r S : Name) (np d : Nat) : Bool :=
  match cx.cty r with
  | some (_, tR) => match peelPi s d tR with
    | some (_, b1) => match s.nodes[b1]? with
      | some (.pi D _) => headVarsB s S np d D
      | _ => false
    | none => false
  | none => false

def ctorResB (cx : Cx) (s : Store) (kn S : Name) (np d : Nat) : Bool :=
  match cx.cty kn with
  | some (_, tK) => match peelPi s d tK with
    | some (_, R) => headVarsB s S np d R
    | none => false
  | none => false

def paramsSkip (cx : Cx) (s : Store) (f k : Nat) (pre ms bs : List Nat) (np : Nat) : Bool :=
  match s.nodes[f]?, s.nodes[k]? with
  | some (.const r _), some (.const kn _) =>
    (cx.projs r).isSome && bs.take np == pre.take np && recMajB cx s r r.getPrefix np pre.length &&
      ctorResB cx s kn r.getPrefix np ms.length
  | _, _ => false

def etaHead (cx : Cx) (s : Store) (uv lhs n : Nat) : Option Nat :=
  match peelLam s (n + 1) lhs with
  | some (Bs, _) =>
    match Bs[n]? with
    | some X =>
      let r := s.spine X
      match s.nodes[r.1]? with
      | some (.const I lv) =>
        if isOwnLevels lv 0 && lv.length == uv && r.2.length == n && isVars s r.2 then
          match cx.cty I with
          | some (uI, tI) =>
            match peelPi s n tI with
            | some (Qs, _) => if uI == uv && Qs == Bs.take n then some r.1 else none
            | none => none
          | none => none
        else none
      | _ => none
    | none => none
  | none => none

def etaRule (cx : Cx) (k : Name) (T x : Nat) : M (Option Nat) := do
  let some (uv, lhs, rhs) := etaDs cx k | return none
  let (Th, ps) ← spine T
  let .const _ ls ← node Th | return none
  if uv != ls.length then return none
  let some Xh := etaHead cx (← get).s uv lhs ps.length | return none
  if (← instLC ls Xh) != Th then return none
  let as := ps ++ [x]
  let Lb ← betaHead (← apps (← instLC ls lhs) as)
  if Lb != x then return none
  return some (← betaHead (← apps (← instLC ls rhs) as))

def leafTy (cx : Cx) (c e : Nat) : M (Option Nat) := do
  match ← node e with
  | .bvar i => throw s!"loose bvar {i}"
  | .fvar l A => if (← rng A) = 0 && (← get).s.lvl A ≤ l then return some A else throw "fvar annotation"
  | .sort l => return some (← intern (.sort l.succ))
  | .const nm ls => match cx.cty nm with
    | some (uv, ty) => if uv == ls.length then return some (← instLC ls ty) else throw s!"levels of {nm}"
    | none => throw s!"unknown constant {nm}"
  | .lit _ => if cx.fams.contains .lit then return some (← intern (.const ``Nat [])) else throw "Nat literal node"
  | _ => return none

def recMissing (cx : Cx) (s : Nat) : M (Option Nat) := do
  let (h, args) ← spine s
  let .const f _ ← node h | return none
  let some sh := cx.recs f | return none
  if args.length > sh.nPre + sh.ni then return none
  if !(sh.k || match sh.rules with | [(k, _, _)] => (etaDs cx k).isSome | _ => false) then return none
  return some (sh.nPre + sh.ni + 1 - args.length)

set_option maxHeartbeats 1000000 in
mutual
def whnfCore (cx : Cx) : Nat → Nat → Nat → M Nat
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    let .app .. ← node e | return e
    if (← litOf? e).isSome then return e
    if let some r := (← get).wc[e]? then return r
    tick cx
    let (h, args) ← spine e
    let r ← match ← node h with
      | .lam .. => whnfCore cx n c (← betaHead e)
      | .const nm ls => match ← reduceRec cx n c nm ls args with
        | some r => whnfCore cx n c r
        | none => pure e
      | _ => pure e
    modify fun st => let m := st.wc; let st := { st with wc := {} }; { st with wc := m.insert e r }
    return r

def reduceRec (cx : Cx) : Nat → Nat → Name → List VLevel → List Nat → M (Option Nat)
  | 0, _, _, _, _ => throw "depth"
  | n + 1, c, rec, ls, args => do
    let some sh := cx.recs rec | return none
    let m := sh.nPre + sh.ni
    let some major0 := args[m]? | return none
    let isCtor (x : Nat) : M Bool := do
      let (h, _) ← spine x
      match ← node h with
      | .const k _ => return sh.rules.any (·.1 == k)
      | _ => return false
    let major1 ← if sh.k && !(← isCtor major0) then toCtorWhenK cx n c sh major0 else pure major0
    let propMajor ← (if cx.env.kp.majorNoWhnf then do isProp cx n c (← infer cx n c major1) else pure false)
    let mut major ← (if propMajor then pure major1 else whnf cx n c major1)
    if let some v ← (if cx.fams.contains .lit then litOf? major else pure none) then
      if v ≥ Soulgem.Spec.natUnaryBelow then
        let pred ← natC (v - 1)
        major ← apps (← get).succ [pred]
    if !(← isCtor major) then
      if let some x ← toCtorWhenStructure cx n c sh ls args major then major := x
    let (h, margs) ← spine major
    let .const k _ ← node h | return none
    let some q := sh.rules.findIdx? (·.1 == k) | return none
    let (_, _, nf) := sh.rules[q]!
    if margs.length < nf then return none
    let np := margs.length - nf
    let some (uv, lhs, rhs) := cx.ds (iotaName rec q) | return none
    if uv != ls.length then return none
    let as := args.take sh.nPre ++ margs.drop np
    let rest := args.drop (m + 1)
    let e0' ← apps (← intern (.const rec ls)) (args.take m ++ [major])
    let some Lb ← betaExact (← instLC ls lhs) as | return none
    if e0' != Lb then
      let some (f, g, ps) ← argPairs e0' Lb | return none
      if f != g then return none
      let some (aL, mL) := ps.getLast? | return none
      let some (k, k', kps) ← argPairs aL mL | return none
      let skip := paramsSkip cx (← get).s f k (ps.dropLast.map (·.1)) (kps.map (·.1)) (kps.map (·.2)) np
      let qs := ps.dropLast ++ (k, k') :: (if skip then kps.drop np else kps)
      for (a, b) in qs do
        if a != b && !as.contains b then let _ ← check cx n c b
      unless ← defeqArgs cx n c qs do return none
    return some (← apps (← apps (← instLC ls rhs) as) rest)

def toCtorWhenK (cx : Cx) : Nat → Nat → RecShape → Nat → M Nat
  | 0, _, _, _ => throw "depth"
  | n + 1, c, sh, major => do
    let [(k, np, 0)] := sh.rules | return major
    let some (.ctor cv) := cx.env.find? k | return major
    let some (uk, tk) := cx.cty k | return major
    let T ← whnf cx n c (← infer cx n c major)
    let (h, targs) ← spine T
    let .const I lsI ← node h | return major
    if I != cv.induct then return major
    if lsI.map lnorm != lsI then return major
    if targs.length < np then return major
    let some (uI, tI) := cx.cty I | return major
    if uk != lsI.length || uI != uk then return major
    let s := (← get).s
    let some (Ak, _) := peelPi s np tk | return major
    let some (AI, _) := peelPi s np tI | return major
    if Ak != AI then return major
    unless ← isProp cx n c T do return major
    let ctorApp ← apps (← intern (.const k lsI)) (targs.take np)
    if ← defeq cx n c T (← infer cx n c ctorApp) then return ctorApp else return major

def toCtorWhenStructure (cx : Cx) : Nat → Nat → RecShape → List VLevel → List Nat → Nat → M (Option Nat)
  | 0, _, _, _, _, _ => throw "depth"
  | n + 1, c, sh, ls, args, major => do
    let [(k, np, nf)] := sh.rules | return none
    if sh.ni != 0 then return none
    let some mi := args[sh.nPre - 1]? | return none
    if ← isSelector nf mi then return none
    if (etaDs cx k).isNone then return none
    let some (.ctor cv) := cx.env.find? k | return none
    let T ← whnf cx n c (← infer cx n c major)
    let (h, targs) ← spine T
    let .const I lsT ← node h | return none
    if I != cv.induct then return none
    if targs.length != cv.numParams then return none
    etaRule cx k T major

def whnf (cx : Cx) : Nat → Nat → Nat → M Nat
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    match ← node e with
    | .bvar _ | .sort _ | .pi .. | .lam .. | .fvar .. => return e
    | _ => pure ()
    if (← litOf? e).isSome then return e
    if let some r := (← get).wh[e]? then return r
    let mut t := e
    let mut r := e
    let mut done := false
    for _ in [0:cx.cap] do
      tick cx
      let t1 ← whnfCore cx n c t
      if let some v ← reduceNat cx n c t1 then r := v; done := true; break
      match ← unfold cx t1 with
      | some t2 => t := t2
      | none => r := t1; done := true; break
    unless done do throw "fuel"
    modify fun st => let m := st.wh; let st := { st with wh := {} }; { st with wh := m.insert e r }
    return r

def reduceNat (cx : Cx) : Nat → Nat → Nat → M (Option Nat)
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    if (← litOf? e).isSome || !cx.fams.contains .lit then return none
    let st ← get
    let .app g y ← node e | return none
    if g = st.succ then
      if !cx.fams.contains .succ then return none
      match ← litOf? (← whnf cx n c y) with
      | some v => return some (← natC (v + 1))
      | none => return none
    let .app op x ← node g | return none
    let .const opn [] ← node op | return none
    let some q0 := NatStep.ofOpB? opn 0 0 | return none
    if !cx.fams.contains q0.fam then return none
    let some a ← litOf? (← whnf cx n c x) | return none
    let some b ← litOf? (← whnf cx n c y) | return none
    let some q := NatStep.ofOpB? opn a b | throw "natCount: a Nat.pow or Nat.shiftLeft count above 2^32-1"
    if !certified cx.fams q then return none
    return some (← rhsC q)

def infer (cx : Cx) : Nat → Nat → Nat → M Nat
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    if let some t ← leafTy cx c e then return t
    if let some r := (← get).inf[e]? then return r
    tick cx
    let r ← match ← node e with
      | .app .. => do
        let (f, args) ← spine e
        let mut ty ← infer cx n c f
        let mut pend : List Nat := []
        for a in args do
          match ← node ty with
          | .pi _ B => ty := B; pend := a :: pend
          | _ =>
            let ty' ← whnf cx n c (← flushInst ty pend)
            let .pi _ B ← node ty' | throw "function expected (infer)"
            ty := B; pend := [a]
        flushInst ty pend
      | .lam A b => do
        let d ← lvlOf e
        intern (.pi A (← absAt (← infer cx n c (← openAt b A d)) d))
      | .pi A B => do
        let u ← sortOf cx n c A
        let v ← sortOf cx n c (← openAt B A (← lvlOf e))
        intern (.sort (.imax u v))
      | _ => throw "unreachable"
    modify fun st => let m := st.inf; let st := { st with inf := {} }; { st with inf := m.insert e r }
    return r

def sortOf (cx : Cx) : Nat → Nat → Nat → M VLevel
  | 0, _, _ => throw "depth"
  | n + 1, c, A => do
    match ← node (← whnf cx n c (← infer cx n c A)) with
    | .sort u => return u
    | _ => throw "type expected"

def check (cx : Cx) : Nat → Nat → Nat → M Nat
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    if let some t ← leafTy cx c e then return t
    if let some r := (← get).chk[e]? then return r
    tick cx
    let r ← match ← checkProj cx n c e, ← node e with
      | some T, _ => pure T
      | none, .app f a => do
        let fT ← check cx n c f
        let fT' ← match ← node fT with
          | .pi .. => pure fT
          | _ => whnf cx n c fT
        let .pi A B ← node fT' | throw s!"function expected: {← headName f}"
        let aT ← check cx n c a
        let cxA := if ← isEagerReduce a then { cx with eager := true } else cx
        unless ← defeq cxA n c A aT do throw s!"application type mismatch: {← headName f}; expected {← headName A}, got {← headName aT}"
        inst B a 0
      | none, .lam A b => do
        let _ ← checkSort cx n c A
        let d ← lvlOf e
        intern (.pi A (← absAt (← check cx n c (← openAt b A d)) d))
      | none, .pi A B => do
        let u ← checkSort cx n c A
        let v ← checkSort cx n c (← openAt B A (← lvlOf e))
        intern (.sort (.imax u v))
      | _, _ => throw "unreachable"
    modify fun st => let m := st.chk; let st := { st with chk := {} }; { st with chk := m.insert e r }
    return r

def checkProj (cx : Cx) : Nat → Nat → Nat → M (Option Nat)
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    let .app f _ ← node e | return none
    if (← get).chk.contains f then return none
    let (h, as) ← spine e
    let .const rec ls ← node h | return none
    let some sh := cx.recs rec | return none
    let some (uv, fns) := cx.projs rec | return none
    if sh.nPre < 2 || as.length != sh.nPre + 1 || uv > ls.length then return none
    let [(_, _, nf)] := sh.rules | return none
    let some sel := as[sh.nPre - 1]? | return none
    let some j ← selIdx nf sel | return none
    let some (some fn) := fns[j]? | return none
    let some x := as[sh.nPre]? | return none
    let fl ← instLC (ls.drop (ls.length - uv)) fn
    let args := as.take (sh.nPre - 2) ++ [x]
    let some t1 ← betaExact fl args | return none
    unless t1 == e do return none
    let ty0 ← infer cx n 0 fl
    let mut r : Option Nat := some ty0
    for a in args do
      r ← match r with
        | none => pure none
        | some ty => do
          let ty' ← whnf cx n c ty
          match ← node ty' with
          | .pi A B => do
            let aT ← check cx n c a
            if ← defeq cx n c A aT then
              let j ← inst B a 0
              pure (some j)
            else pure none
          | _ => pure none
    return r

def checkSort (cx : Cx) : Nat → Nat → Nat → M VLevel
  | 0, _, _ => throw "depth"
  | n + 1, c, A => do
    match ← node (← whnf cx n c (← check cx n c A)) with
    | .sort u => return u
    | _ => throw "type expected"

def isProp (cx : Cx) : Nat → Nat → Nat → M Bool
  | 0, _, _ => throw "depth"
  | n + 1, c, T => do
    match ← node (← whnf cx n c (← infer cx n c T)) with
    | .sort l => return isZeroU l
    | _ => return false

def defeq (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    if t = s then return true
    if ← eqvC n t s then return true
    if (← get).neg.contains (t, s) then return false
    tick cx
    let r ← defeqCore cx n c t s
    if r then modify fun st => let m := st.eqv; let st := { st with eqv := {} }; { st with eqv := m.insert (t, s) }
    else modify fun st => let m := st.neg; let st := { st with neg := {} }; { st with neg := m.insert (t, s) }
    return r

def quick (cx : Cx) : Nat → Nat → Nat → Nat → M (Option Bool)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    if t = s then return some true
    match ← node t, ← node s with
    | .lam A b, .lam A' b' =>
      unless A = A' || (← defeq cx n c A A') do return some false
      let d := max (← lvlOf t) (← lvlOf s)
      return some (← defeq cx n c (← openAt b A d) (← openAt b' A d))
    | .pi A b, .pi A' b' =>
      unless A = A' || (← defeq cx n c A A') do return some false
      let d := max (← lvlOf t) (← lvlOf s)
      return some (← defeq cx n c (← openAt b A d) (← openAt b' A d))
    | .sort u, .sort v => return some (levelEqU u v)
    | _, _ =>
      if (← litOf? t).isSome && (← litOf? s).isSome then return some false
      return none

def defeqCore (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    if let some r ← quick cx n c t s then return r
    if s = (← get).btrue then
      if cx.eager || (← lvlOf t) = 0 then
        if (← whnf cx n c t) = s then return true
    if let some r ← proofIrrel cx n c t s then return r
    let tn ← whnfCore cx n c t
    let sn ← whnfCore cx n c s
    if !(tn = t && sn = s) then
      if let some r ← quick cx n c tn sn then return r
    let (r?, tn, sn) ← lazyDelta cx n c tn sn
    if let some r := r? then return r
    match ← node tn, ← node sn with
    | .const a la, .const b lb => if a == b && levelsEq la lb then return true
    | .bvar i, .bvar j => if i == j then return true
    | _, _ => pure ()
    if ← projEq cx n c tn sn then return true
    if ← defeqApp cx n c tn sn then return true
    if ← etaExp cx n c tn sn then return true
    if ← etaExp cx n c sn tn then return true
    if ← etaStruct cx n c tn sn then return true
    if ← etaStruct cx n c sn tn then return true
    unitLike cx n c tn sn

def proofIrrel (cx : Cx) : Nat → Nat → Nat → Nat → M (Option Bool)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let tT ← infer cx n c t
    if !(← isProp cx n c tT) then return none
    return some (← defeq cx n c tT (← infer cx n c s))

def defeqArgs (cx : Cx) : Nat → Nat → List (Nat × Nat) → M Bool
  | 0, _, _ => throw "depth"
  | _ + 1, _, [] => return true
  | n + 1, c, (a, b) :: ps => do
    unless ← defeq cx n c a b do return false
    defeqArgs cx n c ps

def defeqApp (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let .app .. ← node t | return false
    let .app .. ← node s | return false
    let whole : M Bool := do
      let some (f, g, ps) ← argPairs t s | return false
      unless ← defeq cx n c f g do return false
      defeqArgs cx n c ps
    match ← projSplit cx t s with
    | some (f, g, ps) =>
      if ← projEq cx n c f g then
        if ← defeqArgs cx n c ps then pure true else whole
      else whole
    | none => whole

def projEq (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let (h, as) ← spine t
    let (h', bs) ← spine s
    let .const rec ls ← node h | return false
    let .const rec' ls' ← node h' | return false
    if rec != rec' || !levelsEq ls ls' || as.length != bs.length then return false
    let some sh := cx.recs rec | return false
    let some (uv, fns) := cx.projs rec | return false
    if sh.nPre < 2 || as.length != sh.nPre + 1 || uv > ls.length then return false
    let [(_, _, nf)] := sh.rules | return false
    let some sel := as[sh.nPre - 1]? | return false
    let some j ← selIdx nf sel | return false
    let some (some f) := fns[j]? | return false
    let np := sh.nPre - 2
    let some x := as[sh.nPre]? | return false
    let some x' := bs[sh.nPre]? | return false
    let fl ← instLC (ls.drop (ls.length - uv)) f
    let some t1 ← betaExact fl (as.take np ++ [x]) | return false
    unless t1 == t do return false
    let fl' ← instLC (ls'.drop (ls'.length - uv)) f
    let some s1 ← betaExact fl' (bs.take np ++ [x']) | return false
    unless s1 == s do return false
    defeq cx n c x x'

def offset (cx : Cx) : Nat → Nat → Nat → Nat → M (Option Bool)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    if (← litOf? t) == some 0 && (← litOf? s) == some 0 then return some true
    match ← succOf? cx t, ← succOf? cx s with
    | some t', some s' => return some (← defeqCore cx n c t' s')
    | _, _ => return none

def lazyDelta (cx : Cx) : Nat → Nat → Nat → Nat → M (Option Bool × Nat × Nat)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, tn, sn => do
    tick cx
    if let some r ← offset cx n c tn sn then return (some r, tn, sn)
    if cx.eager || ((← lvlOf tn) = 0 && (← lvlOf sn) = 0) then
      if let some tn' ← reduceNat cx n c tn then return (some (← defeqCore cx n c tn' sn), tn, sn)
      if let some sn' ← reduceNat cx n c sn then return (some (← defeqCore cx n c tn sn'), tn, sn)
    let delta (e : Nat) : M Nat := do
      match ← unfold cx e with
      | some e' => whnfCore cx n c e'
      | none => throw "delta"
    let cont (t s : Nat) : M (Option Bool × Nat × Nat) := do
      match ← quick cx n c t s with
      | some r => return (some r, t, s)
      | none => lazyDelta cx n c t s
    match ← isDelta cx tn, ← isDelta cx sn with
    | none, none => return (none, tn, sn)
    | some _, none => cont (← delta tn) sn
    | none, some _ => cont tn (← delta sn)
    | some (nt, ht), some (ns, hs) =>
      if ht < hs then cont tn (← delta sn)
      else if hs < ht then cont (← delta tn) sn
      else
        let regular := ht != 0 && ht != (1 <<< 30)
        if nt == ns && regular && !(← get).fail.contains (tn, sn) then
          if let some (f, g, ps) ← argPairs tn sn then
            if let (.const a la, .const b lb) := (← node f, ← node g) then
              if a == b && levelsEq la lb && !ps.isEmpty then
                if ← defeqArgs cx n c ps then return (some true, tn, sn)
          modify fun st => let m := st.fail; let st := { st with fail := {} }; { st with fail := m.insert (tn, sn) }
        cont (← delta tn) (← delta sn)

def etaExp (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    if (← node s) matches .lam .. then return false
    if (← node t) matches .lam .. then
      let .pi A _ ← node (← whnf cx n c (← infer cx n c s)) | return false
      let ex ← intern (.lam A (← intern (.app (← closedId s) (← intern (.bvar 0)))))
      defeq cx n c t ex
    else
      let some k ← recMissing cx s | return false
      unless ← defeq cx n c (← infer cx n c t) (← infer cx n c s) do return false
      let some (t', s') ← etaSat cx n c t s k | return false
      let r ← whnfCore cx n c s'
      if r == s' then return false
      defeq cx n c t' r

/-- `t` and `s` applied to `k` fresh variables whose types are the binders of `s`'s type. -/
def etaSat (cx : Cx) : Nat → Nat → Nat → Nat → Nat → M (Option (Nat × Nat))
  | 0, _, _, _, _ => throw "depth"
  | _ + 1, _, t, s, 0 => return some (t, s)
  | n + 1, c, t, s, k + 1 => do
    let .pi A _ ← node (← whnf cx n c (← infer cx n c s)) | return none
    let x ← intern (.fvar (max (← lvlOf t) (← lvlOf s)) A)
    etaSat cx n c (← intern (.app t x)) (← intern (.app s x)) k

def etaStruct (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let (h, args) ← spine s
    let .const k ls ← node h | return false
    let some (.ctor cv) := cx.env.find? k | return false
    if args.length > cv.numParams + cv.numFields then return false
    if (etaDs cx k).isNone then return false
    let sT ← infer cx n c s
    unless ← defeq cx n c (← infer cx n c t) sT do return false
    if args.length < cv.numParams + cv.numFields then
      let some (t', s') ← etaSat cx n c t s (cv.numParams + cv.numFields - args.length) | return false
      etaStruct cx n c t' s'
    else
      let T ← whnf cx n c sT
      let some r ← etaRule cx k T t | return false
      let (rh, fs) ← spine r
      if fs.length != args.length then return false
      unless ← defeqArgs cx n c (fs.zip args) do return false
      defeq cx n c rh h

def isUnitLike (cx : Cx) : Nat → Nat → Nat → Std.HashMap Nat Bool → M (Bool × Std.HashMap Nat Bool)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, T, m => do
    if let some b := m[T]? then return (b, m)
    let I ← whnf cx n c T
    let r ← (match ← node I with
      | .pi A B => do isUnitLike cx n c (← openAt B A (← lvlOf I)) m
      | _ => ulStruct cx n c I m)
    return (r.1, r.2.insert T r.1)

def ulStruct (cx : Cx) : Nat → Nat → Nat → Std.HashMap Nat Bool → M (Bool × Std.HashMap Nat Bool)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, I, m => do
    let (h, args) ← spine I
    let .const nI ls ← node h | return (false, m)
    let some (k, np, nf) := ctorOf cx nI | return (false, m)
    if args.length != np then return (false, m)
    let some r ← etaRule cx k I (← intern (.fvar (← lvlOf I) I)) | return (false, m)
    let (rh, rargs) ← spine r
    if rargs.length != np + nf then return (false, m)
    let mk ← apps (← intern (.const k ls)) args
    if (← apps rh (rargs.take np)) != mk then return (false, m)
    ulFields cx n c (← infer cx n c mk) nf m

def ulFields (cx : Cx) : Nat → Nat → Nat → Nat → Std.HashMap Nat Bool → M (Bool × Std.HashMap Nat Bool)
  | 0, _, _, _, _ => throw "depth"
  | _ + 1, _, _, 0, m => return (true, m)
  | n + 1, c, F, k + 1, m => do
    let .pi D B ← node F | return (false, m)
    let r ← (if ← isProp cx n c D then pure (true, m) else isUnitLike cx n c D m)
    if !r.1 then return (false, r.2)
    ulFields cx n c (← whnf cx n c (← openAt B D (← lvlOf F))) k r.2

def unitLike (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let T ← whnf cx n c (← infer cx n c t)
    unless (← isUnitLike cx n c T {}).1 do return false
    defeq cx n c T (← infer cx n c s)
end

def depth : Nat := 8388608

def checkValue (cx : Cx) (ty val : Nat) : M Unit := do
  let _ ← checkSort cx depth 0 ty
  let vT ← check cx depth 0 val
  unless ← defeq cx depth 0 vT ty do throw "value type mismatch"

end M
end Sgcheck.U
