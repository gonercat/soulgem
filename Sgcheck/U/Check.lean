import Sgcheck.U.Ops
import Sgcheck.U.LevelFast
import Sgcheck.Search.Replay
import Soulgem.Spec.Lit
import Soulgem.SpecK.NatOps.Step

/-! # The untyped checker on store ids

lean4lean's `TypeChecker` strategy (ported move for move in `Sgcheck/Search/L4L.lean`), on ids of
one hash-consed store, with no certificates: each answer is to be proved sound from the move's lemma under `MetaK`.
Changes against the kernel, as in that port: de Bruijn indices over a context id (contexts are
hash-consed, so cache keys are `(context, term)`); a projection is a recursor application with a field-selector minor;
a numeral is `natB n` recognized in its canonical form (`litOf?`); δ, ι and η read the equations `ds` holds.

Every function takes structural fuel `n` (one level per nested call) and the state counts steps against `Cx.cap`
(lean4lean's `deterministicTimeout`); running out of either is a refusal, never an acceptance. -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem.SpecK.NatOps Sgcheck.Search

/-- The environment as the checker reads it; terms are store ids. -/
structure Cx where
  /-- A constant's universe count and type. -/
  cty : Name → Option (Nat × Nat)
  /-- An equation: universe count, left side, right side (δ under the constant, ι under `iotaName`, η under
  `etaKey`). -/
  ds : Name → Option (Nat × Nat × Nat)
  /-- Definitional height (`hintHeight`): `some` exactly for δ-unfoldable constants. -/
  ht : Name → Option Nat
  recs : Name → Option RecShape
  env : KEnv
  fams : List NumFam
  /-- Projection templates by structure recursor: the universe count and, per field `i`, the id of the
  projection function `λ ps x. S.rec ps M sel x` whose β-instances are the translator's projection images
  (`PSite.fn` at a block site, annotation-stripped), `none` for a field whose template the sweep could not check. `projEq` reads them. -/
  projs : Name → Option (Nat × Array (Option Nat)) := fun _ => none
  /-- Steps one top-level question may take. -/
  cap : Nat := 10000000
  /-- lean4lean's `eagerReduce` mode (TypeChecker.lean 339, 812, 870 at 23fd034): set while comparing the type of an
  argument `eagerReduce _ x`; the `Bool.true` shortcut and `reduceNat` then also apply to open terms. It chooses
  moves only, so soundness does not read it (without it a `Nat.Linear` reflection proof is compared
  argument-wise). -/
  eager : Bool := false


/-! ## Lowering's memos

A question about terms that mention none of the innermost `j` binders of its context is asked `j` entries out, its
terms lowered by `j` (`M.lowerPair`). lean4lean names binders by fvars, so such a question is one
question under every binder chain and its caches share it; de Bruijn ids differ by the lift. A lowering is used only after
`lift j e' 0 = e` is recomputed, so the memos below are heuristics: a wrong or stale entry costs a missed lowering,
never a wrong answer. -/

/-- The lowering heuristics' memos by store id, cleared with the caches. -/
structure Hx where
  /-- loose-variable bitmask (bit `b`: variable `b` occurs loose) -/
  lv : Std.HashMap Nat Nat := {}
  /-- tree size, capped at `lowerSize + 1` -/
  sz : Std.HashMap Nat Nat := {}
  /-- structural hash with every variable hashed alike, so a term and its lifts collide -/
  bh : Std.HashMap Nat UInt64 := {}
  /-- big questions met once, by (outer context, hashes) -/
  seen : Std.HashSet (Nat × UInt64 × UInt64) := {}
  /-- lowered ids by (id, amount) -/
  lw : Std.HashMap (Nat × Nat) Nat := {}
  /-- ids lowered by (id, amount, cutoff), cutoff > 0 -/
  lwk : Std.HashMap (Nat × Nat × Nat) Nat := {}
  /-- gap plans by (context, mask) (`gapGo`) -/
  gp : Std.HashMap (Nat × Nat) (Option (Nat × Nat × Nat × List Nat)) := {}
  /-- gap contexts built, by (context, mask) (`gapCtx`) -/
  gc : Std.HashMap (Nat × Nat) (Nat × Nat × Nat) := {}
  /-- the store's size when the row's run began (`Sweep.fresh`): the growth test (`lowGrowMax`) -/
  s0 : Nat := 0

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

def szGo (cap : Nat) (s : Store) (i : Nat) (m : Std.HashMap Nat Nat) : Nat × Std.HashMap Nat Nat :=
  match m[i]? with
  | some v => (v, m)
  | none =>
    let (v, m) : Nat × Std.HashMap Nat Nat := match s.nodes[i]? with
      | some (.app f a) | some (.lam f a) | some (.pi f a) =>
        if hb : f < i ∧ a < i then
          let (x, m) := szGo cap s f m
          let (y, m) := szGo cap s a m
          (min cap (1 + x + y), m)
        else (1, m)
      | _ => (1, m)
    (v, m.insert i v)
termination_by i
decreasing_by all_goals omega

def bhGo (s : Store) (i : Nat) (m : Std.HashMap Nat UInt64) : UInt64 × Std.HashMap Nat UInt64 :=
  match m[i]? with
  | some v => (v, m)
  | none =>
    let (v, m) : UInt64 × Std.HashMap Nat UInt64 := match s.nodes[i]? with
      | some (.bvar _) => (7, m)
      | some (.app f a) =>
        if hb : f < i ∧ a < i then
          let (x, m) := bhGo s f m
          let (y, m) := bhGo s a m
          (mixHash x y + 1, m)
        else (0, m)
      | some (.lam A b) =>
        if hb : A < i ∧ b < i then
          let (x, m) := bhGo s A m
          let (y, m) := bhGo s b m
          (mixHash x y + 2, m)
        else (0, m)
      | some (.pi A b) =>
        if hb : A < i ∧ b < i then
          let (x, m) := bhGo s A m
          let (y, m) := bhGo s b m
          (mixHash x y + 3, m)
        else (0, m)
      | some x => (hash x, m)
      | none => (0, m)
    (v, m.insert i v)
termination_by i
decreasing_by all_goals omega

/-- Trailing zeros: the least loose variable of a mask. -/
def tz (m : Nat) : Nat :=
  if h : m = 0 then 0 else if m % 2 = 1 then 0 else 1 + tz (m / 2)
termination_by m
decreasing_by omega

/-- Context `c`'s chain, innermost first: (entry type, context id), at most `f` entries. -/
def chainOf (cx : Array (Nat × Nat)) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | f + 1, c =>
    if c = 0 then [] else
    match cx[c]? with
    | some (A, p) => (A, c) :: (if p < c then chainOf cx f p else [])
    | none => []

/-- The variable mask `need` closed over the chain: a needed entry's type's variables are needed too. -/
def closeGo (s : Store) : List (Nat × Nat) → Nat → Nat → Std.HashMap Nat Nat → Nat × Std.HashMap Nat Nat
  | [], _, need, lv => (need, lv)
  | (A, _) :: rest, i, need, lv =>
    if need.testBit i then
      let (v, lv) := lvGo s A lv
      closeGo s rest (i + 1) (need ||| (v <<< (i + 1))) lv
    else closeGo s rest (i + 1) need lv

/-- The plan for a question with variable mask `m` in context `c`: the innermost run of entries outside the
closure of `m` (`closeGo`), as its size `j`, the count `k` of entries below it, the context above it, and the `k`
inner entries' types, outermost first; `none` when the closure leaves no entry out. A heuristic: `lowerPair` checks
what it proposes. Memoized by (context, mask). -/
def gapGo (cx : Array (Nat × Nat)) (s : Store) (c m : Nat) (hx : Hx) :
    Option (Nat × Nat × Nat × List Nat) × Hx :=
  match hx.gp[(c, m)]? with
  | some r => (r, hx)
  | none =>
    let gp := hx.gp
    let lv := hx.lv
    let hx := { hx with gp := {}, lv := {} }
    let ch := chainOf cx cx.size c
    let L := ch.length
    let (need, lv) := closeGo s ch 0 m lv
    let r := match (List.range L).find? (fun i => !need.testBit i) with
      | none => none
      | some q =>
        let j := ((List.range (L - q)).takeWhile fun d => !need.testBit (q + d)).length
        let base := ((ch.drop (q + j)).head?.map (·.2)).getD 0
        some (j, q, base, ((ch.take q).map (·.1)).reverse)
    (r, { hx with lv := lv, gp := gp.insert (c, m) r })

end Hx

/-- Tree size above which a question is lowered only from its second occurrence (`M.seenTwice`): lowering every question
costs witness checks and copies of big terms nothing else checks, while a lower bound on size loses the questions whose
repeats are bigger. `check` is not lowered: it runs on every image node the translator builds. -/
def lowerSize : Nat := 256

/-- Gap proposals stop in a row that has added `lowGrowMax` store nodes at more than `lowNodesPerStep` nodes per step;
its questions are then asked in place. A lowered question runs on lowered copies of its terms, so lowering trades
steps for store. Both conditions are needed: the node floor alone would stop rows that add many nodes at a low rate
per step, and the rate alone would stop small rows. -/
def lowGrowMax : Nat := 3000000

/-- See `lowGrowMax`. -/
def lowNodesPerStep : Nat := 64

structure St where
  s : Store := {}
  /-- Contexts: entry `c` is `(binder type, outer context)`; context 0 is empty. -/
  cx : Array (Nat × Nat) := #[(0, 0)]
  cxIds : Std.HashMap (Nat × Nat) Nat := {}
  /-- Ids of `Nat.zero`, `Nat.succ`, `Bool.true` and `dblV` (`St.init`). -/
  zero : Nat := 0
  succ : Nat := 0
  btrue : Nat := 0
  dbl : Nat := 0
  wc : Std.HashMap (Nat × Nat) Nat := {}
  wh : Std.HashMap (Nat × Nat) Nat := {}
  inf : Std.HashMap (Nat × Nat) Nat := {}
  chk : Std.HashMap (Nat × Nat) Nat := {}
  eqv : Std.HashSet (Nat × Nat × Nat) := {}
  /-- `instL` answers by (id, levels): ids denote fixed terms, so an answer holds for the rest of the run (until
  compaction). Without it δ, ι and constant types re-instantiate a definition's whole body at every use. -/
  il : Std.HashMap (Nat × List VLevel) Nat := {}
  /-- the `liftN` memo of the store operations, by (amount, id, cutoff) -/
  lm : Std.HashMap (Nat × Nat × Nat) Nat := {}
  fail : Std.HashSet (Nat × Nat × Nat) := {}
  /-- `defeq`'s false answers: a false answer claims nothing (`EqQ` reads only `true`), so a hit needs no invariant.
  Without it a failing inner question was re-asked at every level of a projection chain (150485 under the kernel's
  argument order: 730k steps, `#0 ≟ #1` asked 42k times). -/
  neg : Std.HashSet (Nat × Nat × Nat) := {}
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

/-- Change the store: it is taken out of the state first, so the change happens in place (a store changed
while the state still held it would be copied whole at every new node). -/
@[inline] def onStore {α : Type} (f : Store → α × Store) : M α := fun st =>
  let s := st.s
  let st := { st with s := {} }
  let (a, s) := f s
  .ok a { st with s := s }

@[inline] def intern (x : Node) : M Nat := onStore fun s => let (s', j) := s.intern x; (j, s')

/-- Drop every id at or above `m` but what `roots` reach (`Store.compact`), with the contexts and caches, which may
name dropped ids; the roots' new ids. -/
def compactTo (m : Nat) (roots : Array Nat) : M (Array Nat) := fun st =>
  let s := st.s
  let st : St := { st with
    s := {}, cx := #[(0, 0)], cxIds := {}, wc := {}, wh := {}, inf := {}, chk := {}, eqv := {}, il := {}, lm := {}, fail := {}, hx := {} }
  match s.compact m roots with
  | some (s, rs) => .ok rs { st with s := s }
  | none => .error s!"compaction lost a child at mark {m}" st

/-- The store with its top made part of its base (`Store.freeze`), before the sweep hands a state to the block oracle:
each question then copies only what it adds. -/
def freeze : M Unit := fun st =>
  let s := st.s
  let st : St := { st with s := {} }
  .ok () { st with s := s.freeze }

@[inline] def storeOp (what : String) (f : Store → Option Nat × Store) : M Nat := do
  match ← onStore f with
  | some j => pure j
  | none => throw s!"store {what}"
@[inline] def storeOpL (what : String) (f : Store → Std.HashMap (Nat × Nat × Nat) Nat →
    Option Nat × Store × Std.HashMap (Nat × Nat × Nat) Nat) : M Nat := fun st =>
  let s := st.s
  let lm := st.lm
  let st := { st with s := {}, lm := {} }
  match f s lm with
  | (some j, s', lm') => .ok j { st with s := s', lm := lm' }
  | (none, s', lm') => .error s!"store {what}" { st with s := s', lm := lm' }
def lift (n i k : Nat) : M Nat := storeOpL "lift" fun s l => s.liftL l n i k
def inst (i a : Nat) (k : Nat := 0) : M Nat := storeOpL "inst" fun s l => s.instLm l i a k
def instL (ls : List VLevel) (i : Nat) : M Nat := storeOp "instL" fun s => s.instL ls i
def instMany (i : Nat) (rs : Array Nat) : M Nat := storeOpL "instMany" fun s l => s.instManyL l i rs
def instManyAt (i : Nat) (rs : Array Nat) (k : Nat) : M Nat :=
  storeOpL "instManyAt" fun s l => s.instManyAtL l i rs k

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

/-- The context `A :: c`. -/
def push (c A : Nat) : M Nat := do
  let st ← get
  if let some j := st.cxIds[(A, c)]? then
    -- the hit is re-read from the table, so soundness reads no invariant of `cxIds` (context 0 is the empty one)
    if j ≠ 0 ∧ st.cx[j]? = some (A, c) then return j
  modifyGet fun st =>
    let (cx, ids) := (st.cx, st.cxIds)
    let st := { st with cx := #[], cxIds := {} }
    (cx.size, { st with cx := cx.push (A, c), cxIds := ids.insert (A, c) cx.size })

/-- The type of variable `i` in context `c`: entry `i`'s type lifted by `i + 1`. -/
def bvarTy (c i : Nat) : M Nat := do
  let st ← get
  let rec go (c : Nat) : Nat → Option Nat
    | 0 => if c = 0 then none else (st.cx[c]?).map (·.1)
    | j + 1 => if c = 0 then none else (st.cx[c]?).bind fun (_, p) => go p j
  match go c i with
  | some A => lift (i + 1) A 0
  | none => throw s!"loose bvar {i}"

/-- `n` if id `i` is `natB n` in canonical form (`L4L.litOf?`). -/
def litOf? (i : Nat) : M (Option Nat) := do
  let st ← get
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | f + 1, i =>
      if i = st.zero then some 0 else
      match st.s.nodes[i]? with
      | some (.app g x) =>
        if g = st.succ then (go f x).bind fun k =>
          if k + 1 < Soulgem.Spec.natUnaryBelow || (Soulgem.Spec.natUnaryBelow ≤ k && k % 2 == 0) then some (k + 1)
          else none
        else if g = st.dbl then (go f x).bind fun k =>
          if Soulgem.Spec.natUnaryBelow ≤ 2 * k then some (2 * k) else none
        else none
      | _ => none
  -- fuel `i + 1`: a node's children are below it (`Store.Inv.node`), so the walk from `i` meets at most `i + 1` nodes and
  -- reads a canonical numeral of any size. A fixed 1024 stopped at about 2^392 (two nodes a bit above `natUnaryBelow`),
  -- where the kernel computes on any literal: Mathlib's `Real.log_five_near_10` compares 772-bit numerals
  --
  return go (i + 1) i

def natB (n : Nat) : M Nat := ofV (Soulgem.Spec.natB n)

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
    | .app .. => "app"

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
  -- the equation's left side is `n` at its own levels (the sweep inserts `.const nm (ownLevels u)`); checked here so
  -- that δ's soundness reads the equation, not a promise about how the table was built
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

/-- Head β: the head's λ-telescope takes as many arguments as it can in one substitution (the kernel's
`instantiate`), then again while the head is a λ; at most `n` rounds, then a refusal (a tail call). -/
def betaGo : Nat → Nat → M Nat
  | 0, _ => throw "beta"
  | n + 1, e => do
    let (h, args) ← spine e
    let (m, b) ← lamPeel args.length h
    if m = 0 then return e
    betaGo n (← apps (← instMany b (args.take m).reverse.toArray) (args.drop m))

/-- Head β steps. -/
def betaHead (i : Nat) : M Nat := betaGo 1000000 i

/-- `f`'s body under exactly `as.length` leading λs, `as` substituted in one pass (`none` when `f` has fewer or more
λs). The β-instance of a template at its arguments, whose shape (not just reachability) a proof can read. -/
def betaExact (f : Nat) (as : List Nat) : M (Option Nat) := do
  let (k, b) ← lamPeel (as.length + 1) f
  if k != as.length then return none
  return some (← instMany b as.reverse.toArray)

/-- `x` as a successor's argument, by `natB (n+1) ≡ succ (natB n)`. -/
def succOf? (cx : Cx) (i : Nat) : M (Option Nat) := do
  let st ← get
  if let some (.app g x) := st.s.nodes[i]? then if g = st.succ then return some x
  -- the literal facts (`natB (n+1) ≡ succ (natB n)`) hold once the Nat block is in (`lit` is among the families)
  if !cx.fams.contains .lit then return none
  match ← litOf? i with
  | some (n + 1) => return some (← natB n)
  | _ => return none

def argPairs (t s : Nat) : M (Option (Nat × Nat × List (Nat × Nat))) := do
  let (f, as) ← spine t
  let (g, bs) ← spine s
  return if as.length == bs.length then some (f, g, as.zip bs) else none

/-- Both sides a projection recursor applied to more arguments than its template takes (`Mul.mul i a b` unfolded is
`Mul.rec ps M sel i a b`), at one length: the template-length prefixes and the remaining argument pairs. lean4lean
holds `(.proj i) a b` and compares `i`, `a`, `b`; comparing the whole spines compared the parameters, motives and minors
too (341211: 147k `defeqApp` calls in 3e6 steps, 72k of them recursor-headed, against lean4lean's 4,743 on the whole
row). `projEq` decides the prefixes. -/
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

/-- The binder types of `i`'s first `n` λs, outermost first, and what is under them. -/
def peelLam (s : Store) : Nat → Nat → Option (List Nat × Nat)
  | 0, i => some ([], i)
  | n + 1, i => match s.nodes[i]? with
    | some (.lam A b) => (peelLam s n b).map fun r => (A :: r.1, r.2)
    | _ => none

/-- The binder types of `i`'s first `n` Πs, outermost first, and what is under them. -/
def peelPi (s : Store) : Nat → Nat → Option (List Nat × Nat)
  | 0, i => some ([], i)
  | n + 1, i => match s.nodes[i]? with
    | some (.pi A b) => (peelPi s n b).map fun r => (A :: r.1, r.2)
    | _ => none

/-- The ids are the variables `#(n-1), …, #0`, `n` their number. -/
def isVars (s : Store) : List Nat → Bool
  | [] => true
  | x :: xs => s.nodes[x]? == some (.bvar xs.length) && isVars s xs

/-- The ids are the variables `#(k+n-1), …, #k`, `n` their number. -/
def isVarsAbove (s : Store) (k : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => s.nodes[x]? == some (.bvar (xs.length + k)) && isVarsAbove s k xs

/-- `X` is `S` applied to the variables `#(d-1), …, #(d-np)` and then any arguments. -/
def headVarsB (s : Store) (S : Name) (np d X : Nat) : Bool :=
  let (h, xs) := s.spine X
  (match s.nodes[h]? with | some (.const S' _) => S' == S | _ => false) &&
    np ≤ xs.length && np ≤ d && isVarsAbove s (d - np) (xs.take np)

/-- `r`'s type binds its `d+1`-th variable at `S` applied to the first `np` variables (`headVarsB`). -/
def recMajB (cx : Cx) (s : Store) (r S : Name) (np d : Nat) : Bool :=
  match cx.cty r with
  | some (_, tR) => match peelPi s d tR with
    | some (_, b1) => match s.nodes[b1]? with
      | some (.pi D _) => headVarsB s S np d D
      | _ => false
    | none => false
  | none => false

/-- `kn`'s type is `d` binders ending in `S` applied to the first `np` variables. -/
def ctorResB (cx : Cx) (s : Store) (kn S : Name) (np d : Nat) : Bool :=
  match cx.cty kn with
  | some (_, tK) => match peelPi s d tK with
    | some (_, R) => headVarsB s S np d R
    | none => false
  | none => false

/-- In `reduceRec`'s comparison of `e0' = f pre M` (`M = k ms`) with the rule's instance, the
pairs of `M`'s first `np` arguments may be skipped when the rule's constructor takes `pre`'s first `np` ids there (`bs`),
`f` is a structure recursor `r` (so `S = r.getPrefix` is injective, `ProjInj`), `r`'s type binds the major at `S`
applied to its first `np` variables, and `k`'s type ends in `S` applied to its first `np` variables. Then `M`'s two
types are `S pre[..np] …` and `S ms[..np] …`, so the pairs are convertible by uniqueness of typing and `InjAt`: the
kernel never compares them. -/
def paramsSkip (cx : Cx) (s : Store) (f k : Nat) (pre ms bs : List Nat) (np : Nat) : Bool :=
  match s.nodes[f]?, s.nodes[k]? with
  | some (.const r _), some (.const kn _) =>
    (cx.projs r).isSome && bs.take np == pre.take np && recMajB cx s r r.getPrefix np pre.length &&
      ctorResB cx s kn r.getPrefix np ms.length
  | _, _ => false

/-- The head `I.{own levels}` of the `n+1`-th binder type of rule side `lhs` when that binder type is `I` applied to the
first `n` variables and `I`'s first `n` Π domains (`cty`) are the rule's first `n` binder types. -/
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

/-- `x ≡ R` by `k`'s η rule (`etaKey k`), `x` of type `T`, an id whose spine is `I ls ps`: the rule's sides at `ls` and
`ps ++ [x]`, β-reduced; the left side must reduce to `x`. The rule must bind its first `ps.length` variables at `I`'s
own Π domains and the next at `I` (its own levels) applied to them, so the instance is typed from `x : T`: the
parameters' typings come from `T`'s, not from an occurrence in the rule. -/
def etaRule (cx : Cx) (k : Name) (T x : Nat) : M (Option Nat) := do
  let some (uv, lhs, rhs) := cx.ds (etaKey k) | return none
  let (Th, ps) ← spine T
  let .const _ ls ← node Th | return none
  if uv != ls.length then return none
  let some Xh := etaHead cx (← get).s uv lhs ps.length | return none
  if (← instLC ls Xh) != Th then return none
  let as := ps ++ [x]
  let Lb ← betaHead (← apps (← instLC ls lhs) as)
  if Lb != x then return none
  return some (← betaHead (← apps (← instLC ls rhs) as))

/-- The context a question about `e` is asked in: the empty one when `e` is closed. A closed term's answers hold in
every context (weakening, `IsDefEq.weakNC`: constant types and rules are closed), and the kernel's caches, keyed by the
term, share them; keyed by (context, id), U re-checked a closed subterm under each binder chain. -/
@[inline] def ctxFor (c e : Nat) : M Nat := do
  if c = 0 then return 0
  return if (← rng e) = 0 then 0 else c

/-- `ctxFor` for a pair: the empty context when both are closed. -/
@[inline] def ctxFor2 (c t s : Nat) : M Nat := do
  if c = 0 then return 0
  return if (← rng t) = 0 && (← rng s) = 0 then 0 else c

/-- Run a heuristic on the lowering memos. The memos are taken out of the state first, so they change in place. -/
@[inline] def onHx {α : Type} (f : Store → Hx → α × Hx) : M α := fun st =>
  let hx := st.hx
  let st := { st with hx := {} }
  let (a, hx) := f st.s hx
  .ok a { st with hx := hx }

/-- The loose-variable mask of `i`. -/
def lvMask (i : Nat) : M Nat := onHx fun s hx =>
  let m := hx.lv
  let hx := { hx with lv := {} }
  let (v, m) := Hx.lvGo s i m
  (v, { hx with lv := m })

/-- `t` and `s` have tree size at most `lowerSize` together. -/
def isSmall (t s : Nat) : M Bool := onHx fun st hx =>
  let m := hx.sz
  let hx := { hx with sz := {} }
  let (x, m) := Hx.szGo (lowerSize + 1) st t m
  let (y, m) := Hx.szGo (lowerSize + 1) st s m
  (x + y ≤ lowerSize, { hx with sz := m })

/-- Whether the question (`c`, `t`, `s`) up to lifts was met before; records it. -/
def seenTwice (c t s : Nat) : M Bool := onHx fun st hx =>
  let m := hx.bh
  let seen := hx.seen
  let hx := { hx with bh := {}, seen := {} }
  let (x, m) := Hx.bhGo st t m
  let (y, m) := Hx.bhGo st s m
  if seen.contains (c, x, y) then (true, { hx with bh := m, seen := seen })
  else (false, { hx with bh := m, seen := seen.insert (c, x, y) })

/-- The context `j` entries out from `c`. -/
def parentN : Nat → Nat → M (Option Nat)
  | 0, c => return some c
  | j + 1, c => do
    if c = 0 then return none
    match (← get).cx[c]? with
    | some (_, p) => if p < c then parentN j p else return none
    | none => return none

/-- `t` with its innermost `j` variables instantiated (by `Bool.true`, which a term without them never meets), in one
walk (`instMany`, the kernel's `instantiate`): `j` one-variable passes build `j - 1` intermediate terms. -/
def instDummyN (j t : Nat) : M Nat := do
  if j = 0 then return t
  instMany t (Array.replicate j (← get).btrue)

/-- `e` lowered by `j`, unchecked: the memo's entry, else `instDummyN`. -/
def lowerRaw (j e : Nat) : M Nat := do
  match ← onHx (fun _ hx => (hx.lw[(e, j)]?, hx)) with
  | some x => pure x
  | none => do
    let x ← instDummyN j e
    onHx fun _ hx =>
      let m := hx.lw
      let hx := { hx with lw := {} }
      ((), { hx with lw := m.insert (e, j) x })
    pure x

/-- `e` lowered by `j` at cutoff `k`, unchecked: `lowerRaw` at cutoff 0, else the memo's entry or `instDummyAt`. -/
def lowerAtRaw (j k e : Nat) : M Nat := do
  let st ← get
  if ¬(e < st.s.size ∧ st.btrue < st.s.size) then return e
  match k with
  | 0 => lowerRaw j e
  | _ + 1 =>
  match ← onHx (fun _ hx => (hx.lwk[(e, j, k)]?, hx)) with
  | some x => pure x
  | none => do
    -- one walk (`instManyGo` under `k` binders); `j` one-variable passes took Init's foldlM_toList.aux._unary from
    -- 9.1 to 23.4 s (50,326 passes for 2,810 steps)
    let x ← instManyAt e (Array.replicate j (← get).btrue) k
    onHx fun _ hx =>
      let m := hx.lwk
      let hx := { hx with lwk := {} }
      ((), { hx with lwk := m.insert (e, j, k) x })
    pure x

/-- `co` with the types `As` pushed in order, the `d`-th lowered by `j` at cutoff `d` (unchecked). -/
def pushLowered (j : Nat) : Nat → Nat → List Nat → M Nat
  | co, _, [] => pure co
  | co, d, A :: As => do
    let A' ← lowerAtRaw j d A
    let st ← get
    if co < st.cx.size ∧ A' < st.s.size then pushLowered j (← push co A') (d + 1) As else pure co

/-- Route S's proposal (`Hx.gapGo`) for mask `m` in `c`: the gap's size `j`, the count `k` of entries below it, and
`c` without the gap, its `k` inner entries pushed again lowered. Unchecked. -/
def gapCtx (c m : Nat) : M (Option (Nat × Nat × Nat)) := do
  if let some r ← onHx (fun _ hx => (hx.gc[(c, m)]?, hx)) then return some r
  let cxs := (← get).cx
  match ← onHx fun s hx => Hx.gapGo cxs s c m hx with
  | none => pure none
  | some (j, k, base, As) => do
    let co ← pushLowered j base 0 As
    onHx fun _ hx =>
      let g := hx.gc
      let hx := { hx with gc := {} }
      ((), { hx with gc := g.insert (c, m) (j, k, co) })
    pure (some (j, k, co))

/-- The heuristics' proposal for moving a question about `t` and `s` in `c` out of `j` binders at depth `k` that
neither mentions: the innermost unused binders (`k = 0`), else, when the innermost variable is used, the innermost
run of entries outside the closure of their variables (lean4lean keys a question by the fvars it holds, so
binders it does not reach never split its cache entry). The amount, cutoff, context and both terms lowered, all unchecked. -/
def lowerPairRaw (c t s : Nat) : M (Option (Nat × Nat × Nat × Nat × Nat)) := do
  if c = 0 then return none
  let m := (← lvMask t) ||| (← lvMask s)
  if m = 0 then return none
  let j := Hx.tz m
  if j ≠ 0 then
    let some co ← parentN j c | return none
    let t' ← lowerAtRaw j 0 t
    let s' ← lowerAtRaw j 0 s
    return some (j, 0, co, t', s')
  let st ← get
  if st.hx.s0 + lowGrowMax ≤ st.s.size ∧ lowNodesPerStep * st.steps < st.s.size - st.hx.s0 then return none
  let some (j, k, co) ← gapCtx c m | return none
  let t' ← lowerAtRaw j k t
  let s' ← lowerAtRaw j k s
  return some (j, k, co, t', s')

/-- Whether context `c` is `co` with `j` entries inserted `k` entries in, the `k` inner entries lifted: `parentN`
at depth 0, then entry by entry with `lift`. -/
def lowCxAt (j : Nat) : Nat → Nat → Nat → M Bool
  | 0, c, co => return (← parentN j c) == some co
  | k + 1, c, co => do
    let st ← get
    match st.cx[c]?, st.cx[co]? with
    | some (A, p), some (A', p') =>
      if c ≠ 0 ∧ co ≠ 0 ∧ p < c ∧ p' < co ∧ A' < st.s.size then
        if (← lift j A' k) = A then lowCxAt j k p p' else return false
      else return false
    | _, _ => return false

/-- `lowerPairRaw`'s proposal with each fact recomputed: the context relation (`lowCxAt`) and the terms, the lowered
ones lifted (`lift`). Soundness reads only these checks. -/
def lowerPair (c t s : Nat) : M (Option (Nat × Nat × Nat × Nat × Nat)) := do
  let some (j, k, co, t', s') ← lowerPairRaw c t s | return none
  let st ← get
  if ¬(t' < st.s.size ∧ s' < st.s.size ∧ co < st.cx.size) then return none
  if (← lift j t' k) ≠ t then return none
  if (← lift j s' k) ≠ s then return none
  unless ← lowCxAt j k c co do return none
  return some (j, k, co, t', s')

/-- The type of a leaf (`bvar`, `sort`, `const`), `none` for any other node. `infer` and `check` share it: a leaf's
type needs no recursion, and its soundness needs only the levels well formed (`check`'s premise). -/
def leafTy (cx : Cx) (c e : Nat) : M (Option Nat) := do
  match ← node e with
  | .bvar i => return some (← bvarTy c i)
  | .sort l => return some (← intern (.sort l.succ))
  | .const nm ls => match cx.cty nm with
    | some (uv, ty) => if uv == ls.length then return some (← instLC ls ty) else throw s!"levels of {nm}"
    | none => throw s!"unknown constant {nm}"
  | _ => return none

mutual
def whnfCore (cx : Cx) : Nat → Nat → Nat → M Nat
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    let c ← ctxFor c e
    let .app .. ← node e | return e
    if (← litOf? e).isSome then return e
    if let some r := (← get).wc[(c, e)]? then return r
    if let some (j, k, co, e', _) ← lowerPair c e e then
      let r ← lift j (← whnfCore cx n co e') k
      modify fun st => let m := st.wc; let st := { st with wc := {} }; { st with wc := m.insert (c, e) r }
      return r
    tick cx
    let (h, args) ← spine e
    let r ← match ← node h with
      | .lam .. => whnfCore cx n c (← betaHead e)
      | .const nm ls => match ← reduceRec cx n c nm ls args with
        | some r => whnfCore cx n c r
        | none => pure e
      | _ => pure e
    modify fun st => let m := st.wc; let st := { st with wc := {} }; { st with wc := m.insert (c, e) r }
    return r

/-- The kernel's `inductive_reduce_rec`: K, the major's whnf, numerals to constructors, structure η of a
non-constructor major (not under a field selector), then ι by the rule's equation; the rule's left side must match
the application argument by argument (`L4L.reduceRec`). -/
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
    let mut major ← whnf cx n c major1
    if let some v ← (if cx.fams.contains .lit then litOf? major else pure none) then
      if v ≥ Soulgem.Spec.natUnaryBelow then
        -- the predecessor first: `(← get)` before `natB` kept the whole state alive across `natB`'s store write, so
        -- every literal major copied the store
        let pred ← natB (v - 1)
        major ← apps (← get).succ [pred]
    if !(← isCtor major) then
      if let some x ← toCtorWhenStructure cx n c sh ls args major then major := x
    let (h, margs) ← spine major
    let .const k _ ← node h | return none
    let some q := sh.rules.findIdx? (·.1 == k) | return none
    let (_, _, nf) := sh.rules[q]!
    -- the fields are the major's last `nf` arguments, as lean4lean's `inductiveReduceRec`: a nested auxiliary
    -- recursor's rule records its block's parameters (`Lean.Syntax.rec_1`: 0) while its major is another type's
    -- constructor (`Array.mk Syntax l`); the left side's comparison below checks the parameters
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
      -- the majors are paired at the constructor's spine, and a right side that is not its left side's id is checked
      -- first, so every compared pair is typed on both sides and `Lb`'s typing follows from `e0'`'s (the
      -- cycle needs no new table fact)
      let some (aL, mL) := ps.getLast? | return none
      let some (k, k', kps) ← argPairs aL mL | return none
      -- a structure recursor's major: its constructor's parameters are convertible to the recursor's by typing
      -- (`paramsSkip`), so their pairs are not compared
      let skip := paramsSkip cx (← get).s f k (ps.dropLast.map (·.1)) (kps.map (·.1)) (kps.map (·.2)) np
      let qs := ps.dropLast ++ (k, k') :: (if skip then kps.drop np else kps)
      -- an entry of `as` is an argument of `e0` or a field of the major, typed by their typing: only the terms the rule
      -- builds (the indices, the constructor) are checked (row 75260: 4.67M steps with every right side checked, 0.55M so)
      for (a, b) in qs do
        if a != b && !as.contains b then let _ ← check cx n c b
      unless ← defeqArgs cx n c qs do return none
    return some (← apps (← apps (← instLC ls rhs) as) rest)

/-- A K-like recursor's major premise as the constructor (proof irrelevance). -/
def toCtorWhenK (cx : Cx) : Nat → Nat → RecShape → Nat → M Nat
  | 0, _, _, _ => throw "depth"
  | n + 1, c, sh, major => do
    let [(k, np, 0)] := sh.rules | return major
    let some (.ctorInfo cv) := cx.env.find? k | return major
    let some (uk, tk) := cx.cty k | return major
    let T ← whnf cx n c (← infer cx n c major)
    let (h, targs) ← spine T
    let .const I lsI ← node h | return major
    if I != cv.induct then return major
    -- `intern` normalizes `k lsI`'s levels; a stored head's levels are normal already, and the proof reads that here
    if lsI.map lnorm != lsI then return major
    -- `major ≡ k ps` by proof irrelevance: `T` must be a proposition, and `k ps` is typed from `T = I ps …` when `k`'s
    -- first `np` Π domains are `I`'s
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

/-- Structure η of a major premise: `x ≡ S.mk ps (proj₁ x) …`. -/
def toCtorWhenStructure (cx : Cx) : Nat → Nat → RecShape → List VLevel → List Nat → Nat → M (Option Nat)
  | 0, _, _, _, _, _ => throw "depth"
  | n + 1, c, sh, ls, args, major => do
    let [(k, np, nf)] := sh.rules | return none
    if sh.ni != 0 then return none
    let some mi := args[sh.nPre - 1]? | return none
    if ← isSelector nf mi then return none
    if (cx.ds (etaKey k)).isNone then return none
    let some (.ctorInfo cv) := cx.env.find? k | return none
    let T ← whnf cx n c (← infer cx n c major)
    let (h, targs) ← spine T
    let .const I lsT ← node h | return none
    if I != cv.induct then return none
    -- the η instance is typed at `I ps`: a structure has no indices, so a major's type has exactly the
    -- parameters; anything else is refused
    if targs.length != cv.numParams then return none
    if ← isProp cx n c T then return none
    -- the constructor's levels and parameters from the major's type, as the kernel's `to_cnstr_when_structure`: a
    -- nested auxiliary recursor (`Lean.Syntax.rec_1`, major `Array Syntax`) has its block's parameters, not the
    -- structure's; `etaRule` checks its instance's left side is the major
    etaRule cx k T major

def whnf (cx : Cx) : Nat → Nat → Nat → M Nat
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    let c ← ctxFor c e
    match ← node e with
    | .bvar _ | .sort _ | .pi .. | .lam .. => return e
    | _ => pure ()
    if (← litOf? e).isSome then return e
    if let some r := (← get).wh[(c, e)]? then return r
    if let some (j, k, co, e', _) ← lowerPair c e e then
      let r ← lift j (← whnf cx n co e') k
      modify fun st => let m := st.wh; let st := { st with wh := {} }; { st with wh := m.insert (c, e) r }
      return r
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
    modify fun st => let m := st.wh; let st := { st with wh := {} }; { st with wh := m.insert (c, e) r }
    return r

/-- The kernel's `reduceNat`, for certified families (`certified_soundB`). -/
def reduceNat (cx : Cx) : Nat → Nat → Nat → M (Option Nat)
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    if (← litOf? e).isSome || !cx.fams.contains .lit then return none
    let st ← get
    let .app g y ← node e | return none
    if g = st.succ then
      if !cx.fams.contains .arith then return none
      match ← litOf? (← whnf cx n c y) with
      | some v => return some (← natB (v + 1))
      | none => return none
    let .app op x ← node g | return none
    let .const opn [] ← node op | return none
    let some q0 := NatStep.ofOpB? opn 0 0 | return none
    if !cx.fams.contains q0.fam then return none
    let some a ← litOf? (← whnf cx n c x) | return none
    let some b ← litOf? (← whnf cx n c y) | return none
    let some q := NatStep.ofOpB? opn a b | return none
    if !certified cx.fams q then return none
    return some (← ofV q.rhsB)

/-- The type of `e`, arguments unchecked (`inferOnly := true`). -/
def infer (cx : Cx) : Nat → Nat → Nat → M Nat
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    let c ← ctxFor c e
    if let some t ← leafTy cx c e then return t
    if let some r := (← get).inf[(c, e)]? then return r
    if let some (j, k, co, e', _) ← lowerPair c e e then
      let r ← lift j (← infer cx n co e') k
      modify fun st => let m := st.inf; let st := { st with inf := {} }; { st with inf := m.insert (c, e) r }
      return r
    tick cx
    let r ← match ← node e with
      | .app .. => do
        let (f, args) ← spine e
        -- the kernel's `infer_app`: `ty` is the body under the Π's walked so far, whose arguments `pend` (innermost
        -- first) are substituted in one pass when a non-Π body needs `whnf` or the arguments end; one `inst` per
        -- argument walked the whole type once per argument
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
      | .lam A b => intern (.pi A (← infer cx n (← push c A) b))
      | .pi A B => do
        let u ← sortOf cx n c A
        let v ← sortOf cx n (← push c A) B
        intern (.sort (.imax u v))
      | _ => throw "unreachable"
    modify fun st => let m := st.inf; let st := { st with inf := {} }; { st with inf := m.insert (c, e) r }
    return r

def sortOf (cx : Cx) : Nat → Nat → Nat → M VLevel
  | 0, _, _ => throw "depth"
  | n + 1, c, A => do
    match ← node (← whnf cx n c (← infer cx n c A)) with
    | .sort u => return u
    | _ => throw "type expected"

/-- The type of `e`, checked (`inferOnly := false`). -/
def check (cx : Cx) : Nat → Nat → Nat → M Nat
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    let c ← ctxFor c e
    if let some t ← leafTy cx c e then return t
    if let some r := (← get).chk[(c, e)]? then return r
    -- a type checked in the outer context, lifted, types the lift (`CheckQ` holds under every embedding), so
    -- a question met again under other binders is answered once in the context holding what it reads
    -- (the lowering is proposed by `lowerPair`)
    if let some (j, k, co, e', _) ← lowerPair c e e then
      let r ← lift j (← check cx n co e') k
      modify fun st => let m := st.chk; let st := { st with chk := {} }; { st with chk := m.insert (c, e) r }
      return r
    tick cx
    let r ← match ← checkProj cx n c e, ← node e with
      | some T, _ => pure T
      -- one argument per node, not lean4lean's spine: the translator checks each image node as it builds it, and a
      -- partial application's cached type makes that linear in the spine (a spine walk would be quadratic)
      | none, .app f a => do
        let fT ← check cx n c f
        let fT' ← match ← node fT with
          | .pi .. => pure fT
          | _ => whnf cx n c fT
        let .pi A B ← node fT' | throw s!"function expected: {← headName f}"
        let aT ← check cx n c a
        let cxA := if ← isEagerReduce a then { cx with eager := true } else cx
        -- lean4lean's order `isDefEq dType aType`: its `Bool.true` shortcut reads the second side
        unless ← defeq cxA n c A aT do throw s!"application type mismatch: {← headName f}; expected {← headName A}, got {← headName aT}"
        inst B a 0
      | none, .lam A b => do
        let _ ← checkSort cx n c A
        intern (.pi A (← check cx n (← push c A) b))
      | none, .pi A B => do
        let u ← checkSort cx n c A
        let v ← checkSort cx n (← push c A) B
        intern (.sort (.imax u v))
      | _, _ => throw "unreachable"
    modify fun st => let m := st.chk; let st := { st with chk := {} }; { st with chk := m.insert (c, e) r }
    return r

/-- A projection's image typed from its closed template (`CxOK.projs`): `e` is the β-instance
`betaExact fl (ps ++ [x])` of field `j`'s template `fl` at `e`'s levels (projEq's recognition), so its type is the
β-redex's: the template's inferred type, walked over `ps ++ [x]` with each argument checked against its domain as
check's application case does. The instance's motive and selector, whose bodies hold the parameters lifted under
binders, are not checked again. `none` when `e` is not such an instance, when its function part is checked
already (then the node costs one step), or when an
argument does not match its domain; `check` then checks `e` node by node. -/
def checkProj (cx : Cx) : Nat → Nat → Nat → M (Option Nat)
  | 0, _, _ => throw "depth"
  | n + 1, c, e => do
    let .app f _ ← node e | return none
    let cf ← ctxFor c f
    if (← get).chk.contains (cf, f) then return none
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
          -- `whnf` returns a Π as it is, without a step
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
    | .sort l => return levelEqB l .zero
    | _ => return false

def defeq (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let c ← ctxFor2 c t s
    if t = s then return true
    if (← get).eqv.contains (c, t, s) then return true
    if (← get).neg.contains (c, t, s) then return false
    -- the outer answer holds in every context the outer one embeds into, premises read there (`EqQ`), so
    -- the inner pair, its lift, needs no typing witness in the outer context
    if let some (_, _, c', t', s') ← lowerPair c t s then
      let r ← defeq cx n c' t' s'
      if r then modify fun st => let m := st.eqv; let st := { st with eqv := {} }; { st with eqv := m.insert (c, t, s) }
      return r
    tick cx
    let r ← defeqCore cx n c t s
    if r then modify fun st => let m := st.eqv; let st := { st with eqv := {} }; { st with eqv := m.insert (c, t, s) }
    else modify fun st => let m := st.neg; let st := { st with neg := {} }; { st with neg := m.insert (c, t, s) }
    return r

/-- `some r` when the pair is decided at once. -/
def quick (cx : Cx) : Nat → Nat → Nat → Nat → M (Option Bool)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    if t = s then return some true
    match ← node t, ← node s with
    | .lam A b, .lam A' b' =>
      unless A = A' || (← defeq cx n c A A') do return some false
      return some (← defeq cx n (← push c A) b b')
    | .pi A b, .pi A' b' =>
      unless A = A' || (← defeq cx n c A A') do return some false
      return some (← defeq cx n (← push c A) b b')
    | .sort u, .sort v => return some (levelEqU u v)
    | _, _ =>
      if (← litOf? t).isSome && (← litOf? s).isSome then return some false
      return none

def defeqCore (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    if let some r ← quick cx n c t s then return r
    if s = (← get).btrue then
      if cx.eager || (← rng t) = 0 then
        if (← whnf cx n c t) = s then return true
    let tn ← whnfCore cx n c t
    let sn ← whnfCore cx n c s
    if !(tn = t && sn = s) then
      if let some r ← quick cx n c tn sn then return r
    if let some r ← proofIrrel cx n c tn sn then return r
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

/-- Two proofs of one proposition. -/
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

/-- Two projections of one field (lean4lean's `proj` comparison): `t` and `s` are field `j`'s template
`λ ps x. S.rec ps M sel x` at the same levels, β-applied to their parameters and majors; then they are equal when the
majors are. The parameters are not compared: the majors' types `S ps` and `S ps'` are convertible (uniqueness of
typing), so former injectivity (`InjAt`, from `FormerInjK`) gives `ps ≡ ps'`, and the template's motive and minor follow by congruence. -/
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

/-- Both successors (or both zero): compare the predecessors. -/
def offset (cx : Cx) : Nat → Nat → Nat → Nat → M (Option Bool)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    if (← litOf? t) == some 0 && (← litOf? s) == some 0 then return some true
    match ← succOf? cx t, ← succOf? cx s with
    | some t', some s' => return some (← defeqCore cx n c t' s')
    | _, _ => return none

/-- lean4lean's `lazyDeltaReduction`: the result if decided, else both sides stuck. -/
def lazyDelta (cx : Cx) : Nat → Nat → Nat → Nat → M (Option Bool × Nat × Nat)
  | 0, _, _, _ => throw "depth"
  | n + 1, c, tn, sn => do
    tick cx
    if let some r ← offset cx n c tn sn then return (some r, tn, sn)
    if cx.eager || ((← rng tn) = 0 && (← rng sn) = 0) then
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
        if nt == ns && regular && !(← get).fail.contains (c, tn, sn) then
          -- the heads are read off the pairing itself, so the answer's soundness needs no fact about `isDelta`
          if let some (f, g, ps) ← argPairs tn sn then
            if let (.const a la, .const b lb) := (← node f, ← node g) then
              if a == b && levelsEq la lb && !ps.isEmpty then
                if ← defeqArgs cx n c ps then return (some true, tn, sn)
          modify fun st => let m := st.fail; let st := { st with fail := {} }; { st with fail := m.insert (c, tn, sn) }
        cont (← delta tn) (← delta sn)

/-- `t` a λ, `s` not: `t ≡ λ A. s↑ #0`. -/
def etaExp (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let .lam .. ← node t | return false
    if (← node s) matches .lam .. then return false
    let .pi A _ ← node (← whnf cx n c (← infer cx n c s)) | return false
    let ex ← intern (.lam A (← intern (.app (← lift 1 s 0) (← intern (.bvar 0)))))
    defeq cx n c t ex

/-- `s` a structure constructor application: `t ≡ S.mk ps (proj t)… ≡ s`. -/
def etaStruct (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let (h, args) ← spine s
    let .const k ls ← node h | return false
    let some (.ctorInfo cv) := cx.env.find? k | return false
    if args.length != cv.numParams + cv.numFields then return false
    if (cx.ds (etaKey k)).isNone then return false
    let sT ← infer cx n c s
    unless ← defeq cx n c (← infer cx n c t) sT do return false
    -- `t : T`, `T = I ps` the whnf of `s`'s type; every argument is compared, the parameters too (cheap when equal), so
    -- the rule's parameters need not be `s`'s
    let T ← whnf cx n c sT
    let some r ← etaRule cx k T t | return false
    let (rh, fs) ← spine r
    if fs.length != args.length then return false
    unless ← defeqArgs cx n c (fs.zip args) do return false
    defeq cx n c rh h

/-- Both of a type with one field-free constructor and no indices. -/
def unitLike (cx : Cx) : Nat → Nat → Nat → Nat → M Bool
  | 0, _, _, _ => throw "depth"
  | n + 1, c, t, s => do
    let T ← whnf cx n c (← infer cx n c t)
    let (h, targs) ← spine T
    let .const I lsI ← node h | return false
    let some (.inductInfo iv) := cx.env.find? I | return false
    let [k] := iv.ctors | return false
    if iv.numIndices != 0 then return false
    let some (.ctorInfo cv) := cx.env.find? k | return false
    if cv.numFields != 0 then return false
    if targs.length != cv.numParams then return false
    unless ← defeq cx n c T (← infer cx n c s) do return false
    let some rt ← etaRule cx k T t | return false
    let some rs ← etaRule cx k T s | return false
    return rt = rs
end

/-- The structural depth every top-level question gets (the step cap binds first). -/
def depth : Nat := 100000

/-- The kernel's check of a definition: its type is a type, its value's checked type is its type. -/
def checkValue (cx : Cx) (ty val : Nat) : M Unit := do
  let _ ← checkSort cx depth 0 ty
  let vT ← check cx depth 0 val
  unless ← defeq cx depth 0 vT ty do throw "value type mismatch"

end M
end Sgcheck.U
