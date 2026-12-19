module

public import Sgcheck.Search.Base
public import Sgcheck.Search.ShareS
public import Examples.Checker.CheckWFConv
public meta import Soulgem.SpecK.NatOps.NumFams
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Order.Factories
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Iterate
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.System.IO
import all Init.System.IOError
import all Init.System.ST
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Lean.Data.PersistentHashMap
import all Lean.Declaration
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-!
# Untrusted conversion search for the certified checker

`replayConv` supplies `Conv` for a kernel environment: its equations are `Gen.Eqns`'s
(the kernel's definitions and iota rules), and its search proposes certificates by head β,
ι and δ (`whnfC`) and a lazy comparison that tries congruence before unfolding (`defeqC`). Nothing here is trusted:
`checkEq` checks every certificate. The environment the certificates are checked in,
`replayVEnv`, is assembled here from kernel data (constant types, these equations), so the result
is derivability in that environment; `replayVEnv_eqns` is true by its definition. A search failure is written to
stderr (`recordMiss`, `replayConvDiag`).
-/

namespace Sgcheck.Search
open Lean Lean4Lean Soulgem.SpecK.NatOps

/-- A search step whose result is larger than this fails (recorded as `BIG`): structural
arithmetic on unary numerals (`Nat.pow` on `2`, `16`) otherwise grows terms past any memory cap.
Binary numerals with certified native steps replace it. -/
def maxStepSize : Nat := 100000

/-- Steps one comparison or head normalization may take before it fails (recorded as `BUDGET`):
a failing comparison otherwise re-explores the same unfoldings at every depth. -/
def stepBudget : Nat := 20000

/-! ## Search -/

def spine (e : VExpr) : VExpr × List VExpr := go e []
where go : VExpr → List VExpr → VExpr × List VExpr
  | .app f a, as => go f (a :: as)
  | e, as => (e, as)

def mkApps (f : VExpr) (as : List VExpr) : VExpr := as.foldl .app f

/-- `f a₁ … aₙ ≡ f' a₁ … aₙ` from `c : f ≡ f'`. -/
def congrHead (c : Cert) : Nat → Cert
  | 0 => c
  | n + 1 => .app (congrHead c n) .refl

/-- `x == y` by address: true only when they are the same object, so a `true` proves them equal. -/
private unsafe def samePtrImpl (x y : VExpr) : Bool := ptrAddrUnsafe x == ptrAddrUnsafe y
@[implemented_by samePtrImpl] private def samePtr (_ _ : VExpr) : Bool := false

/-- `mk a' b'`, or the node `e = mk a b` itself when both children came back as the same objects. A rebuild that
changes nothing keeps the input's object: closed subterms (unary numerals, constants applied to closed arguments)
stay shared across the substitution, so the checker's pointer fast paths (`decEqV`, the memos) still hit on them.
The budget is spent per node visited either way, so what the search refuses is unchanged. -/
@[inline] private def keep2 (e : VExpr) (mk : VExpr → VExpr → VExpr) (a b a' b' : VExpr) : VExpr :=
  if samePtr a a' && samePtr b b' then e else mk a' b'

/-- `VExpr.liftN n e k`, keeping every unchanged node's object (`keep2`). The library's `liftN`/`inst` rebuild their
input as a tree, copying a shared subterm once per occurrence (and `instVar` copies the argument at each one), so a
small term with sharing expands without bound when substituted into.
Callers count the node budget first (`liftCost`/`instCost`, `buildC`) and build only a substitution that fits. -/
@[no_expose] partial def liftK (n k : Nat) : VExpr → VExpr
  | e@(.bvar i) => let i' := liftVar n i k; if i' = i then e else .bvar i'
  | e@(.app f a) => keep2 e .app f a (liftK n k f) (liftK n k a)
  | e@(.lam A b) => keep2 e .lam A b (liftK n k A) (liftK n (k + 1) b)
  | e@(.forallE A b) => keep2 e .forallE A b (liftK n k A) (liftK n (k + 1) b)
  | e => e

/-- `VExpr.inst b e k`, keeping unchanged nodes (`liftN 0 e = e` is not copied); counted first, as `liftK`. -/
@[no_expose] partial def instK (e : VExpr) (k : Nat) : VExpr → VExpr
  | x@(.bvar i) => if i < k then x else if i = k then (if k = 0 then e else liftK k 0 e) else .bvar (i - 1)
  | x@(.app f a) => keep2 x .app f a (instK e k f) (instK e k a)
  | x@(.lam A b) => keep2 x .lam A b (instK e k A) (instK e (k + 1) b)
  | x@(.forallE A b) => keep2 x .forallE A b (instK e k A) (instK e (k + 1) b)
  | x => x

/-- `a ≡ c` from `a ≡ b` and `b ≡ c`, dropping reflexive links. -/
def chain (b : VExpr) (c₁ c₂ : Cert) : Cert :=
  if c₁ matches .refl then c₂ else if c₂ matches .refl then c₁ else .trans b c₁ c₂

/-- The answer memo's table: item name, then key hash, then the answered questions (FOLD_FAILMEMO / FOLD_EQMEMO). -/
abbrev MemoTbl := Std.HashMap String (Std.HashMap UInt64 (List (List VExpr × VExpr × VExpr × Cert)))

/-- The search's view of the environment. -/
structure Ctx where
  ds : Name → Option VDefEq
  ht : Name → Option Nat
  recs : Name → Option RecShape
  /-- A quick gate for proof irrelevance by head constant (`isProofHead`). -/
  proof : VExpr → Bool
  /-- Constant types, for the typed gate (`isProofS`). -/
  cty : Name → Option VConstant
  /-- A head constant whose applications are never proofs (`isNotProofHead`), so `isProofS` answers false without
  inferring the type's type. -/
  notProof : VExpr → Bool := fun _ => false
  /-- Expand a structure's local-variable major premise by eta as a last resort (CONJ-8). -/
  etaMajor : Bool := false
  /-- Structure eta as the comparison's last resort (stuck term against a constructor application). -/
  cmpEta : Bool := true
  /-- The kernel's `toCtorWhenStructure` as the comparison's last resort: a recursor stuck on a non-constructor
  major of a structure with no dependent field gets its major expanded by eta, then ι. -/
  majEta : Bool := false
  /-- `majEtaShape`'s expansion inside whnf too (`step`), as the kernel's
  `toCtorWhenStructure` does at every depth; the selector guard keeps projections from expanding their own major. -/
  whnfMaj : Bool := false
  /-- `majEtaShape` also admits a structure with dependent fields when its eta rule's
  right side has no type-computing motive (`hasSortMotive`), i.e. every dependent field is a proof. -/
  majDep : Bool := false
  /-- Memoize a recursor major's whnf per comparison, by context and term. -/
  whnfMemo : Bool := false
  /-- Lean's projection functions with their parameter counts: an application whose major reduces to
  the constructor is reduced in the comparison's whnfCore step, as the kernel reduces `Expr.proj`, instead of being left
  to lazy δ (`Expr.proj` is read as these applications). -/
  projFn : Name → Option Nat := fun _ => none
  /-- Typed proof irrelevance before congruence for two applications of the same
  constant whose result is motive-valued (`motiveResult`), the kernel's order. -/
  pirrFirst : Bool := false
  /-- Fail a comparison that re-enters a pair already on its own stack. -/
  cycleCut : Bool := false
  /-- Failure memo: a sub-comparison that failed without a context-dependent cause (`SS.taint`)
  fails at once when asked again in the same top-level comparison, as the kernel's `failed_before`. -/
  failMemo : Bool := false
  /-- Success memo: a sub-comparison that succeeded returns its certificate at once when asked again in the same
  top-level comparison (a certificate of a ≡ b in Γ holds whatever path found it; the kernel's equivalence manager). -/
  okMemo : Bool := false
  /-- Diagnostic (FOLD_OKCHECK): on each success-memo hit, also run the sub-comparison fresh on a saved state, restore
  the state, and print the fresh verdict (EQOKHITFRESH); the search's path is unchanged. -/
  okCheck : Bool := false
  /-- Diagnostic (FOLD_OKCHARGE=1|left|work): a success-memo hit is charged its recorded cost in steps and work
  (1), in steps only (left) or in work only (work), instead of one step. -/
  okCharge : String := ""
  /-- The step allowance of a native operation's argument reduction (`attemptWithin` in `step`); FOLD_NATALLOW sets it
  (diagnostic). -/
  natAllow : Nat := 1024
  /-- A top-level comparison runs the certificate search first (both memos off), and the memo search
  (`failMemo`/`okMemo` as set) only when that one misses. FOLD_OFF=o2 runs the memo search alone. -/
  o2 : Bool := false
  /-- FOLD_O2LOG: one O2FB line per second-pass search (item, |Γ|, families in force, outcome). -/
  o2Log : Bool := false
  /-- The comparisons in progress above this one (for `cycleCut`), by a shallow key of (|Γ|, a, b) (`cycleKey`);
  persistent and passed down by value, so siblings never see each other's entries. -/
  seen : Lean.PersistentHashMap UInt64 (List (List VExpr × VExpr × VExpr)) := {}
  /-- The context the current comparison's `eqc` works in (set by `defeqC`, `whnfTop`, the inference closure);
  the key of the whnf memo. -/
  gam : List VExpr := []
  /-- Diagnostic: print each comparison-time eta expansion the search takes (FOLD_ETATRACE). -/
  etaTrace : Bool := false
  /-- Diagnostic: print each dead end the search reaches, with its head constants (FOLD_DEADTRACE). -/
  deadTrace : Bool := false
  /-- Diagnostic: print each δ and ι step of `step` with the budget left (FOLD_STEPTRACE, per item). -/
  stepTrace : Bool := false
  /-- K-like reduction: a K recursor's non-constructor major premise is its constructor, by proof
  irrelevance (the kernel's `toCtorWhenK`; certified per use as `pirr` then iota). -/
  kRed : Bool := false
  /-- Native-step families the checker has certified: the search proposes no other native step
  (a refused certificate fails the whole comparison). -/
  fams : List NumFam := []
  /-- The search step budget for this comparison (`stepBudget` by default; FOLD_BOOST raises it per item). -/
  sb : Nat := stepBudget
  /-- (FOLD_BACKOFF) this question is being asked again with the back-off on, after the default passes
  failed it (ctxConv's eq). -/
  backOffOn : Bool := false
  /-- The item this search serves, for FOLD_BIGTRACE lines. -/
  item : String := ""
  /-- The answer memo's table, made at run time by the fold (Gen/Fold.lean), not an `initialize` ref: an update behind
  a global ref copied the table on every add. `none`: the global `failMemoRef`. -/
  memoRef : Option (IO.Ref MemoTbl) := none
  /-- S (shared substitution) for this item only (FOLD_SHARE lists it); FOLD_SHAREINST=1 turns S on for all. -/
  shareS : Bool := false
  /-- FOLD_MEMOLIST: the answer memo serves this item. True by default; with FOLD_MEMOLIST=<file> only the
  listed items have it, every other item runs exactly as with the memo off (`ctxConv`'s `eq`). -/
  memoOk : Bool := true
  /-- The multiplier of each comparison's node allowance `allocMax` (FOLD_ABOOST lists the
  item); 1 by default, so the default path is unchanged. -/
  ab : Nat := 1
  /-- A constructor of an inductive whose sort is never `Prop` (`replayCtx`): two such constructors that differ
  decide a closed comparison (no proof irrelevance applies). For FOLD_CVAL. -/
  ctorData : Name → Bool := fun _ => false
  /-- An inductive type former's arity (parameters + indices). A full application is a type: never a proof, never
  eta-expanded, and two distinct formers are never equal. For FOLD_CVALB. -/
  typeFormer : Name → Option Nat := fun _ => none

/-- Total steps one comparison may take, refunds included (0: unbounded). `attemptWithin` refunds a failed
speculative try, so the step budget alone does not bound work: nested refunded failures multiply. -/
def workCap : Nat := 5000000

/-- Per-item search work: the steps (`SS.work`) of all of an item's `eq` comparisons, by item name.
`workCap` bounds one comparison; an item makes many. Untrusted: past the bound the search returns no certificate,
which the checker refuses. -/
initialize itemWorkRef : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}

/-- FOLD_ITEMWORK=N: an item whose comparisons together pass N steps gets no more certificates (N = 0: tally only,
no bound). Unset: no tally. -/
def itemWorkCap : Option Nat := unsafe ((unsafeIO (IO.getEnv "FOLD_ITEMWORK")).toOption.join.bind (·.toNat?))

/-- Add `w` steps to `item`'s tally; returns `c` so the call is kept wherever its result is used. -/
@[never_extract, noinline] def itemWorkAdd (item : String) (w : Nat) (c : Cert) : Cert :=
  unsafe (unsafeBaseIO do itemWorkRef.modify fun m => m.insert item (m.getD item 0 + w); return c)

/-- Whether `item`'s tally has passed the bound (never, without FOLD_ITEMWORK=N for N > 0). `A` only ties the call
to the comparison, so it is evaluated per call. -/
@[never_extract, noinline] def itemWorkOver (item : String) (A : VExpr) : Bool :=
  match itemWorkCap with
  | some n => n != 0 && unsafe (unsafeBaseIO do
      let _ := A
      return (← itemWorkRef.get).getD item 0 > n)
  | none => false

/-- FOLD_TICKSITE (diagnostic): per item, where its `eq` comparisons spent their steps. -/
def tickSiteOn : Bool := unsafe ((unsafeIO (IO.getEnv "FOLD_TICKSITE")).toOption.join).isSome

/-- The slots of `SS.sites`. Slots 0-3 are where steps were spent and sum to `SS.work` exactly: `defeqC` entry, head
`step`, proof-gate `inferS`, and the F' success charge (FOLD_OKCHARGE). Slots 4-7 classify head steps by the branch
taken (β, native Nat, ι, δ); a step that fails or dead-ends counts in slot 1 only. -/
def tickSiteNames : List String := ["defeq", "step", "infer", "charge", "beta", "nat", "iota", "delta"]

/-- The empty tally: eight zeros when FOLD_TICKSITE is set, else no slots, so the search carries nothing extra. -/
def tickSiteZero : Array Nat := if tickSiteOn then Array.replicate tickSiteNames.length 0 else #[]

/-- Add `n` to slot `i` (no-op with FOLD_TICKSITE unset). -/
def tickSiteBump (a : Array Nat) (i n : Nat) : Array Nat := if tickSiteOn then a.modify i (· + n) else a

/-- Slotwise sum of two tallies. -/
def tickSiteSum (a b : Array Nat) : Array Nat := Id.run do
  let mut r := a
  for i in [0:b.size] do r := r.modify i (· + b[i]!)
  return r

/-- Per-item tallies of slots, as `itemWorkRef`. -/
initialize tickSiteRef : IO.Ref (Std.HashMap String (Array Nat)) ← IO.mkRef {}

/-- Add tally `a` to `item`'s; returns `c` so the call is kept wherever its result is used. -/
@[never_extract, noinline] def tickSiteAdd (item : String) (a : Array Nat) (c : Cert) : Cert :=
  unsafe (unsafeBaseIO do
    tickSiteRef.modify fun m => m.insert item (tickSiteSum (m.getD item tickSiteZero) a); return c)

/-- Nodes one comparison's bounded lifts and insts may build in total, failures included (a failed build is
charged its whole allowance). Each build is capped at `maxStepSize`; this bounds their total. FOLD_ABOOST raises it
per item (`Ctx.ab`, `SS.allocCap`). -/
def allocMax : Nat := 50000000

/-- The search state of one comparison: the steps left in its budget, the steps taken (never refunded), the
numerals found so far for closed terms (`argNum`), kept across failed attempts so a refunded failure's finished
sub-results are not recomputed, and the nodes its bounded lifts and insts have built (never refunded; `allocCap`). -/
structure SS where
  left : Nat
  /-- The comparison's node allowance: `allocMax`, times the item's FOLD_ABOOST multiplier (`Ctx.ss0`). -/
  allocCap : Nat := allocMax
  /-- The largest single step (`bounded`, `buildS`): `maxStepSize`, raised only inside the AC evaluator (FOLD_ACEVAL). -/
  stepMax : Nat := maxStepSize
  /-- The largest single instantiation (`instS`): `maxStepSize` times the item's ABOOST multiplier (`Ctx.ss0`); unlike `stepMax`
      the AC evaluator does not raise it (with FOLD_ACEVAL the 639b0527 change had let `instS` read the 20x). -/
  instMax : Nat := maxStepSize
  work : Nat := 0
  nums : Std.HashMap VExpr (Nat × VExpr × Cert) := {}
  built : Nat := 0
  /-- The comparison's major-premise expansions (`Ctx.majEta`) that succeeded, by context and term: one expansion
  per (recursor, major) and context in a comparison. A failure is not kept (it may be an `attemptWithin` allowance). -/
  majEta : Std.HashMap (List VExpr × VExpr) (VExpr × Cert) := {}
  /-- B: whnf results of recursor majors (`Ctx.whnfMemo`), by context and term; kept only when the whnf ran with
  budget left (not cut short by an exhausted allowance or the work cap). -/
  whnfs : Std.HashMap (List VExpr × VExpr) (VExpr × Option Cert) := {}
  /-- The back-off probe's answers, by context and term. -/
  stuck : Std.HashMap (List VExpr × VExpr) Bool := {}
  /-- F: failures whose cause depends on where they were asked: an exhausted budget, allowance or work cap (`tick`),
  comparison fuel, a cycle cut (ancestors), an alloc allowance (`buildS`). A sub-comparison that fails with `taint`
  unchanged failed for reasons in (Γ, a, b) alone, and is remembered in `fails`. -/
  taint : Nat := 0
  /-- F: the untainted failures, by the cycle cut's shallow key; exact (Γ, a, b) in the bucket. -/
  fails : Std.HashMap UInt64 (List (List VExpr × VExpr × VExpr)) := {}
  /-- F': the successes, by the same key, with their certificates and the steps each charged to `left` (FOLD_OKCHARGE). -/
  oks : Std.HashMap UInt64 (List (List VExpr × VExpr × VExpr × Cert × Nat)) := {}
  /-- FOLD_TICKSITE: the comparison's steps by slot (`tickSiteNames`); restored with `work` wherever state is. -/
  sites : Array Nat := tickSiteZero
  /-- S on for this comparison (`Ctx.shareS`, or FOLD_SHAREINST for every item). -/
  shareS : Bool := false

/-- A fresh comparison state on budget `b` for the item `cx` serves. -/
def Ctx.ss0 (cx : Ctx) (b : Nat) : SS :=
  { left := b, allocCap := allocMax * cx.ab, stepMax := maxStepSize * cx.ab, instMax := maxStepSize * cx.ab, shareS := cx.shareS || shareInst }

/-- The search monad: failure, and the comparison's state. -/
abbrev SM := OptionT (StateM SS)

/-- FOLD_BIGTRACE (diagnostic): `bounded` reports the size and sharing of a term it refuses. -/
def bigTrace : Bool := unsafe ((unsafeIO (IO.getEnv "FOLD_BIGTRACE")).toOption.join).isSome
/-- FOLD_CYCLEDEPTH=N: depth of the cycle cut's key hash (default 3; collisions settle by exact equality). -/
def cycleDepth : Nat := unsafe ((unsafeIO (IO.getEnv "FOLD_CYCLEDEPTH")).toOption.join.bind (·.toNat?)).getD 3

/-- Back-off, on by default; FOLD_BACKOFF=0 turns it off. A question every default pass fails is asked once more
with the back-off on: in lazy δ, when the higher side unfolds to a matcher whose major does not reach a constructor
within `backOffSteps`, the lower side is tried first. Int64.zero_div: lazy δ unfolds BitVec.sdiv (height 14), whose
matcher whnfs `msb x` through Nat.shiftRight's below tables, while Int64.toBitVec (0 / x) (height 1) reaches the same
sdiv by δ and projection. -/
def backOff : Bool := unsafe ((unsafeIO (IO.getEnv "FOLD_BACKOFF")).toOption.join) != some "0"

/-- FOLD_BACKOFFLOG=1 (diagnostic): one BOQ line per back-off pass, with its outcome and the steps it used. -/
def backOffLog : Bool := unsafe ((unsafeIO (IO.getEnv "FOLD_BACKOFFLOG")).toOption.join).isSome

/-- Steps the back-off probe and a back-off try may use: a tenth of `stepBudget`, so a failed try (refunded by
`attemptWithin`) costs at most 10% of a comparison's default budget. -/
def backOffSteps : Nat := stepBudget / 10

/-- Steps one back-off pass may use (FOLD_BACKOFFCAP overrides). -/
def backOffCap : Nat :=
  unsafe ((unsafeIO (IO.getEnv "FOLD_BACKOFFCAP")).toOption.join.bind (·.toNat?)).getD 19000

/-- A matcher, `casesOn` or recursor application: the heads whose major a whnf must bring to a constructor. -/
def matcherHead (e : VExpr) : Bool :=
  match spine e with
  | (.const (.str _ s) _, _) => s.startsWith "match_" || s == "casesOn" || s == "rec"
  | _ => false

/-- FOLD_ACEVAL=1: a comparison of `Bool.true`/`Bool.false` with a
`BEq.beq`/`List.beq` application (an `ac_rfl` certificate's `List.beq (AC.norm ctx a) (AC.norm ctx b) = true`) is
decided by evaluating the application to weak head normal form (whnfC: β, native, ι with memoized majors, δ), on its
own budget and with a larger step size, instead of by the lazy comparison. The certificate is whnfC's δ/ι/β chain. -/
initialize acEval : Bool ← envSwitch "FOLD_ACEVAL"

/-- FOLD_ACEVALLOG=1 (diagnostic): one ACEVAL line per evaluation (outcome, steps used, nodes built). -/
initialize acEvalLog : Bool ← envSwitch "FOLD_ACEVALLOG"

/-- Steps an evaluation may use on top of the comparison's: 10 x stepBudget; the evaluator's memoized majors avoid
re-building past `allocMax`. -/
def acEvalSteps : Nat := stepBudget * 10

/-- The evaluator's largest single step: 20 x maxStepSize. r_trans's one refused β step needs 142,414 nodes
(P-S); allocMax still bounds the comparison's total. -/
def acEvalStepMax : Nat := maxStepSize * 20

/-- FOLD_CVAL=1: a closed computation compared with a closed application
of a data constructor (a literal list in omega's soundness steps) is evaluated to head normal form first, as the
kernel's whnf precedes its congruence, and then compared by congruence; a different data constructor decides the
pair. -/
initialize cval : Bool ← envSwitch "FOLD_CVAL"

/-- FOLD_CVALB=1 with FOLD_CVAL=1: the FOLD_CVAL rule also for a full
application of an inductive type former, a closed type. Full applications only: a partial one is a function, and eta
can equate it with a lambda. -/
initialize cvalB : Bool ← envSwitch "FOLD_CVALB"

/-- The heads the evaluator applies to. -/
def acEvalHead (e : VExpr) : Bool :=
  match spine e with
  | (.const c _, _) => c == ``BEq.beq || c == ``List.beq
  | _ => false

/-- FOLD_EQTERMS=N (diagnostic, with FOLD_STEPTRACE): an EQNO line also shows both terms, N characters each. -/
def eqTerms : Nat := unsafe ((unsafeIO (IO.getEnv "FOLD_EQTERMS")).toOption.join.bind (·.toNat?)).getD 0

/-- A plain rendering of a term (diagnostic). -/
def showVt : VExpr → String
  | .bvar i => s!"#{i}" | .sort _ => "Sort" | .const n _ => n.toString
  | .app f a => s!"({showVt f} {showVt a})" | .lam A b => s!"(λ {showVt A}. {showVt b})"
  | .forallE A b => s!"(Π {showVt A}. {showVt b})"

/-- FOLD_DEFEQFUEL=N: the comparison depth (default 4096). -/
def defeqFuel : Nat := unsafe ((unsafeIO (IO.getEnv "FOLD_DEFEQFUEL")).toOption.join.bind (·.toNat?)).getD 4096

/-- FOLD_PIRRFIRST=1: typed proof irrelevance before congruence on every pair, not only at
motive-valued heads (diagnostic). -/
def pirrFirstAll : Bool := unsafe ((unsafeIO (IO.getEnv "FOLD_PIRRFIRST")).toOption.join).isSome

/-- Whether a constant of type `ty` has a motive-valued result: after its Π
telescope the body's head is a bound variable applied to at least one argument, and that variable's binder type
ends in `Sort l` with `l` not a successor, so the result can be a proposition at an instance (recursors, Eq.ndrec). -/
def motiveResult (ty : VExpr) : Bool :=
  go ty []
where
  go : VExpr → List VExpr → Bool
  | .forallE A B, bs => go B (A :: bs)
  | e, bs =>
    match spine e with
    | (.bvar i, _ :: _) =>
      match bs[i]? with
      | some A => match codom A with | .sort (.succ _) => false | .sort _ => true | _ => false
      | none => false
    | _ => false
  codom : VExpr → VExpr
  | .forallE _ B => codom B
  | e => e

/-- FOLD_DAGSTEP (default off): `bounded` measures a large step by its distinct subterms. -/
def dagStep : Bool := unsafe ((unsafeIO (IO.getEnv "FOLD_DAGSTEP")).toOption.join).isSome

/-- Spend one step of the budget, at slot `site` of `tickSiteNames`. -/
def tick (site : Nat) : SM Unit := do
  let s ← get
  if s.left = 0 || (workCap != 0 && s.work ≥ workCap) then set { s with taint := s.taint + 1 }; failure
  else set { s with left := s.left - 1, work := s.work + 1, sites := tickSiteBump s.sites site 1 }

/-- FOLD_TICKSITE: count the branch a head step took (slots 4-7). -/
def markStep (slot : Nat) : SM Unit :=
  if tickSiteOn then modify fun s => { s with sites := tickSiteBump s.sites slot 1 } else pure ()

/-- Distinct subterms of `e` (structural), visiting each distinct subterm once; at most `cap` (diagnostic). -/
partial def dagSize (cap : Nat) (e : VExpr) : Nat :=
  let rec go (e : VExpr) (seen : Std.HashSet VExpr) : Std.HashSet VExpr :=
    if seen.size ≥ cap || seen.contains e then seen else
    let seen := seen.insert e
    match e with
    | .app f a | .lam f a | .forallE f a => go a (go f seen)
    | _ => seen
  (go e {}).size

/-- Tree size of `e`, counting at most `cap` nodes (diagnostic). -/
def treeSize (cap : Nat) (e : VExpr) : Nat := cap + 1 - sizeOver.go e (cap + 1)

/-- `r`, unless its term is larger than `maxStepSize`. FOLD_BIGTRACE=1 prints the term's tree size (to 10⁸) and its
distinct subterms (to 10⁶): a small count under a large tree is sharing that a tree walk loses. -/
def bounded (r : VExpr × Cert) (item : String := "") : SM (VExpr × Cert) := do
  if sizeOver (← get).stepMax r.1 then
    -- FOLD_DAGSTEP=1 lets a step through when its distinct subterms fit
    if (dagStep || (← get).shareS) && dagSize (maxStepSize + 1) r.1 ≤ maxStepSize then pure r else
    if bigTrace then
      dbgTrace s!"BIG tree {treeSize 100000000 r.1} dag {dagSize 1000000 r.1} item {item}" fun _ => failure
    else dbgTrace "BIG" fun _ => failure
  else pure r

/-- `some` of the result, or `none` on failure (the budget spent stays spent). -/
def attempt {α} (x : SM α) : SM (Option α) := (some <$> x) <|> pure none

/-- `attempt` on an allowance of at most `k` steps: a success is charged the steps it used, a failure
nothing. A speculative try (reducing a native operation's arguments to numerals) cannot exhaust the
comparison's budget, however often it fails, and
`k` bounds only the work a failure wastes, so arguments of `UIntN.size` scale still reduce. -/
def attemptWithin {α} (k : Nat) (x : SM α) : SM (Option α) := do
  let s ← get; let n := s.left; let k := min k n
  set { s with left := k }; let r ← attempt x; let s' ← get
  set { s' with left := if r.isSome then n - (k - s'.left) else n }; pure r

/-- A bounded build on the comparison's allowance: at most `maxStepSize` nodes and what is left of `allocMax`.
`cost cap` is the node budget the build spends, counted to just past `cap` without building (`instCost`,
`liftCost`); the term is built only when it fits. Counting first avoids the `Option (_ × Nat)` that a build in
`StateT Nat Option` allocates per node visited; the answers and `built` are the same. -/
@[inline] def buildC (cost : Nat → Nat) (mk : Unit → VExpr) : SM VExpr := do
  let s ← get
  let k := min s.stepMax (s.allocCap - s.built)
  let c := cost k
  if c ≤ k then
    set { s with built := s.built + c }
    pure (mk ())
  else
    set { s with built := s.built + k, taint := s.taint + 1 }
    failure

/-- The node budget of `instK e k b`: one per `bvar`/`app`/`lam`/`forallE` visited, and `liftCost e` (`le`, forced
only at the first occurrence under a binder) at each occurrence of the substituted variable under a binder; counted
without building, to just past `cap`. -/
partial def instCost (cap : Nat) (le : Thunk Nat) : Nat → VExpr → Nat → Nat
  | k, b, acc => if acc > cap then acc else match b with
    | .bvar i => acc + 1 + (if i = k && k ≠ 0 then le.get else 0)
    | .app f x => instCost cap le k x (instCost cap le k f (acc + 1))
    | .lam A x | .forallE A x => instCost cap le (k + 1) x (instCost cap le k A (acc + 1))
    | _ => acc

/-- The node budget of `liftK n k e` (one per `bvar`/`app`/`lam`/`forallE`), to just past `cap`. -/
partial def liftCost (cap : Nat) : VExpr → Nat → Nat
  | e, acc => if acc > cap then acc else match e with
    | .app f x | .lam f x | .forallE f x => liftCost cap x (liftCost cap f (acc + 1))
    | .bvar _ => acc + 1
    | _ => acc

/-- Cap of the BIGINST size trace: 10⁸ nodes, ~1 s of counting per line. -/
def traceCap : Nat := 100000000

/-- `b.inst a` and `e.liftN n k` on the comparison's allowance. With S (FOLD_SHAREINST=1) a substitution over the
plain walk's allowance goes to the memoized `instP` on what is left of `allocMax`, and its result passes when its
distinct subterms fit `maxStepSize`. -/
def instS (b a : VExpr) (item : String := "") : SM VExpr := do
  if (← get).shareS then
    let s ← get
    let k := min s.instMax (s.allocCap - s.built)
    let c := instCost k (Thunk.mk fun _ => liftCost k a 0) 0 b 0
    if c ≤ k then
      set { s with built := s.built + c }
      pure (instK a 0 b)
    else
      let cap := s.allocCap - (s.built + k)
      match instP cap b a with
      | some (r, used) =>
        set { s with built := s.built + k + used }
        let d := dagSize (s.instMax + 1) r
        let ok := d ≤ s.instMax
        if bigTrace then dbgTrace s!"SHAREP {if ok then "ok" else "big"} misses {used} dag {d} item {item}" fun _ => pure ()
        if ok then pure r else failure
      | none =>
        if bigTrace then dbgTrace s!"SHAREP cap misses {cap} item {item}" fun _ => pure ()
        set { s with built := s.allocCap }; failure
  else buildC (fun k => instCost k (Thunk.mk fun _ => liftCost k a 0) 0 b 0) fun _ => instK a 0 b
def liftS (n k : Nat) (e : VExpr) : SM VExpr := buildC (fun k => liftCost k e 0) fun _ => liftK n k e

/-- One head β step, or `none` when there is no redex or the substitution is over the allowance. -/
def betaStep (e : VExpr) (item : String := "") : SM (Option (VExpr × Cert)) :=
  match spine e with
  | (.lam _ b, a :: rest) => do
    let s ← get
    match ← attempt (instS b a item) with
    | some r => pure (some (mkApps r rest, congrHead (.beta .refl .refl) rest.length))
    | none =>
      if bigTrace then
        -- P-S: which limit refused it: the step's maxStepSize or the comparison's allocMax, and the budget it needed
        let room := s.allocCap - s.built
        let need := instCost traceCap (Thunk.mk fun _ => liftCost traceCap a 0) 0 b 0
        let bound := if s.instMax ≤ room then "step" else "alloc"
        let needS := if need > traceCap then ">1e8" else toString need
        dbgTrace s!"BIGINST item {item} k {min s.instMax room} built {s.built} bound {bound} need {needS}"
          fun _ => pure none
      else dbgTrace "BIGINST" fun _ => pure none
  | _ => pure none

/-- `n` head β steps with the chained certificate. -/
def betaN (item : String := "") : Nat → VExpr → SM (VExpr × Cert)
  | 0, e => pure (e, .refl)
  | n + 1, e => do
    match ← betaStep e item with
    | none => pure (e, .refl)
    | some (e', c) =>
      let (e'', c') ← betaN item n e'
      pure (e'', if c' matches .refl then c else .trans e' c c')

/-- Run a search with a fresh budget; the second component is the budget left. -/
def runS {α} (x : SM α) (s0 : SS) : Option α × Nat :=
  let (r, s) := x.run.run s0; (r, s.left)

/-- The value of `e` if it is a numeral in the checker's canonical form (`num`). The
checker compares against `num` itself, so this only guides the search. -/
def numOf? (e : VExpr) : Option Nat :=
  (go e).bind fun n => if num n == e then some n else none
where
  go : VExpr → Option Nat
    | .const ``Nat.zero [] => some 0
    | .app (.const ``Nat.succ []) x => (go x).map (· + 1)
    | .app (.app (.const ``Nat.add []) (.app (.app (.const ``Nat.mul []) _) x)) b => do
      pure (2 * (← go x) + (← go b))
    | _ => none

/-- A numeral in binary form (`≥ 256`): a value, never unfolded. -/
def binNum? (e : VExpr) : Option Nat :=
  match e with
  | .app (.app (.const ``Nat.add []) (.app (.app (.const ``Nat.mul []) _) _)) _ => numOf? e
  | _ => none

/-- `num n ≡ succ (num (n - 1))`, the kernel's literal-to-constructor step. -/
def peel (n : Nat) : VExpr × Cert := (natSucc (num (n - 1)), .nat (.succ (n - 1)))

/-- `p : Acc r x` as `Acc.intro x (λ y h. Acc.inv p h)`, equal to it by proof irrelevance, so
`Acc.rec` reduces on any proof: well-founded recursion unfolds without unfolding a theorem. -/
def accIntro (u : VLevel) (args : List VExpr) (p : VExpr) : VExpr :=
  let α := args[0]!; let r := args[1]!; let x := args[4]!
  let l2 (e : VExpr) := e.lift.lift
  mkApps (.const ``Acc.intro [u]) [α, r, x, .lam α (.lam (mkApps r.lift [.bvar 0, x.lift])
    (mkApps (.const ``Acc.inv [u]) [l2 α, l2 r, l2 x, .bvar 1, l2 p, .bvar 0]))]

/-- `e` contains a type-computing motive `λ z, Sort u`: in a structure-eta rule's right side, the projection of a
field whose type depends on an earlier field (CONJ-8's form (b)). -/
def hasSortMotive : VExpr → Bool
  | .lam _ (.sort _) => true
  | .app f a => hasSortMotive f || hasSortMotive a
  | .lam A e | .forallE A e => hasSortMotive A || hasSortMotive e
  | _ => false

/-- A search dead end: fails, and names it when FOLD_DEADTRACE is on. -/
def deadEnd {α : Type} (cx : Ctx) (why : String) : SM α :=
  if cx.deadTrace then dbgTrace s!"DEAD {why}" fun _ => failure else failure

/-- Every bound variable of `e` under `k` binders is bound. -/
def closed0 : VExpr → Nat → Bool
  | .bvar i, k => decide (i < k)
  | .sort _, _ | .const .., _ => true
  | .app f a, k => closed0 f k && closed0 a k
  | .lam A e, k | .forallE A e, k => closed0 A k && closed0 e (k + 1)

/-- `e` (under `k` binders) mentions one of the `j` variables just outside them: a bound variable `i`, `k ≤ i < k + j`. -/
def mentionsBelow : VExpr → Nat → Nat → Bool
  | .bvar i, k, j => decide (k ≤ i) && decide (i < k + j)
  | .app f a, k, j => mentionsBelow f k j || mentionsBelow a k j
  | .lam A e, k, j | .forallE A e, k, j => mentionsBelow A k j || mentionsBelow e (k + 1) j
  | _, _, _ => false

/-- A constructor type `Π ps fs, S ps` (`np` parameters, `nf` fields) none of whose field types mentions an earlier
field: a structure with no dependent field, whose projections type without eta (no CONJ-8 regress). -/
def nonDepCtor (ty : VExpr) (np nf : Nat) : Bool := go ty 0
where
  go : VExpr → Nat → Bool
    | .forallE A B, i =>
      if np + nf ≤ i then true
      else (decide (i < np) || !mentionsBelow A 0 (i - np)) && go B (i + 1)
    | _, i => decide (np + nf ≤ i)

/-- `m` is a field selector `λ x₀ … x_{nf-1}, xᵢ`: the minor premise of a projection (`projV`, `projC`). -/
def isSelector (nf : Nat) (m : VExpr) : Bool := go nf m
where
  go : Nat → VExpr → Bool
    | 0, .bvar j => decide (j < nf)
    | n + 1, .lam _ b => go n b
    | _, _ => false

/-- The level of the sort `e` ends in after `n` Π binders. -/
def sortAfter : Nat → VExpr → Option VLevel
  | 0, .sort l => some l
  | n + 1, .forallE _ B => sortAfter n B
  | _, _ => none

/-- The kernel's `toCtorWhenStructure` condition, for the comparison's major expansion (`Ctx.majEta`): `e` is a
recursor application of a structure (one constructor, no indices, an eta rule, so large and non-recursive) whose
fields are non-dependent, not `Prop`, and whose minor premise is not a field selector. The structure and its
parameters are the recursor's own (in a well-typed `S.rec ps M mi x`, `x : S ps`), so no inference is needed.
The selector test is the termination guard: the expansion's projections are recursor applications on the same
major, and expanding one again reproduces it. -/
def majEtaShape (cx : Ctx) (e : VExpr) : Bool := Id.run do
  let (.const rec ls, args) := spine e | return false
  let some sh := cx.recs rec | return false
  let [(c, np, nf)] := sh.rules | return false
  if sh.ni != 0 || args.length ≤ sh.nPre then return false
  let some df := cx.ds (etaKey c) | return false
  let some ci := cx.cty c | return false
  if !nonDepCtor ci.type np nf && !(cx.majDep && !hasSortMotive df.rhs) then return false
  let some mi := args[sh.nPre - 1]? | return false
  if isSelector nf mi then return false
  let some si := cx.cty c.getPrefix | return false
  match sortAfter np (si.type.instL (ls.drop (ls.length - df.uvars))) with
  | some l => !levelEqB l .zero
  | none => false

/-- Structure eta: `x ≡ S.mk ps (proj₁ x) …` by the rule cited under `etaKey S.mk`, when `mk` is
an application of `S.mk`; the expansion and its certificate. -/
def etaExpand (cx : Ctx) (mk x : VExpr) : SM (VExpr × Cert) := do
  let (.const k ls, args) := spine mk | failure
  let some df := cx.ds (etaKey k) | failure
  let rec arity : VExpr → Nat | .lam _ b => arity b + 1 | _ => 0
  let n := arity df.lhs - 1
  if df.uvars != ls.length || args.length < n then failure
  let as := args.take n ++ [x]
  let L := mkApps (df.lhs.instL ls) as
  let R := mkApps (df.rhs.instL ls) as
  let (Lb, cL) ← betaN cx.item as.length L
  let (Rb, cR) ← betaN cx.item as.length R
  if Lb != x then failure
  return (Rb, chain L (.symm cL) (chain R (congrHead (.delta (etaKey k) ls) as.length) cR))

/-- `f a₁ … aₙ ≡ f b₁ … bₙ` by congruence from certificates for the arguments. -/
def congrArgs (c : Cert) : List Cert → Cert
  | [] => c
  | x :: xs => congrArgs (.app c x) xs

def headKind (e : VExpr) : String :=
  match spine e with
  | (.const c _, args) => s!"{c}/{args.length}"
  | (.sort _, _) => "sort"
  | (.forallE .., _) => "pi"
  | (.lam .., _) => "lam"
  | (.bvar _, _) => "bvar"
  | _ => "other"

mutual
/-- One ι step at the head: the major premise to a constructor (by `whnfC`), then the closed
rule through δ and β. Parameters and indices that differ from the rule's go to `eqc`. With `acc`,
an `Acc.rec` reduces on any proof (`accIntro`). Head normalisation (`step`, so `whnfC`) passes
`true`: it follows only the head, so the unfolding stays under the minor premise's binder. The
comparison's `core` passes `false` and rewrites `Acc.rec` only when both sides are otherwise stuck,
because congruence would descend into the unfolded recursive calls without end. -/
partial def iotaStep (cx : Ctx) (eqc : VExpr → VExpr → SM Cert) (acc : Bool) (e : VExpr)
    (eta : Bool := false) (etaAny : Bool := false) :
    SM (VExpr × Cert) := do
  let (.const rec ls, args) := spine e | failure
  let some sh := cx.recs rec | failure
  let m := sh.nPre + sh.ni
  let some major := args[m]? | failure
  let (major', cM) ← match rec, ls with
    | ``Acc.rec, [_, u] =>
      if acc && !(spine major).1 matches .const ``Acc.intro _ then
        pure (accIntro u args major, some .pirr)
      else whnfC cx eqc 1000 major
    | _, _ => whnfMemo cx eqc major
  let (major', cM) := match binNum? major' with
    | some n =>
      let (m, c) := peel n
      (m, some (match cM with | some c₀ => Cert.trans major' c₀ c | none => c))
    | none => (major', cM)
  -- with `eta`, a structure's major premise that is not a constructor application is expanded
  -- (the kernel's `toCtorWhenStructure`); only as a last resort of a comparison and only for a
  -- local variable, since the expansion's projections are themselves recursor applications on
  -- the same major premise (inside whnf, or on compound majors, the search loops or explodes)
  let isCtor := match spine major' with
    | (.const k _, _) => sh.rules.any (·.1 == k)
    | _ => false
  -- the type-computing recursion of a dependent projection's motive (`projV`'s form (b),
  -- CONJ-8): a motive `λ z, Sort u`
  let typeRec (np : Nat) := args[np]? matches some (.lam _ (.sort _))
  -- `etaAny` (the comparison's `majEta`, gated by `majEtaShape`): any major shape and motive, as the kernel does
  let (major', cM) ← if isCtor || !eta || (!etaAny && !(major' matches .bvar _)) then pure (major', cM) else
    match sh.rules with
    | [(c, np, _)] => do
      unless etaAny || typeRec np do failure
      let some df := cx.ds (etaKey c) | failure
      let mk0 := mkApps (.const c (ls.drop (ls.length - df.uvars))) (args.take np)
      let (m2, c2) ← etaExpand cx mk0 major'
      pure (m2, some (match cM with | some c₀ => chain major' c₀ c2 | none => c2))
    | _ => failure
  let isCtor := match spine major' with
    | (.const k _, _) => sh.rules.any (·.1 == k)
    | _ => false
  let (major', cM) ← if isCtor || !sh.k || !cx.kRed then pure (major', cM) else
    match sh.rules with
    | [(c, np, 0)] => do
      let some ci := cx.cty c | failure
      let kc := mkApps (.const c (ls.drop (ls.length - ci.uvars))) (args.take np)
      pure (kc, some (match cM with | some c₀ => chain major' c₀ .pirr | none => .pirr))
    | _ => failure
  let (.const k _, margs) := spine major' | failure
  let some q := sh.rules.findIdx? (·.1 == k) | failure
  let (_, np, nf) := sh.rules[q]!
  if margs.length != np + nf then failure
  let iname := iotaName rec q
  let some df := cx.ds iname | failure
  if df.uvars != ls.length then failure
  let as := args.take sh.nPre ++ margs.drop np
  let rest := args.drop (m + 1)
  let e0' := mkApps (.const rec ls) (args.take m ++ [major'])
  let L := mkApps (df.lhs.instL ls) as
  let R := mkApps (df.rhs.instL ls) as
  let (Lb, cL) ← betaN cx.item as.length L
  let (Rb, cR) ← betaN cx.item as.length R
  let c0 := match cM with | some c => Cert.app .refl c | none => .refl
  let c1 ← if e0' = Lb then pure .refl else eqc e0' Lb
  let c3 := congrHead (.delta iname ls) as.length
  let c := chain e0' c0 (chain Lb c1 (chain L (.symm cL) (chain R c3 cR)))
  bounded (mkApps Rb rest, congrHead c rest.length) cx.item

/-- `z ≡ num k`: `z` reduced by the search to a canonical numeral. A successor is reduced under the
constructor, which whnf never does (`Nat.decLt n m` is `decLe (succ n) m`), then put back in `num`'s
form by the native succ step; anything else is reduced by whnf first. -/
partial def argNum (cx : Ctx) (eqc : VExpr → VExpr → SM Cert) (z : VExpr) : SM (Nat × VExpr × Cert) := do
  if let some k := numOf? z then
    if z == num k then return (k, z, .refl)
  -- a closed term's numeral does not depend on the context: reuse it (the checker re-checks every certificate)
  let closed := closed0 z 0
  if closed then
    if let some r := (← get).nums.get? z then return r
  let r ← argNum0 cx eqc z
  if closed then modify fun s => { s with nums := s.nums.insert z r }
  return r

partial def argNum0 (cx : Ctx) (eqc : VExpr → VExpr → SM Cert) (z : VExpr) : SM (Nat × VExpr × Cert) := do
  match z with
  | .app (.const ``Nat.succ []) z0 =>
    let (k0, z0', c0) ← argNum cx eqc z0
    -- succ z0 ≡ succ (num k0) ≡ num (k0 + 1); the last step is syntactic below 256
    let s0 := natSucc z0'
    let c1 : Cert := if s0 == num (k0 + 1) then .refl else .symm (.nat (.succ k0))
    let c := if c0 matches .refl then c1
      else if c1 matches .refl then .app .refl c0 else .trans s0 (.app .refl c0) c1
    return (k0 + 1, num (k0 + 1), c)
  | _ =>
    let (z', some c) ← whnfC cx eqc 64 z | failure
    let (k, z'', c2) ← argNum cx eqc z'
    return (k, z'', if c2 matches .refl then c else .trans z' c c2)

/-- One head step: β of the head redex, ι, or δ of the head constant. -/
partial def step (cx : Ctx) (eqc : VExpr → VExpr → SM Cert) (e : VExpr) : SM (VExpr × Cert) := do
  tick 1
  if (binNum? e).isSome then failure
  match ← betaStep e cx.item with
  | some r => do markStep 4; pure r
  | none =>
  -- native steps, as the kernel's reduce_nat: each argument is reduced to a numeral first; the
  -- operation's step and family come from the checker's one map (`NatStep.ofOp?`)
  if let (.const op [], [x, y]) := spine e then
    if let some q0 := NatStep.ofOp? op 0 0 then if certifiedN cx.fams q0 then
      let w0 := (← get).work
      let r ← attemptWithin cx.natAllow (do pure (← argNum cx eqc x, ← argNum cx eqc y))
      let w1 := (← get).work
      if r.isNone && w1 - w0 ≥ 20000 then
        dbgTrace s!"NATFAIL {op} work {w1 - w0} x {headKind x} y {headKind y}" fun _ => pure ()
      if let some ((a, x', cx'), (b, y', cy')) := r then
        if let some q := NatStep.ofOp? op a b then
          let mid := mkApps (.const op []) [x', y']
          markStep 5
          return (q.rhs, if cx' matches .refl && cy' matches .refl then .nat q
            else .trans mid (congrArgs .refl [cx', cy']) (.nat q))
  let me := cx.whnfMaj && majEtaShape cx e
  match ← attempt (iotaStep cx eqc true e (eta := me) (etaAny := me)) with
  | some r =>
    markStep 6
    if cx.stepTrace then dbgTrace s!"STEP iota {headKind e} left {(← get).left} it={cx.item}" fun _ => pure r else pure r
  | none =>
  match spine e with
  | (.const c ls, args) =>
    match cx.ds c with
    | some df =>
      if df.uvars = ls.length then
        markStep 7
        if cx.stepTrace then dbgTrace s!"STEP delta {c}/{args.length} left {(← get).left} it={cx.item}" fun _ => pure ()
        bounded (mkApps (df.rhs.instL ls) args, congrHead (.delta c ls) args.length) cx.item
      else deadEnd cx s!"uvars {c}"
    | none => deadEnd cx s!"no-eqn {c}"
  | _ => failure

/-- `whnfC` of a recursor's major premise, memoized per comparison: a lazy-δ round
re-enters ι on the same stuck side, and its major would otherwise be reduced from scratch every round. -/
partial def whnfMemo (cx : Ctx) (eqc : VExpr → VExpr → SM Cert) (m : VExpr) : SM (VExpr × Option Cert) := do
  if !cx.whnfMemo then return ← whnfC cx eqc 1000 m
  if let some r := (← get).whnfs.get? (cx.gam, m) then return r
  let r ← whnfC cx eqc 1000 m
  let s ← get
  if s.left > 0 && (workCap == 0 || s.work < workCap) then
    set { s with whnfs := s.whnfs.insert (cx.gam, m) r }
  return r

/-- Head normal form by `step`, with the chained certificate (`none`: no step taken). -/
partial def whnfC (cx : Ctx) (eqc : VExpr → VExpr → SM Cert) :
    Nat → VExpr → SM (VExpr × Option Cert)
  | 0, e => pure (e, none)
  | n + 1, e => do
    match ← attempt (step cx eqc e) with
    | none => pure (e, none)
    | some (e', c) =>
      match ← whnfC cx eqc n e' with
      | (_, none) => pure (e', some c)
      | (e'', some c') => pure (e'', some (.trans e' c c'))
end

/-- FOLD_EFIXLAST=1 (off by default): `WellFounded.extrinsicFix*` gets height 0. -/
initialize extrinsicFixSwitch : Bool ← envSwitch "FOLD_EFIXLAST"

/-- Definitional height of a head constant from the kernel's reducibility hint, as the kernel's
lazy δ uses it (abbreviations first, opaque-hinted last); `none` for a non-definition. -/
def hintHeight (env : KEnv) (n : Name) : Option Nat :=
  match env.find? n with
  | some (.defnInfo _) =>
    -- ib-conv (10be-conv): the well-founded loop engine `extrinsicFix*` unfolds to `dite (Classical.propDecidable _)`,
    -- stuck for good, and each unrolling reintroduces the call: 11 of 12 conv roots spent the 20000 fuel there.
    -- Search-side only (the checker re-checks any certificate): declare it the last thing lazy δ unfolds.
    if extrinsicFixSwitch && n.getPrefix == `WellFounded && n.isStr && n.getString!.startsWith "extrinsicFix" then some 0 else hintHeight' env n
  | _ => none
where hintHeight' (env : KEnv) (n : Name) : Option Nat :=
  match env.find? n with
  | some (.defnInfo d) =>
    match d.hints with
    | .regular h => some (h.toNat + 1)
    | .abbrev => some (1 <<< 30)
    | .opaque => some 0
  | _ => none



/-- `a ≡ b` from `ca : a ≡ a'` and `c : a' ≡ b`. -/
def chainL (a' : VExpr) (ca c : Cert) : Cert := if c matches .refl then ca else .trans a' ca c

/-- `a ≡ b` from `c : a ≡ b'` and `cb : b ≡ b'`. -/
def chainR (b' : VExpr) (c cb : Cert) : Cert := if c matches .refl then .symm cb else .trans b' c (.symm cb)

/-- The type of `e` in `Γ`, for the proof gate only: arguments are not checked, and the head
normalisation `wh` finds a Π or a sort. Every node spends budget. -/
partial def inferS (cx : Ctx) (wh : List VExpr → VExpr → SM VExpr) (Γ : List VExpr) :
    VExpr → SM VExpr
  | .bvar i => do
    tick 2
    let some A := Γ[i]? | failure
    let r ← liftS (i + 1) 0 A
    pure r
  | .sort l => pure (.sort l.succ)
  | .const c ls => do
    let some ci := cx.cty c | failure
    if ci.uvars != ls.length then failure
    pure (ci.type.instL ls)
  | .app f a => do
    tick 2
    let .forallE _ B ← wh Γ (← inferS cx wh Γ f) | failure
    let r ← instS B a
    pure r
  | .lam A t => do tick 2; return .forallE A (← inferS cx wh (A :: Γ) t)
  | .forallE A B => do
    tick 2
    let .sort u ← wh Γ (← inferS cx wh Γ A) | failure
    let .sort v ← wh (A :: Γ) (← inferS cx wh (A :: Γ) B) | failure
    pure (.sort (.imax u v))

/-- Whether `e` is a proof in `Γ`: its type's type normalises to `Prop`. A gate only: the checker
checks every `pirr` it is given. -/
def isProofS (cx : Ctx) (wh : List VExpr → VExpr → SM VExpr) (Γ : List VExpr) (e : VExpr) :
    SM Bool := do
  if cx.notProof e then return false
  let .sort l ← wh Γ (← inferS cx wh Γ (← inferS cx wh Γ e)) | pure false
  pure (levelEqB l .zero)

/-- A certificate for `a ≡ b` in `Γ`, found lazily as the kernel does: equal terms, congruence when
the two sides have the same head constant or binder, proof irrelevance when they are proofs (by
head constant, else by type), then one head step at a time (β and ι on either side first, then δ
of the side whose head has the greater definitional height), comparing again after every step.
Every visit spends budget, so a failing comparison fails in bounded work. -/
partial def defeqC (cx : Ctx) (Γ : List VExpr) (fuel : Nat) (a b : VExpr) : SM Cert := do
  if fuel = 0 then modify (fun s => { s with taint := s.taint + 1 }); failure
  let cx := if cx.whnfMemo then { cx with gam := Γ } else cx
  if a = b then return .refl
  tick 0
  if (numOf? a).isSome && (numOf? b).isSome then failure
  if cx.proof a && cx.proof b then return .pirr
  -- N: a finite certificate of a ≡ b never needs a ≡ b in the same context as its own premise
  let cx ← if cx.cycleCut then do
      let h := mixHash (hash Γ.length) (mixHash (hashV cycleDepth a) (hashV cycleDepth b))
      let bucket := (cx.seen.find? h).getD []
      if bucket.any (fun (Γ', a', b') => a' == a && b' == b && Γ' == Γ) then
        modify (fun s => { s with taint := s.taint + 1 }); failure
      pure { cx with seen := cx.seen.insert h ((Γ, a, b) :: bucket) }
    else pure cx
  -- FOLD_STEPTRACE also prints each sub-comparison's outcome, a hash of (|Γ|, a, b) and the budget it spent
  -- (diagnostic; `attempt` keeps state, so the result is the same either way)
  let rec0 (x y : VExpr) : SM Cert := do
    if !cx.stepTrace then defeqC cx Γ (fuel - 1) x y else
    let l0 := (← get).left
    let r ← attempt (defeqC cx Γ (fuel - 1) x y)
    let l1 := (← get).left
    let h := mixHash (hash Γ.length) (mixHash (hash x) (hash y))
    -- the context, and the part of it the pair can reach (from its lowest loose variable outward): two asks with
    -- the same h and g' but different g differ only in context entries neither side mentions
    let lo := (minO (lowestLoose x 0) (lowestLoose y 0)).getD Γ.length
    let gs := s!"g={hash Γ} g'={hash (Γ.drop lo)} lo={lo}"
    match r with
    | some c =>
      let tm := if eqTerms == 0 then "" else s!" :: {(showVt x).take eqTerms} =?= {(showVt y).take eqTerms}"
      dbgTrace s!"EQOK {h} cost {l0 - l1} {headKind x} vs {headKind y} |Γ|={Γ.length} d={defeqFuel - fuel} {gs} it={cx.item}{tm}" fun _ => pure c
    | none =>
      let tm := if eqTerms == 0 then "" else s!" :: {(showVt x).take eqTerms} =?= {(showVt y).take eqTerms}"
      dbgTrace s!"EQNO {h} cost {l0 - l1} {headKind x} vs {headKind y} |Γ|={Γ.length} d={defeqFuel - fuel} {gs} it={cx.item}{tm}" fun _ => failure
  -- Failure memo: a sub-comparison asked again after an untainted failure fails at once. The outer lazy-δ chain re-asks
  -- one failing argument pair after each step on the outer pair (st2: 5 times at equal cost, 37-73% of a miss)
  -- F': a sub-comparison that succeeded returns its certificate when asked again (st3: 26-28% of a boosted success).
  -- A hit is free, so it can flip a greedy choice inside `step`'s native-argument allowance:
  -- the memos run only in the second pass (`ctxConv`), never on a question the certificate search answers.
  let rec' (x y : VExpr) : SM Cert := do
    if !cx.failMemo && !cx.okMemo then rec0 x y else
    let k := mixHash (hash Γ.length) (mixHash (hashV cycleDepth x) (hashV cycleDepth y))
    if cx.okMemo then
      let s0 ← get
      if let some (_, _, _, c, cost) := (s0.oks.get? k).getD [] |>.find? (fun (Γ', x', y', _) => x' == x && y' == y && Γ' == Γ) then
          if cx.okCheck then
            let r ← attempt (defeqC cx Γ (fuel - 1) x y)
            let s1 ← get; set s0
            let v := if r.isSome then "ok" else s!"fail taint+{s1.taint - s0.taint}"
            dbgTrace s!"EQOKHITFRESH {v} {headKind x} vs {headKind y} left {s0.left} d={defeqFuel - fuel} it={cx.item}" fun _ => pure ()
          if cx.okCharge != "" then
            let cl := if cx.okCharge == "work" then 1 else max cost 1
            let cw := if cx.okCharge == "left" then 1 else max cost 1
            modify fun s => { s with left := s.left - cl, work := s.work + cw, sites := tickSiteBump s.sites 3 cw }
          return ← if cx.stepTrace then
            dbgTrace s!"EQOKHIT {headKind x} vs {headKind y} |Γ|={Γ.length} d={defeqFuel - fuel} it={cx.item}" fun _ => pure c
          else pure c
    let bucket := ((← get).fails.get? k).getD []
    if cx.failMemo && bucket.any (fun (Γ', x', y') => x' == x && y' == y && Γ' == Γ) then
      if cx.stepTrace then dbgTrace s!"EQHIT {headKind x} vs {headKind y} |Γ|={Γ.length} d={defeqFuel - fuel} it={cx.item}" fun _ => failure
      else failure
    let t0 := (← get).taint
    let l0 := (← get).left
    match ← attempt (rec0 x y) with
    | some c =>
      if cx.okMemo then
        modify fun s => { s with oks := s.oks.insert k ((Γ, x, y, c, l0 - s.left) :: (s.oks.get? k).getD []) }
      pure c
    | none =>
      let s ← get
      if cx.failMemo && s.taint == t0 then set { s with fails := s.fails.insert k ((Γ, x, y) :: (s.fails.get? k).getD []) }
      failure
  -- a congruence premise; FOLD_DEADTRACE names the one that fails (same result either way: `attempt` keeps state)
  let argC (x y : VExpr) : SM Cert := do
    if !cx.deadTrace then rec' x y else
    match ← attempt (rec' x y) with
    | some c => pure c
    | none => deadEnd cx s!"arg {headKind x} vs {headKind y} |Γ|={Γ.length} in {headKind a}"
  let congr : SM Cert :=
    match a, b with
    | .sort l, .sort l' => if levelEqB l l' then pure .sort else failure
    | .forallE A B, .forallE A' B' =>
      return .pi (← argC A A') (← (do
        if !cx.deadTrace then defeqC cx (A :: Γ) (fuel - 1) B B' else
        match ← attempt (defeqC cx (A :: Γ) (fuel - 1) B B') with
        | some c => pure c
        | none => deadEnd cx s!"body {headKind B} vs {headKind B'} |Γ|={Γ.length + 1}"))
    | .lam A t, .lam A' t' => return .lam (← rec' A A') (← defeqC cx (A :: Γ) (fuel - 1) t t')
    | _, _ =>
      match spine a, spine b with
      | (.const c ls, as), (.const c' ls', bs) =>
        if c = c' && ls.length = ls'.length && (ls.zip ls').all (fun (x, y) => levelEqB x y) &&
            as.length = bs.length then do
          let cs ← (as.zip bs).mapM fun (x, y) => argC x y
          pure (congrArgs .const cs)
        else failure
      | (.bvar i, as), (.bvar j, bs) =>
        if i = j && as.length = bs.length then do
          let cs ← (as.zip bs).mapM fun (x, y) => argC x y
          pure (congrArgs .refl cs)
        else failure
      | _, _ => failure
  let wh0 (Γ' : List VExpr) (T : VExpr) : SM VExpr :=
    (·.1) <$> whnfC { cx with gam := Γ' } (defeqC cx Γ' (fuel - 1)) 1000 T
  -- G: typed proof irrelevance before congruence, the kernel's order
  -- (`is_def_eq_proof_irrel` precedes `is_def_eq_app`), for two applications of one constant with a
  -- motive-valued result (FOLD_PIRRFIRST=1: every pair)
  let gate : Bool := pirrFirstAll || (cx.pirrFirst &&
    match spine a, spine b with
    | (.const c _, _ :: _), (.const c' _, _ :: _) => c == c' && ((cx.cty c).map (motiveResult ·.type)).getD false
    | _, _ => false)
  if gate then
    if (← attempt (isProofS cx wh0 Γ a)) == some true then return .pirr
  -- (FOLD_ACEVAL) Bool literal against a beq application: evaluate, do not compare
  let isBoolLit (e : VExpr) : Bool := e matches .const ``Bool.true [] || e matches .const ``Bool.false []
  let evalTo (x lit : VExpr) : SM Cert := do
    let s0 ← get
    set { s0 with left := s0.left + acEvalSteps, stepMax := acEvalStepMax }
    let r ← attempt (whnfC cx rec' 100000 x)
    let s1 ← get
    set { s1 with left := s1.left - min s1.left acEvalSteps, stepMax := s0.stepMax }
    let used := s0.left + acEvalSteps - s1.left
    let ok := match r with | some (v, _) => v == lit | none => false
    if acEvalLog then
      dbgTrace s!"ACEVAL ok={ok} done={r.isSome} used={used} built={s1.built - s0.built} it={cx.item}" fun _ => pure ()
    match r with
    | some (v, c) => if v == lit then return c.getD .refl else failure
    | none => failure
  if acEval && isBoolLit b && acEvalHead a then
    match ← attempt (evalTo a b) with
    | some c => return c
    | none => pure ()
  if acEval && isBoolLit a && acEvalHead b then
    match ← attempt (evalTo b a) with
    | some c => return .symm c
    | none => pure ()
  -- (FOLD_CVAL) `x` closed and not constructor-headed, `y` a closed application of the data constructor `k`.
  -- `none`: whnf did not reach a constructor, the lazy path decides. A constructor other than `k`, or `k` with an
  -- argument pair that fails, decides the pair: closed data values (F1b: closed types), so no proof irrelevance
  -- or eta applies.
  -- F1b (FOLD_CVALB): a full application of an inductive type former counts as a value head too.
  let ctorHead (e : VExpr) : Option Name := match spine e with
    | (.const c _, as) =>
      if cx.ctorData c then some c
      else if cvalB && cx.typeFormer c == some as.length then some c else none
    | _ => none
  let cvalTo (x y : VExpr) (k : Name) : SM (Option Cert) := do
    let some (v, c) ← attempt (whnfC cx rec' 100000 x) | return none
    let some k' := ctorHead v | return none
    if k' != k then deadEnd cx s!"cval {k'} vs {k}"
    let c2 ← rec' v y
    return some (match c with | some c => .trans v c c2 | none => c2)
  if cval then
    match ctorHead a, ctorHead b with
    | none, some k =>
      if (spine a).1 matches .const .. && closed0 a 0 && closed0 b 0 then
        if let some c ← cvalTo a b k then return c
    | some k, none =>
      if (spine b).1 matches .const .. && closed0 a 0 && closed0 b 0 then
        if let some c ← cvalTo b a k then return .symm c
    | _, _ => pure ()
  match ← attempt congr with
  | some c => pure c
  | none =>
    let wh := wh0
    if (← attempt (isProofS cx wh Γ a)) == some true then return .pirr
    -- the kernel's whnfCore steps first: β, then ι
    let core (e : VExpr) : SM (VExpr × Cert) := do
      match ← betaStep e cx.item with
      | some r => pure r
      | none =>
      match ← attempt (iotaStep cx rec' false e) with
      | some r => pure r
      | none =>
      -- a projection function on a constructor: δ, β over its parameters and structure argument, then ι (the
      -- kernel's projection step in whnfCore); fails, leaving lazy δ to decide, when ι does not fire
      let (.const c ls, args) := spine e | failure
      let some np := cx.projFn c | failure
      if args.length ≤ np then failure
      let some df := cx.ds c | failure
      if df.uvars != ls.length then failure
      let e1 := mkApps (df.rhs.instL ls) args
      let (e2, c2) ← betaN cx.item (np + 1) e1
      let (e3, c3) ← iotaStep cx rec' false e2
      pure (e3, chain e1 (congrHead (.delta c ls) args.length) (chain e2 c2 c3))
    let headH (e : VExpr) : Option Nat :=
      if (binNum? e).isSome then none else
      match spine e with
      | (.const c _, _) => cx.ht c
      | _ => none
    match ← attempt (core a) with
    | some (a', ca) => return chainL a' ca (← rec' a' b)
    | none =>
    match ← attempt (core b) with
    | some (b', cb) => return chainR b' (← rec' a b') cb
    | none =>
      match headH a, headH b with
      | none, none =>
        let isAcc (e : VExpr) := (spine e).1 matches .const ``Acc.rec _
        if let some n := binNum? a then let (a', ca) := peel n; return chainL a' ca (← rec' a' b)
        if let some n := binNum? b then let (b', cb) := peel n; return chainR b' (← rec' a b') cb
        if isAcc a then do let (a', ca) ← iotaStep cx rec' true a; return chainL a' ca (← rec' a' b)
        else if isAcc b then do let (b', cb) ← iotaStep cx rec' true b; return chainR b' (← rec' a b') cb
        -- function eta: a stuck non-lambda against a lambda becomes `λ A. e↑ #0` (Cert.eta proves
        -- that form ≡ e, hence the symm on both sides)
        else if let (.lam A _, false) := (a, b matches .lam ..) then
          let b' := .lam A (.app b.lift (.bvar 0)); return chainR b' (← rec' a b') (.symm .eta)
        else if let (false, .lam A _) := (a matches .lam .., b) then
          let a' := .lam A (.app a.lift (.bvar 0)); return chainL a' (.symm .eta) (← rec' a' b)
        else
          let tr (s : String) (k : SM Cert) : SM Cert :=
            if cx.etaTrace then dbgTrace s!"ETA {s} {headKind a} vs {headKind b} |Γ|={Γ.length}" fun _ => k
            else k
          -- a recursor stuck on a structure's non-constructor major, the major expanded
          -- by eta and the recursor reduced by ι, as the kernel's `toCtorWhenStructure` does in whnfCore; here only
          -- where the comparison would otherwise end in a dead end, never inside whnf (`majEtaShape` is the guard)
          let majStep (e : VExpr) : SM (VExpr × Cert) := do
            unless cx.majEta && majEtaShape cx e do failure
            if let some r := (← get).majEta.get? (Γ, e) then return r
            let r ← iotaStep cx rec' false e (eta := true) (etaAny := true)
            modify fun s => { s with majEta := s.majEta.insert (Γ, e) r }
            return r
          let lastResort : SM Cert := do
            match ← attempt (majStep a) with
            | some (a', ca) => tr "M-L" do return chainL a' ca (← rec' a' b)
            | none =>
            match ← attempt (majStep b) with
            | some (b', cb) => tr "M-R" do return chainR b' (← rec' a b') cb
            | none => deadEnd cx s!"stuck {headKind a} vs {headKind b} |Γ|={Γ.length}"
          if !cx.cmpEta then (if cx.majEta then lastResort else failure) else
          -- the expansion's parameters and levels come from x's own type, not the constructor side:
          -- `Fin.mk m v p` against `i : Fin n` would otherwise expand i at `m`, an ill-typed
          -- certificate the checker rejects after the search has committed (envgap, 132 items)
          let etaTyped (mk x : VExpr) : SM (VExpr × Cert) := do
            let (.const k _, _) := spine mk | failure
            -- the same constructor on both sides: the field-by-field comparison has already failed, and expanding x
            -- only re-asks it (LE.le_opposite_iff: 27 such tries, refused; admitted without comparison eta)
            if let (.const k' _, _) := spine x then if k' == k then failure
            let (.const S ls, ps) := spine (← wh Γ (← inferS cx wh Γ x)) | failure
            if S != k.getPrefix then failure
            -- a structure with a field whose type depends on an earlier field (`Fin`: `isLt : val < n`): its eta
            -- rule's right side types only by eta again, so checking the certificate asks the search for eta two
            -- binders deeper, without end (Fin.cast_refl: 3,473 rounds in 300 s). Without the step the search
            -- finds the projection route (envgap: dropping `Fin.mk._eta` alone admits the item).
            let some df := cx.ds (etaKey k) | failure
            if hasSortMotive df.rhs then failure
            etaExpand cx (mkApps (.const k ls) ps) x
          -- unit-like eta: Spec's `etaCtor?` admits a zero-field structure,
          -- but `etaTyped` needs a constructor on one side. With neither side one (`PUnit.ext_iff`, `Unit.ext`), x
          -- becomes `mk ps`, and the next round expands the other side against it
          let unitLike (x : VExpr) : SM (VExpr × Cert) := do
            let (.const S ls, ps) := spine (← wh Γ (← inferS cx wh Γ x)) | failure
            let some sh := cx.recs (S.str "rec") | failure
            let [(c, np, 0)] := sh.rules | failure
            if sh.ni != 0 || ps.length != np then failure
            etaExpand cx (mkApps (.const c ls) ps) x
          match ← attempt (etaTyped a b) with
          | some (b', cb) => tr "R" do
            match ← attempt (rec' a b') with
            | some c => return chainR b' c cb
            | none => tr "R-rest-fails" failure
          | none => match ← attempt (etaTyped b a) with
          | some (a', ca) => tr "L" do
            match ← attempt (rec' a' b) with
            | some c => return chainL a' ca c
            | none => tr "L-rest-fails" failure
          | none => match ← attempt (unitLike a) with
          | some (a', ca) => tr "U" do return chainL a' ca (← rec' a' b)
          | none => lastResort
      | some ha, hb =>
        -- (FOLD_BACKOFF, back-off pass only): when the higher side unfolds to a matcher whose major stays
        -- stuck, try the lower side first on backOffSteps. The probe's state is restored and its answer cached
        let stuckMajor (e : VExpr) : SM Bool := do
          if let some v := (← get).stuck.get? (Γ, e) then return v
          let s0 ← get
          let r ← attempt (do
            let (e0, _) ← step cx rec' e
            -- δ leaves the body applied to its arguments (a head β-redex); the matcher is the head after β
            let (e1, _) ← betaN cx.item 64 e0
            if !matcherHead e1 then return false
            match ← attemptWithin backOffSteps (whnfC cx rec' 1000 e1) with
            | none => return true
            | some (e2, _) => return matcherHead e2)
          set s0
          let v := r.getD false
          modify fun s => { s with stuck := s.stuck.insert (Γ, e) v }
          pure v
        if cx.backOffOn && hb.any (· < ha) then
          if (← stuckMajor a) then
            match ← attemptWithin backOffSteps (do
                let (b', cb) ← step cx rec' b; return chainR b' (← rec' a b') cb) with
            | some c => return c
            | none => pure ()
        if cx.backOffOn && hb.any (ha < ·) then
          if (← stuckMajor b) then
            match ← attemptWithin backOffSteps (do
                let (a', ca) ← step cx rec' a; return chainL a' ca (← rec' a' b)) with
            | some c => return c
            | none => pure ()
        if hb.all (· ≤ ha) then do
          let (a', ca) ← step cx rec' a; return chainL a' ca (← rec' a' b)
        else do
          let (b', cb) ← step cx rec' b; return chainR b' (← rec' a b') cb
      | none, some _ => do let (b', cb) ← step cx rec' b; return chainR b' (← rec' a b') cb

/-- A search failure, written to stderr: the two head kinds (`BUDGET` when the step budget ran
out). -/
def recordMiss (a b : VExpr) (left : Nat) (c : Cert) : Cert :=
  let tm := if eqTerms == 0 then "" else s!" left={left} :: {(showVt a).take eqTerms} =?= {(showVt b).take eqTerms}"
  dbgTrace s!"MISS {if left = 0 then "BUDGET " else ""}{headKind a} vs {headKind b}{tm}" fun _ => c

/-- Whether `e` is a proof by its head constant: a theorem, or a constant whose type ends in an
inductive proposition. A gate only: the checker checks every `pirr` it is given. -/
def isProofHead (env : KEnv) (e : VExpr) : Bool :=
  match spine e with
  | (.const c _, _) =>
    match env.find? c with
    | some (.thmInfo _) => true
    | some ci =>
      match ci.type.getForallBody.getAppFn with
      | .const I _ => (env.find? I).any (·.type.getForallBody.isProp)
      | _ => false
    | none => false
  | _ => false

/-- Whether no application of `e`'s head constant is a proof: the constant's type ends in `I ..` with
`I`'s type ending in `Sort (succ _)`. A full application's type then has sort `succ _`, a partial one's an
`imax` chain ending in it; neither is `Prop` at any level. Constants not of this shape answer false (infer). -/
def isNotProofHead (env : KEnv) (e : VExpr) : Bool :=
  match spine e with
  | (.const c _, _) =>
    match env.find? c with
    | some (.thmInfo _) => false
    | some ci =>
      match ci.type.getForallBody.getAppFn with
      | .const I _ => (env.find? I).any fun i => match i.type.getForallBody with
        | .sort (.succ _) => true
        | _ => false
      | _ => false
    | none => false
  | _ => false

/-- The search's view of a decoded log: `ds` the equations the checker may cite (the caller's table read), hint
heights and the gates from the log's own declarations, recursor shapes from `recs`. -/
def replayCtx (env : KEnv) (ds : Name → Option VDefEq) (cty : Name → Option VConstant)
    (recs : Name → Option RecShape) : Ctx :=
  { ds, ht := fun n => (ds n).bind fun _ => hintHeight env n, recs,
    proof := isProofHead env, cty,
    ctorData := fun n => match env.find? n with
      | some (.ctorInfo c) => match (env.find? c.induct).map (·.type.getForallBody) with
        | some (Expr.sort l) => l.isNeverZero
        | _ => false
      | _ => false
    typeFormer := fun n => match env.find? n with
      | some (.inductInfo i) => some (i.numParams + i.numIndices)
      | _ => none }

/-- Weak head normal form for the checker: `whnfC`, and when that is stuck on a structure's
recursor over a local variable, the kernel's `toCtorWhenStructure` (eta of the major premise), at
most `n` times. Only here, at the top: inside `whnfC` the step regresses, since the expansion's
projections are recursor applications on the same variable (CONJ-8). -/
partial def whnfTop (cx : Ctx) (Γ : List VExpr) (n : Nat) (T : VExpr) : VExpr × Cert :=
  let cx := { cx with gam := Γ }
  let (T', c) := ((runS (whnfC cx (defeqC cx Γ defeqFuel) 1000 T) (cx.ss0 cx.sb)).1).getD (T, none)
  let c := c.getD .refl
  match T' with
  | .forallE .. | .sort _ => (T', c)
  | _ =>
    if n = 0 || !cx.etaMajor then (T', c) else
    match (runS (iotaStep cx (defeqC cx Γ defeqFuel) false T' true) (cx.ss0 cx.sb)).1 with
    | some (T'', c₂) => let (T₃, c₃) := whnfTop cx Γ (n - 1) T''; (T₃, chain T' c (chain T'' c₂ c₃))
    | none => (T', c)

/-- FOLD_FAILMEMO=1 (default off): a top-level question the search left unanswered
is answered from memory when the same item asks it again. Why this is exact: `eq Γ A B` runs `defeqC` on a fresh
state (`Ctx.ss0`) and the back-off pass on another, so its certificate is a function of the question, the `Ctx` and
the run's switches (constants of the process); the one IO read on the way (`itemWorkOver`) is checked before the
lookup, and the other refs the search touches are counters it writes. Within one item's checks the `Ctx` is fixed
(one hint, one `ds`, one `fams`), and the key also carries the fields a diagnostic re-check may change (`sb`, `ab`,
`shareS`, `o2`, `fams.length`). The entries are dropped when the item's result is taken (`failMemoClear`, Gen/Fold.lean
admitOne), before any diagnostic asks through another `Ctx`. Only failures are kept: a success's certificate can be
large and the checker caches what it derives from it. A remembered answer is the certificate the question returned
(its `MISS` line printed once, its search work counted once: ITEMWORK can only drop). -/
initialize failMemoOn : Bool ← envSwitch "FOLD_FAILMEMO"

/-- FOLD_EQMEMO=1: the same memo keeps every top-level answer, an
admission's certificate as well as a failure's, on the same exactness argument (the certificate is a function of
the question and the item's `Ctx`). It implies FOLD_FAILMEMO. -/
initialize eqMemoOn : Bool ← envSwitch "FOLD_EQMEMO"

/-- Either memo on. -/
def anyEqMemo : Bool := failMemoOn || eqMemoOn

initialize failMemoRef : IO.Ref MemoTbl ← IO.mkRef {}

/-- The table this search uses. -/
def Ctx.memoTbl (cx : Ctx) : IO.Ref MemoTbl := cx.memoRef.getD failMemoRef

/-- FOLD_MEMODEPTH=N (default 3): depth of the answer memo's term hash. A VExpr carries no cached hash
and its trees are exponential in their sharing, so a hash is a bounded walk (`hashV`). The memo asks once per
top-level question, not per sub-comparison, so it can afford a deeper walk than the cycle cut's depth. Collisions are
settled by exact equality at the hit, so the depth changes time only. -/
initialize memoDepth : Nat ← do
  match ← IO.getEnv "FOLD_MEMODEPTH" with
  | none => pure 3
  | some v => match v.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"FOLD_MEMODEPTH={v}: expected a natural number")

/-- FOLD_MEMOCTX=1: the memo key also hashes the context's entries (each at depth 2), not only its length. -/
initialize memoCtx : Bool ← envSwitch "FOLD_MEMOCTX"

/-- The context part of a memo key. -/
def memoCtxHash (Γ : List VExpr) : UInt64 :=
  Γ.foldl (fun h e => mixHash h (hashV 2 e)) (hash Γ.length)

/-- A memo key at term depth `d`, with the context's entries when `ctx`. -/
def memoKeyAt (d : Nat) (ctx : Bool) (Γ : List VExpr) (A B : VExpr) : UInt64 :=
  mixHash (if ctx then memoCtxHash Γ else hash Γ.length) (mixHash (hashV d A) (hashV d B))

/-- The memo's bucket: the question's bounded hash and the `Ctx` fields a re-check may change; exact match in the bucket. -/
def failMemoKey (cx : Ctx) (Γ : List VExpr) (A B : VExpr) : UInt64 :=
  mixHash (memoKeyAt memoDepth memoCtx Γ A B)
    (mixHash (hash (cx.sb, cx.ab, cx.fams.length)) (hash (cx.shareS, cx.o2)))

@[never_extract, noinline] def failMemoFind (cx : Ctx) (Γ : List VExpr) (A B : VExpr) : Option Cert :=
  unsafe (unsafeBaseIO do
    let k := failMemoKey cx Γ A B
    let some m := (← cx.memoTbl.get).get? cx.item | return none
    let some l := m.get? k | return none
    let r := l.find? fun (g, a, b, _) => a == A && b == B && g == Γ
    return r.map fun (_, _, _, c) => c)

@[never_extract, noinline] def failMemoAdd (cx : Ctx) (Γ : List VExpr) (A B : VExpr) (c : Cert) : Cert :=
  unsafe (unsafeBaseIO do
    let k := failMemoKey cx Γ A B
    -- the item's table is taken out of the outer map before it is updated, so its reference is unique and the insert
    -- is in place (kept in both: the insert copied the whole table on every add)
    cx.memoTbl.modify fun mm =>
      let m := mm.getD cx.item {}
      let mm := mm.erase cx.item
      mm.insert cx.item (m.insert k ((Γ, A, B, c) :: m.getD k []))
    return c)

/-- Drop an item's remembered answers (Gen/Fold.lean admitOne, once its result is taken). FOLD_MEMOPROF was removed:
its candidate-key tallies lived in global refs, so every tally marked the keys multi-threaded and the profiler cost
more than the memo. -/
def failMemoClear (tbl : IO.Ref MemoTbl) (item : String) : IO Unit :=
  tbl.modify (·.erase item)

/-- The search over `cx` as a `Conv`, citing `cx.ds`. -/
def ctxConv (cx : Ctx) : Conv :=
  let ds := cx.ds
  -- O2-G: the certificate search (memos off) answers every whnf and every question it can; see `eq`
  let cx0 := if cx.o2 then { cx with failMemo := false, okMemo := false } else cx
  { fuel := 100000
    whnf := fun Γ T =>
      let (T', c) := whnfTop cx0 Γ 3 T
      match T' with
      | .forallE .. | .sort _ => (T', c)
      | _ => (T', dbgTrace s!"STUCK {headKind T'}" fun _ => c)
    -- FOLD_STEPTRACE: one EQTOP line per top-level comparison (its children's EQOK/EQNO lines precede it at d=0)
    -- O2-G: the memo search answers only a question the certificate search misses; certHint/replayHint wrap this one
    -- `eq`, so the dump records the answer the run used. FOLD_ITEMWORK counts both searches' work.
    eq := fun Γ A B =>
      if itemWorkOver cx.item A then .refl else
      if let some c := (if cx.memoOk && anyEqMemo then failMemoFind cx Γ A B else none) then c else
      let (r, s) := (defeqC cx0 Γ defeqFuel A B).run.run (cx.ss0 cx.sb)
      let k (w : Nat) (a : Array Nat) (c : Cert) : Cert :=
        let c := if tickSiteOn then tickSiteAdd cx.item a c else c
        if itemWorkCap.isSome then itemWorkAdd cx.item w c else c
      match r with
      | some c =>
        let c := if cx.memoOk && eqMemoOn then failMemoAdd cx Γ A B c else c
        k s.work s.sites (if cx.stepTrace then dbgTrace s!"EQTOP ok used {cx.sb - s.left} it={cx.item}" fun _ => c else c)
      | none =>
        -- a function, so the MISS line prints only when the question stays unanswered
        let miss (_ : Unit) : Cert :=
          if cx.stepTrace then dbgTrace s!"EQTOP miss used {cx.sb - s.left} it={cx.item}" fun _ => recordMiss A B s.left .refl
          else recordMiss A B s.left .refl
        -- after every default pass failed, one back-off pass on at most backOffCap steps; a question the
        -- default passes answer keeps its certificate
        let bo (w : Nat) (a : Array Nat) : Cert :=
          if !backOff then k w a (if cx.memoOk && anyEqMemo then failMemoAdd cx Γ A B (miss ()) else miss ()) else
          let cap := min cx.sb backOffCap
          let (r2, s2) := (defeqC { cx with backOffOn := true } Γ defeqFuel A B).run.run (cx.ss0 cap)
          let c := match r2 with | some c => c | none => miss ()
          let c := if cx.memoOk && ((failMemoOn && r2.isNone) || eqMemoOn) then failMemoAdd cx Γ A B c else c
          let c := if backOffLog then
              dbgTrace s!"BOQ it={cx.item} ok={r2.isSome} used={cap - s2.left} cap={cap}" fun _ => c
            else c
          k (w + s2.work) (tickSiteSum a s2.sites) c
        if !cx.o2 then bo s.work s.sites else
        let (r1, s1) := (defeqC cx Γ defeqFuel A B).run.run (cx.ss0 cx.sb)
        let log (c : Cert) : Cert := if !cx.o2Log then c else
          dbgTrace s!"O2FB it={cx.item} g={Γ.length} fams={cx.fams.length} ok={r1.isSome} used0={cx.sb - s.left} used1={cx.sb - s1.left}" fun _ => c
        match r1 with
        | some c => k (s.work + s1.work) (tickSiteSum s.sites s1.sites) (log c)
        | none => log (bo (s.work + s1.work) (tickSiteSum s.sites s1.sites))
    ds }

end Sgcheck.Search
