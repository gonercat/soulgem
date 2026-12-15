import Sgcheck.U.Check
import Sgcheck.U.SrcLow
import Sgcheck.U.Meta
import Examples.Checker.TrKB

/-! # `TrK` on store ids, its premises asked of the untyped checker

`trKG` (Examples/Checker/TrKB.lean) case for case, on source ids instead of `Expr`s and with images as U-store ids,
memoized by (translation context, source id): a shared source subterm is translated once per context, and a
projection's major type, interned into the source store, once per distinct type (unmemoized, these are
exponential in the nesting of projections). Each node's `TrK` premise is a question to the U checker in the image's
context (`check`, `checkSort`, `defeq`), whose caches are keyed by the same context and image ids, so translating a
value also checks it: the value's own `check` is a cache hit.

A translation context is the source binder type's id over its parent context, with the U context of its image and the
kernel context `Γk` (`inferK` reads it at a projection). Any failure is a refusal (`throw`), never an image. -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.Checker

/-- What the translator reads: `TrK`'s parameters and the checker's environment. -/
structure TCx where
  look : Name → Option (List Name × Expr)
  kv : RecView
  env : VEnv
  /-- ghost: the walk's environment, which `TrK` is stated in; never read by `TM.tr` (`env` is what it computes with,
  and `EnvLE env genv` carries each answer over). -/
  genv : VEnv := env
  recs : List RBlock
  Us : List Name
  /-- `decide (NatRec recs)`, once per value. -/
  natRec : Bool
  u : Cx
  /-- the tables' terms and the sites' projection functions are closed (`TOK.cl`): `tr` may lower a node with
  projections (`trLow`) -/
  cl : Bool := false

/-- Every answer `TM.tr` reads from `a` is `b`'s (constants' types, the literal constants). -/
structure EnvLE (a b : VEnv) : Prop where
  cons : ∀ {c ci}, a.constants c = some ci → b.constants c = some ci
  /-- the string literals' constants are the same in both (`litK` and `litRoot` read only these) -/
  lit : ∀ s, a.constants (litName s) = b.constants (litName s) ∧ a.constants (litNameQ s) = b.constants (litNameQ s) ∧
    a.constants (litNameV s) = b.constants (litNameV s)

theorem EnvLE.ty {a b : VEnv} (h : EnvLE a b) (sm : Name → Bool) (c : Name) : OLe (typeOfEnvV sm a c) (typeOfEnvV sm b c) :=
  ⟨fun r hr => by
    simp only [typeOfEnvV, Option.map_eq_some_iff] at hr ⊢
    obtain ⟨ci, hc, rfl⟩ := hr
    exact ⟨ci, h.cons hc, rfl⟩⟩

structure TSt where
  u : St
  src : SStore
  /-- Translation contexts: entry `t` is `(parent, source binder type, U context)`; context 0 is empty. -/
  tc : Array (Nat × Nat × Nat) := #[(0, 0, 0)]
  tcIds : Std.HashMap (Nat × Nat) Nat := {}
  /-- The kernel context of each translation context, innermost first. -/
  tcG : Array (List Expr) := #[[]]
  /-- Images by (translation context, source id). -/
  memo : Std.HashMap (Nat × Nat) Nat := {}
  /-- Images of pure nodes (no `let` or projection below) by source id: such an image is the same term in every
  context, and its premises are its typing's, decided once by `check` in the context that asks (`trNode`). -/
  pm : Std.HashMap Nat Nat := {}
  /-- Projection functions' ids by (structure, field, site kind), reset per value with `recs`. -/
  fns : Std.HashMap (Name × Nat × Nat) Nat := {}
  /-- `slowerGo`'s memo, kept for the declaration (`MemoW`). -/
  lowM : Std.HashMap (Nat × Nat × Nat) Nat := {}
  /-- `smaskGo`'s memo (a heuristic: nothing reads it for soundness). -/
  msk : Std.HashMap Nat Nat := {}
  /-- Source ids `trP` found not pure: `none` again (a `none` is never an image). -/
  pn : Std.HashSet Nat := {}

abbrev TM := EStateM String TSt

namespace TM

/-- A checker step. The checker's state is taken out of `ts` while it runs, so its store and caches are changed in
place; the error case keeps it. -/
@[inline] def u {α : Type} (m : M α) : TM α := fun ts =>
  let st := ts.u
  let ts := { ts with u := {} }
  match m st with
  | .ok a s => .ok a { ts with u := s }
  | .error e s => .error e { ts with u := s }

/-- A change to the source store, taken out of the state first. -/
@[inline] def onSrc {α : Type} (f : SStore → α × SStore) : TM α := fun ts =>
  let s := ts.src
  let ts := { ts with src := {} }
  let (a, s) := f s
  .ok a { ts with src := s }

@[inline] def snode (i : Nat) : TM SNode := do
  match (← get).src.nodes[i]? with
  | some x => pure x
  | none => throw s!"no source node {i}"

@[inline] def ucx (t : Nat) : TM Nat := do
  match (← get).tc[t]? with
  | some (_, _, c) => pure c
  | none => throw s!"no translation context {t}"

@[inline] def gk (t : Nat) : TM (List Expr) := return ((← get).tcG[t]?).getD []

/-- A new translation context: parent `t`, source binder type `sid`, U context `c`, kernel context `g`. -/
def addCtx (t sid c : Nat) (g : List Expr) : TM Nat :=
  modifyGet fun st =>
    let (tc, ids, gs) := (st.tc, st.tcIds, st.tcG)
    let st := { st with tc := #[], tcIds := {}, tcG := #[] }
    (tc.size, { st with tc := tc.push (t, sid, c), tcIds := ids.insert (t, sid) tc.size, tcG := gs.push g })

/-- A new context for the binder `sid` with image `img`. -/
def pushNew (t sid img : Nat) : TM Nat := do
  let c ← u (M.push (← ucx t) img)
  addCtx t sid c ((← get).src.tm sid :: ((← get).tcG[t]?.getD []))

/-- The translation context `sid :: t`, whose binder's image is `img`. -/
def pushT (t sid img : Nat) : TM Nat := do
  let st ← get
  match st.tcIds[(t, sid)]? with
  | some j => if (st.tc[j]?.map fun (p, s, _) => (p, s)) = some (t, sid) then pure j else pushNew t sid img
  | none => pushNew t sid img

/-- `instE b v` on source ids. -/
def sinst (b v : Nat) : TM Nat := do
  match ← onSrc fun s => s.instE b v with
  | some j => pure j
  | none => throw "source store: instE"

/-- An `Expr` built outside the store (a projection's major type), interned. -/
def ofE (e : Expr) : TM Nat := do
  match ← onSrc fun s => s.ofE e with
  | some j => pure j
  | none => throw "source store: an fvar, mvar or mdata"

/-- `appBeta f as` on ids. -/
def appBetaI (f : Nat) : List Nat → TM Nat
  | [] => pure f
  | a :: as => do
    match ← u (M.node f) with
    | .lam _ b => appBetaI (← u (M.inst b a 0)) as
    | _ => u (M.apps f (a :: as))

/-- The id of a projection function, interned once per value. -/
def fnId (key : Name × Nat × Nat) (fn : Unit → VExpr) : TM Nat := do
  if let some j := (← get).fns[key]? then return j
  let j ← u (M.ofV (fn ()))
  modify fun st => let m := st.fns; let st := { st with fns := {} }; { st with fns := m.insert key j }
  return j

/-- `inferK`/`whnfK` fuel at a projection: `linkFuel` (Reach/Chain.lean).
Any fuel at which both answer is one `TrK.proj` accepts (its `n` is existential). -/
def projFuel : Nat := 4096

/-- `e : T` in U context `c`. -/
def hasType (cx : TCx) (c e T : Nat) : TM Bool := do
  let eT ← u (M.check cx.u M.depth c e)
  u (M.defeq cx.u M.depth c eT T)

/-- The store holds `normLvE` of a projection's image, built from the store's levels of the major's type, while the image
(`TrK.proj`) instantiates the site function at the exact levels `lsE`: the two agree when `lnorm` meets the substitution
on the (small) function instance. Decided here (the store's levels are `lsE.map lnorm`). `lnorm` does not
commute with substitution in general, so this decides only the fast path of `projFn`. -/
def projLevelsOK (fn : VExpr) (lsE : List VLevel) : Bool :=
  decide (normLvE ((normLvE fn).instL (lsE.map Soulgem.SpecK.NatOps.lnorm)) = normLvE (fn.instL lsE))

/-- The site function `fn` at the exact levels `lsE`, as a store id. Fast path: the function's id memoized under `key`,
instantiated at the store's levels `ls` (a level-free instance is kept as is by `M.instL`, so then `fn` must have no
level parameter). When `lnorm` does not commute with that substitution (`projLevelsOK` false), the exact instance is interned directly. -/
def projFn (key : Name × Nat × Nat) (fn : VExpr) (ls lsE : List VLevel) : TM Nat := do
  if (!ls.isEmpty || levelsWFB 0 fn) && projLevelsOK fn lsE then u (M.instL ls (← fnId key fun _ => fn))
  else u (M.ofV (fn.instL lsE))

/-- The projection function `fn` at the exact levels `lsE` (`projFn`), applied to the major's type's parameters `ps` and
the major `e'`, β-contracted, and checked; a proof site's field must be a proof. -/
def projImg (cx : TCx) (c : Nat) (key : Name × Nat × Nat) (fn : VExpr) (needsProof : Bool) (e' : Nat)
    (ls : List VLevel) (ps : List Nat) (lsE : List VLevel) : TM Nat := do
  let isProof (A : Nat) : TM Bool := do hasType cx c A (← u (M.intern (.sort .zero)))
  let img ← appBetaI (← projFn key fn ls lsE) (ps ++ [e'])
  let A ← u (M.check cx.u M.depth c img)
  if needsProof then unless ← isProof A do throw "proj: a proof site's field is not a proof"
  pure img

/-- A projection's image at the site of its structure, from the major's image `e'` and the image `Timg` of the major's
type, whose head levels `ls` and arguments `ps` are read from the store (`lsE`: the exact levels). A block with a π
site is refused with its block (`PlainRefused`), so `piSiteOf` is empty on an accepted log and no π case is needed. -/
def projSite (cx : TCx) (S : Name) (c i e' : Nat) (ls : List VLevel) (ps : List Nat) (lsE : List VLevel) : TM Nat := do
  match siteOf cx.kv.core cx.recs S with
  | some st =>
    unless i < st.nfields ∧ ls.length = st.uvars ∧ ps.length = st.nparams do throw "proj: site shape"
    unless levelsWFB cx.Us.length ((st.fn i).instL lsE) do throw "proj: site function levels"
    projImg cx c (S, i, 0) (st.fn i) st.needsProof e' ls ps lsE
  | none => match siteOfAll cx.kv.core cx.recs S with
    | some (.inr s) =>
      unless i < s.nfields ∧ ls.length = s.uvars ∧ ps.length = s.nparams + s.nidx do
        throw "proj: member site shape"
      -- `mImage`'s arguments `ps.take np ++ ps.drop np ++ [e']` are `ps ++ [e']`
      unless levelsWFB cx.Us.length ((s.fn i).instL lsE) do throw "proj: member function levels"
      projImg cx c (S, i, 1) (s.fn i) s.needsProof e' ls ps lsE
    | _ => throw s!"proj: {S} has no site"

/-- One node's translation in translation context `t` (U context `c`), its children's by `rec` (the memoized `tr` one fuel down). -/
def trCase (cx : TCx) (rec : Nat → Nat → TM Nat) (t c : Nat) : SNode → TM Nat
  | .bvar i => do
    unless i < (← gk t).length do throw s!"loose bvar {i}"
    u (M.intern (.bvar i))
  | .sort l => match VLevel.ofLevel cx.Us l with
    | some l' => u (M.intern (.sort l'))
    | none => throw "sort: a level parameter not declared"
  -- the constant's level count from U's table, not `cx.env`: a definition's type is built on demand there
  | .const k us => match cx.u.cty k, us.mapM (VLevel.ofLevel cx.Us) with
    | some (uv, _), some us' =>
      if cx.kv.small k = true → uv = us.length + 1 then
        u (M.intern (.const k (padL cx.kv.small k .zero us')))
      else throw s!"const {k}: level count"
    | none, _ => throw s!"const {k}: not in the environment"
    | _, none => throw s!"const {k}: a level parameter not declared"
  | .app f a => do
    let f' ← rec t f
    let a' ← rec t a
    let j ← u (M.intern (.app f' a'))
    -- `TrK.app`'s premises: `f' : Π A B` and `a' : A`, which `check`'s application case decides
    let _ ← u (M.check cx.u M.depth c j)
    pure j
  | .lam _ ty b _ => do
    let t' ← rec t ty
    let _ ← u (M.checkSort cx.u M.depth c t')
    let b' ← rec (← pushT t ty t') b
    u (M.intern (.lam t' b'))
  | .pi _ ty b _ => do
    let t' ← rec t ty
    let _ ← u (M.checkSort cx.u M.depth c t')
    let t₁ ← pushT t ty t'
    let b' ← rec t₁ b
    let _ ← u (M.checkSort cx.u M.depth (← ucx t₁) b')
    u (M.intern (.pi t' b'))
  | .letE _ ty v b _ => do
    let t' ← rec t ty
    let v' ← rec t v
    let _ ← u (M.checkSort cx.u M.depth c t')
    unless ← hasType cx c v' t' do throw "let: value type mismatch"
    rec t (← sinst b v)
  | .lit (.natVal m) => if cx.natRec then u (M.natB m) else throw "Nat literal before the Nat block"
  | .lit (.strVal s) => match litK cx.env s with
    | some e' => u (M.ofV e')
    | none => throw "string literal: no literal constant"
  | .proj S i x => do
    let e' ← rec t x
    let Γk ← gk t
    let typeOf := typeOfEnvV cx.kv.small cx.env
    let site := siteInfo cx.kv.core cx.recs
    let some Tk := inferK cx.look cx.kv typeOf site projFuel Γk ((← get).src.tm x) | throw "proj: inferK"
    let some T := whnfK cx.look cx.kv typeOf site projFuel Γk Tk | throw "proj: whnfK"
    let Timg ← rec t (← ofE T)
    -- the exact levels of the major's type: its head constant's, from the kernel term
    let .const _ usT := T.getAppFn | throw "proj: the major's type head"
    let some usE := usT.mapM (VLevel.ofLevel cx.Us) | throw "proj: a level parameter not declared"
    let lsE := padL cx.kv.small S .zero usE
    let (h, ps) ← u (M.spine Timg)
    let .const S' ls ← u (M.node h) | throw "proj: the major's type is not a constant application"
    unless S' = S do throw "proj: the major's type is another structure"
    -- the major's type is itself a type (`TrK.proj` types the image at it; `defeq` needs both sides well typed)
    let _ ← u (M.checkSort cx.u M.depth c Timg)
    unless ← hasType cx c e' Timg do throw "proj: major type mismatch"
    projSite cx S c i e' ls ps lsE

/-- A pure node's image from its children's (`rec`, the memoized `trP` one fuel down), with no premise checked:
`none` when a `let` or a projection lies below (their premises read the context) or the fuel ends. The leaves are
`trCase`'s, which read no context. -/
def trPNode (cx : TCx) (rec : Nat → TM (Option Nat)) : SNode → TM (Option Nat)
  | .bvar i => do return some (← u (M.intern (.bvar i)))
  | .app f a => do
    let o1 ← rec f
    let o2 ← rec a
    match o1, o2 with
    | some f', some a' => return some (← u (M.intern (.app f' a')))
    | _, _ => return none
  | .lam _ ty b _ => do
    let o1 ← rec ty
    let o2 ← rec b
    match o1, o2 with
    | some t', some b' => return some (← u (M.intern (.lam t' b')))
    | _, _ => return none
  | .pi _ ty b _ => do
    let o1 ← rec ty
    let o2 ← rec b
    match o1, o2 with
    | some t', some b' => return some (← u (M.intern (.pi t' b')))
    | _, _ => return none
  | .letE .. | .proj .. => return none
  | x => do return some (← trCase cx (fun _ _ => throw "unreachable") 0 0 x)

/-- The image of a pure node, memoized by source id: it is the same term in every context, so a value DAG is
translated once whatever the binder contexts it is reached under (class T: 154560's 44k-node value has 9.59M
(context, node) pairs). -/
def trP (cx : TCx) : Nat → Nat → TM (Option Nat)
  | 0, _ => pure none
  | n + 1, e => do
    if let some j := (← get).pm[e]? then return some j
    if (← get).pn.contains e then return none
    let r ← trPNode cx (trP cx n) (← snode e)
    match r with
    | some j => modify fun st => let m := st.pm; let st := { st with pm := {} }; { st with pm := m.insert e j }
    | none => modify fun st => let p := st.pn; let st := { st with pn := {} }; { st with pn := p.insert e }
    return r

/-- One node's translation: a pure node's image from `trP`, typed in the translation context's U context `c` by one
`check` (its premises are its typing's, `TrP.trK`; `check` answers a subterm met under other binders once, `lowerPair`);
any other node by `trCase`. -/
def trNode (cx : TCx) (rec : Nat → Nat → TM Nat) (t e : Nat) : TM Nat := do
  let c ← ucx t
  if let some j ← trP cx M.depth e then
    let _ ← u (M.check cx.u M.depth c j)
    return j
  trCase cx rec t c (← snode e)

/-- The loose variables of source id `i` as bits `1..` and a projection below it as bit 0, memoized in `msk`. A
heuristic: it only picks the lowering `slowerGo` then checks. -/
def smaskGo (s : SStore) (i : Nat) : StateM (Std.HashMap Nat Nat) Nat := do
  if let some m := (← get)[i]? then return m
  let m ← match s.nodes[i]? with
    | some (.bvar b) => pure (1 <<< (b + 1))
    | some (.app f a) => if hb : f < i ∧ a < i then do pure ((← smaskGo s f) ||| (← smaskGo s a)) else pure 1
    | some (.lam _ t b _) | some (.pi _ t b _) =>
      if hb : t < i ∧ b < i then do
        let mb ← smaskGo s b
        pure ((← smaskGo s t) ||| ((mb >>> 2) <<< 1) ||| (mb % 2))
      else pure 1
    | some (.letE _ t w b _) =>
      if hb : t < i ∧ w < i ∧ b < i then do
        let mb ← smaskGo s b
        pure ((← smaskGo s t) ||| (← smaskGo s w) ||| ((mb >>> 2) <<< 1) ||| (mb % 2))
      else pure 1
    | some (.proj _ _ x) => if hb : x < i then do pure ((← smaskGo s x) ||| 1) else pure 1
    | _ => pure 0
  modify fun mm => mm.insert i m
  return m
termination_by i
decreasing_by all_goals omega

def smask (e : Nat) : TM Nat := modifyGet fun st =>
  let mk := st.msk
  let st := { st with msk := {} }
  let (m, mk) := (smaskGo st.src e).run mk
  (m, { st with msk := mk })

/-- Translation context `t`, `k` binders out. -/
def parentOf (tc : Array (Nat × Nat × Nat)) : Nat → Nat → Option Nat
  | 0, t => some t
  | k + 1, t =>
    if t = 0 then none else
    match tc[t]? with
    | some (p, _, _) => if p < t then parentOf tc k p else none
    | none => none

/-- Source id `e` lowered by `k` (`slowerGo`): `liftE k (tm j) 0 = tm e`. -/
def lowerT (k e : Nat) : TM (Option Nat) := fun ts =>
  let s := ts.src
  let l := ts.lowM
  let ts := { ts with src := {}, lowM := {} }
  match (slowerGo k e 0).run (s, {}, l) with
  | .ok o (s', _, l') => .ok o { ts with src := s', lowM := l' }
  | .error _ (s', _, l') => .error "source store: lower" { ts with src := s', lowM := l' }

/-- A node whose innermost `k` binders it does not use is the lift of a term one context out
(`k` binders up), so it is translated there once and its image lifted. The lifted copies a `let` substitution makes
under binders (`sinst`) then share one translation, as lean4lean's cache answers a shared copy at its root. `none`:
no lowering applies. The mask's bit 0 (a projection below) does not gate: `trLow` runs only under `cl`
(`trOne`), where `trK_weakK` covers projections. -/
def trLow (rec : Nat → Nat → TM Nat) (t e : Nat) : TM (Option Nat) := do
  let m ← smask e
  let k := Hx.tz (m >>> 1)
  if m >>> 1 ≠ 0 ∧ 0 < k then
    match parentOf (← get).tc k t with
    | some to =>
      match ← lowerT k e with
      | some e' =>
        let img ← rec to e'
        let r ← u (M.lift k img 0)
        pure (some r)
      | none => pure none
    | none => pure none
  else pure none

/-- One node's image: lowered (`trLow`) when it applies, else `trNode`. -/
def trOne (cx : TCx) (rec : Nat → Nat → TM Nat) (t e : Nat) : TM Nat := do
  match ← (if cx.cl then trLow rec t e else pure none) with
  | some r => pure r
  | none => trNode cx rec t e

/-- `TrK`'s image of source id `e` in translation context `t`, its premises checked (`trKG`'s cases). -/
def tr (cx : TCx) : Nat → Nat → Nat → TM Nat
  | 0, _, _ => throw "translation depth"
  | n + 1, t, e => do
    if let some j := (← get).memo[(t, e)]? then return j
    let j ← trOne cx (tr cx n) t e
    modify fun st => let m := st.memo; let st := { st with memo := {} }; { st with memo := m.insert (t, e) j }
    return j

/-- `TM.tr` reads the checker's environment through its constants only (`litK`, `typeOfEnvV`): two translation contexts
whose environments hold the same constants run alike. The sweep's environment holds the core's equations and the
walk's constants; the walk's chain environment holds every equation, and Spec's judgments are about that one. -/
theorem tr_congr (cx : TCx) {env' : VEnv} (h : env'.constants = cx.env.constants) :
    ∀ n t e, tr { cx with env := env' } n t e = tr cx n t e := by
  have hl : ∀ s, litK env' s = litK cx.env s := fun s => by simp only [litK, strConstB, h]
  have ht : ∀ sm, typeOfEnvV sm env' = typeOfEnvV sm cx.env := fun sm => by funext c; simp only [typeOfEnvV, h]
  have hH : ∀ c e T, hasType { cx with env := env' } c e T = hasType cx c e T := fun _ _ _ => rfl
  have hI : ∀ c k fn np e' ls ps lsE,
      projImg { cx with env := env' } c k fn np e' ls ps lsE = projImg cx c k fn np e' ls ps lsE :=
    fun _ _ _ _ _ _ _ _ => rfl
  have hS : ∀ S c i e' ls ps lsE, projSite { cx with env := env' } S c i e' ls ps lsE = projSite cx S c i e' ls ps lsE :=
    fun _ _ _ _ _ _ _ => rfl
  have hc : ∀ rec t c nd, trCase { cx with env := env' } rec t c nd = trCase cx rec t c nd := by
    intro rec t c nd
    cases nd <;> first
      | (simp only [trCase, hl, ht, hH, hS]; done)
      | (rename_i l; cases l <;> simp only [trCase, hl, ht, hH, hS])
  have hp : ∀ n e, trP { cx with env := env' } n e = trP cx n e := by
    intro n
    induction n with
    | zero => intro e; rfl
    | succ n ih =>
      have ih' : trP { cx with env := env' } n = trP cx n := funext ih
      intro e; simp only [trP, trPNode, ih', hc]
  intro n
  induction n with
  | zero => intro t e; rfl
  | succ n ih =>
    have ih' : tr { cx with env := env' } n = tr cx n := funext fun t => funext fun e => ih t e
    intro t e
    simp only [tr, trOne, trNode, hc, hp, ih']

/-- The ghost environment is never read: the run is the same whatever `genv` is. -/
theorem tr_genv (cx : TCx) (g : VEnv) : ∀ n t e, tr { cx with genv := g } n t e = tr cx n t e := by
  have hc : ∀ rec t c nd, trCase { cx with genv := g } rec t c nd = trCase cx rec t c nd := fun _ _ _ _ => rfl
  have hp : ∀ n e, trP { cx with genv := g } n e = trP cx n e := by
    intro n
    induction n with
    | zero => intro e; rfl
    | succ n ih =>
      have ih' : trP { cx with genv := g } n = trP cx n := funext ih
      intro e; simp only [trP, trPNode, ih', hc]
  intro n
  induction n with
  | zero => intro t e; rfl
  | succ n ih =>
    have ih' : tr { cx with genv := g } n = tr cx n := funext fun t => funext fun e => ih t e
    intro t e
    simp only [tr, trOne, trNode, hc, hp, ih']

end TM
end Sgcheck.U
