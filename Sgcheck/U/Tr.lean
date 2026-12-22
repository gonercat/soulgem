module

public import Sgcheck.U.Check
public import Sgcheck.U.SrcLow
public import Sgcheck.U.Meta
public import Examples.Checker.TrKB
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
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # `TrK` on store ids, its premises asked of the untyped checker -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK Soulgem.Checker

/-- What the translator reads: `TrK`'s parameters and the checker's environment. -/
structure TCx where
  look : Name → Option (List Name × Expr)
  kv : RecView
  env : VEnv
  genv : VEnv := env
  recs : List RBlock
  Us : List Name
  natRec : Bool
  u : Cx
  cl : Bool := false

/-- Every answer `TM.tr` reads from `a` is `b`'s (constants' types, the literal constants). -/
structure EnvLE (a b : VEnv) : Prop where
  cons : ∀ {c ci}, a.constants c = some ci → b.constants c = some ci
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
  tc : Array (Nat × Nat × Nat) := #[(0, 0, 0)]
  tcIds : Std.HashMap (Nat × Nat) Nat := {}
  tcG : Array (List Expr) := #[[]]
  memo : Std.HashMap (Nat × Nat) Nat := {}
  pm : Std.HashMap Nat Nat := {}
  fns : Std.HashMap (Name × Nat × Nat) Nat := {}
  lowM : Std.HashMap (Nat × Nat × Nat) Nat := {}
  msk : Std.HashMap Nat Nat := {}
  pn : Std.HashSet Nat := {}

abbrev TM := EStateM String TSt

namespace TM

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

/-- The expression of source id `i`. -/
def srcE (i : Nat) : TM Expr := do
  match (← get).src.exprOf i with
  | some e => pure e
  | none => throw s!"no source expression {i}"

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

/-- the number of binders of translation context `t` (its variable's level plus one). -/
def tdepth (t : Nat) : TM Nat := do
  if t = 0 then return 0
  match ← u (M.node (← ucx t)) with
  | .fvar l _ => return l + 1
  | _ => throw s!"translation context {t}: no variable"

/-- the context variables of translation context `t`, innermost first. -/
def tcXs (tc : Array (Nat × Nat × Nat)) (t : Nat) : Array Nat := go tc.size t #[]
where
  go : Nat → Nat → Array Nat → Array Nat
    | 0, _, acc => acc
    | f + 1, t, acc =>
      if t = 0 then acc else
      match tc[t]? with
      | some (p, _, x) => if p < t then go f p (acc.push x) else acc
      | none => acc

def xsOf (t : Nat) : TM (Array Nat) := return tcXs (← get).tc t

/-- A new context for the binder `sid` with image `img` (its variable at the context's depth). -/
def pushNew (t sid img : Nat) : TM Nat := do
  let c ← u (M.intern (.fvar (← tdepth t) img))
  let e ← srcE sid
  addCtx t sid c (e :: ((← get).tcG[t]?.getD []))

/-- The translation context `sid :: t`, whose binder's image is `img`. -/
def pushT (t sid img : Nat) : TM Nat := do
  let st ← get
  match st.tcIds[(t, sid)]? with
  | some j =>
    if h : j < st.tc.size then
      let q := st.tc[j]'h
      if q.1 = t ∧ q.2.1 = sid then pure j else pushNew t sid img
    else pushNew t sid img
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

def fnId (key : Name × Nat × Nat) (fn : Unit → VExpr) : TM Nat := do
  if let some j := (← get).fns[key]? then return j
  let j ← u (M.ofV (fn ()))
  modify fun st => let m := st.fns; let st := { st with fns := {} }; { st with fns := m.insert key j }
  return j

def projFuel : Nat := 4096

def hasType (cx : TCx) (c e T : Nat) : TM Bool := do
  let eT ← u (M.check cx.u M.depth c e)
  u (M.defeq cx.u M.depth c eT T)

def projLevelsOK (fn : VExpr) (lsE : List VLevel) : Bool :=
  decide (normLvE ((normLvE fn).instL (lsE.map Soulgem.SpecK.NatOps.lnorm)) = normLvE (fn.instL lsE))

def projFnOK (fn : VExpr) (ls lsE : List VLevel) : Bool :=
  if ls.isEmpty then levelsWFB 0 fn else projLevelsOK fn lsE

def projFn (key : Name × Nat × Nat) (fn : VExpr) (ls lsE : List VLevel) : TM Nat := do
  if projFnOK fn ls lsE then u (M.instL ls (← fnId key fun _ => fn))
  else u (M.ofV (fn.instL lsE))

def projImg (cx : TCx) (c : Nat) (key : Name × Nat × Nat) (fn : VExpr) (needsProof : Bool) (e' : Nat)
    (ls : List VLevel) (ps : List Nat) (lsE : List VLevel) : TM Nat := do
  let isProof (A : Nat) : TM Bool := do hasType cx c A (← u (M.intern (.sort .zero)))
  let img ← appBetaI (← projFn key fn ls lsE) (ps ++ [e'])
  unless (← u (M.rng img)) = 0 do throw "proj: open image"
  let A ← u (M.check cx.u M.depth c img)
  if needsProof then unless ← isProof A do throw "proj: a proof site's field is not a proof"
  pure img

def projSite (kp : Soulgem.Spec.KProfile) (cx : TCx) (S : Name) (c i e' : Nat) (ls : List VLevel) (ps : List Nat) (lsE : List VLevel) : TM Nat := do
  match siteOf kp cx.kv.core cx.recs S with
  | some st =>
    unless i < st.nfields ∧ ls.length = st.uvars ∧ ps.length = st.nparams do throw "proj: site shape"
    unless levelsWFB cx.Us.length ((st.fn kp i).instL lsE) do throw "proj: site function levels"
    projImg cx c (S, i, 0) (st.fn kp i) (st.needsProof kp) e' ls ps lsE
  | none => match siteOfAll kp cx.kv.core cx.recs S with
    | some (.inr s) =>
      unless i < s.nfields ∧ ls.length = s.uvars ∧ ps.length = s.nparams + s.nidx do
        throw "proj: member site shape"
      unless levelsWFB cx.Us.length ((s.fn kp i).instL lsE) do throw "proj: member function levels"
      projImg cx c (S, i, 1) (s.fn kp i) (s.needsProof kp) e' ls ps lsE
    | _ => throw s!"proj: {S} has no site"

def trCase (kp : Soulgem.Spec.KProfile) (cx : TCx) (rec : Nat → Nat → TM Nat) (t c : Nat) : SNode → TM Nat
  | .bvar i => do
    unless i < (← gk t).length do throw s!"loose bvar {i}"
    match (← xsOf t)[i]? with
    | some x => pure x
    | none => throw s!"loose bvar {i}"
  | .sort l => match VLevel.ofLevel cx.Us l with
    | some l' => u (M.intern (.sort l'))
    | none => throw "sort: a level parameter not declared"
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
    let _ ← u (M.check cx.u M.depth c j)
    pure j
  | .lam _ ty b _ => do
    let t' ← rec t ty
    let _ ← u (M.checkSort cx.u M.depth c t')
    let b' ← rec (← pushT t ty t') b
    u (M.intern (.lam t' (← u (M.absAt b' (← tdepth t)))))
  | .pi _ ty b _ => do
    let t' ← rec t ty
    let _ ← u (M.checkSort cx.u M.depth c t')
    let t₁ ← pushT t ty t'
    let b' ← rec t₁ b
    let _ ← u (M.checkSort cx.u M.depth (← ucx t₁) b')
    u (M.intern (.pi t' (← u (M.absAt b' (← tdepth t)))))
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
  | .lit (.byteArrayVal _) => throw "byte array literal"
  | .proj S i x => do
    let e' ← rec t x
    let Γk ← gk t
    let typeOf := typeOfEnvV cx.kv.small cx.env
    let site := siteInfo kp cx.kv.core cx.recs
    let xE ← srcE x
    let some Tk := inferK cx.look cx.kv typeOf site projFuel Γk xE | throw "proj: inferK"
    let some T := whnfK cx.look cx.kv typeOf site projFuel Γk Tk | throw "proj: whnfK"
    let Timg ← rec t (← ofE T)
    let .const _ usT := T.getAppFn | throw "proj: the major's type head"
    let some usE := usT.mapM (VLevel.ofLevel cx.Us) | throw "proj: a level parameter not declared"
    let lsE := padL cx.kv.small S .zero usE
    let (h, ps) ← u (M.spine Timg)
    let .const S' ls ← u (M.node h) | throw "proj: the major's type is not a constant application"
    unless S' = S do throw "proj: the major's type is another structure"
    let _ ← u (M.checkSort cx.u M.depth c Timg)
    unless ← hasType cx c e' Timg do throw "proj: major type mismatch"
    projSite kp cx S c i e' ls ps lsE

def trPNode (kp : Soulgem.Spec.KProfile) (cx : TCx) (rec : Nat → TM (Option Nat)) : SNode → TM (Option Nat)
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
  | x => do return some (← trCase kp cx (fun _ _ => throw "unreachable") 0 0 x)

def trP (kp : Soulgem.Spec.KProfile) (cx : TCx) : Nat → Nat → TM (Option Nat)
  | 0, _ => pure none
  | n + 1, e => do
    if let some j := (← get).pm[e]? then return some j
    if (← get).pn.contains e then return none
    let r ← trPNode kp cx (trP kp cx n) (← snode e)
    match r with
    | some j => modify fun st => let m := st.pm; let st := { st with pm := {} }; { st with pm := m.insert e j }
    | none => modify fun st => let p := st.pn; let st := { st with pn := {} }; { st with pn := p.insert e }
    return r

def trNode (kp : Soulgem.Spec.KProfile) (cx : TCx) (rec : Nat → Nat → TM Nat) (t e : Nat) : TM Nat := do
  let c ← ucx t
  if let some j ← trP kp cx M.depth e then
    let j ← if (← u (M.rng j)) = 0 then pure j else u (M.openL j (← xsOf t))
    let _ ← u (M.check cx.u M.depth c j)
    return j
  trCase kp cx rec t c (← snode e)

def smaskGo (s : SStore) (i : Nat) : StateM (Std.HashMap Nat Nat) Nat := do
  if let some m := (← get)[i]? then return m
  let m ← match s.nodes[i]? with
    | some (.bvar b) => pure (1 <<< (b + 1))
    | some (.app f a) => if _hb : f < i ∧ a < i then do pure ((← smaskGo s f) ||| (← smaskGo s a)) else pure 1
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

def parentOf (tc : Array (Nat × Nat × Nat)) : Nat → Nat → Option Nat
  | 0, t => some t
  | k + 1, t =>
    if t = 0 then none else
    match tc[t]? with
    | some (p, _, _) => if p < t then parentOf tc k p else none
    | none => none

def lowerT (k e : Nat) : TM (Option Nat) := fun ts =>
  let s := ts.src
  let l := ts.lowM
  let ts := { ts with src := {}, lowM := {} }
  match (slowerGo k e 0).run (s, {}, l) with
  | .ok o (s', _, l') => .ok o { ts with src := s', lowM := l' }
  | .error _ (s', _, l') => .error "source store: lower" { ts with src := s', lowM := l' }

def trLow (rec : Nat → Nat → TM Nat) (t e : Nat) : TM (Option Nat) := do
  let m ← smask e
  let k := Hx.tz (m >>> 1)
  if m >>> 1 ≠ 0 ∧ 0 < k then
    match parentOf (← get).tc k t with
    | some to =>
      match ← lowerT k e with
      | some e' =>
        let img ← rec to e'
        pure (some img)
      | none => pure none
    | none => pure none
  else pure none

def trOne (kp : Soulgem.Spec.KProfile) (cx : TCx) (rec : Nat → Nat → TM Nat) (t e : Nat) : TM Nat := do
  match ← (if cx.cl then trLow rec t e else pure none) with
  | some r => pure r
  | none => trNode kp cx rec t e

def tr (kp : Soulgem.Spec.KProfile) (cx : TCx) : Nat → Nat → Nat → TM Nat
  | 0, _, _ => throw "translation depth"
  | n + 1, t, e => do
    if let some j := (← get).memo[(t, e)]? then return j
    let j ← trOne kp cx (tr kp cx n) t e
    modify fun st => let m := st.memo; let st := { st with memo := {} }; { st with memo := m.insert (t, e) j }
    return j

theorem tr_congr {kp : Soulgem.Spec.KProfile} (cx : TCx) {env' : VEnv} (h : env'.constants = cx.env.constants) :
    ∀ n t e, tr kp { cx with env := env' } n t e = tr kp cx n t e := by
  have hl : ∀ s, litK env' s = litK cx.env s := fun s => by simp only [litK, strConstB, h]
  have ht : ∀ sm, typeOfEnvV sm env' = typeOfEnvV sm cx.env := fun sm => by funext c; simp only [typeOfEnvV, h]
  have hH : ∀ c e T, hasType { cx with env := env' } c e T = hasType cx c e T := fun _ _ _ => rfl
  have hI : ∀ c k fn np e' ls ps lsE,
      projImg { cx with env := env' } c k fn np e' ls ps lsE = projImg cx c k fn np e' ls ps lsE :=
    fun _ _ _ _ _ _ _ _ => rfl
  have hS : ∀ S c i e' ls ps lsE, projSite kp { cx with env := env' } S c i e' ls ps lsE = projSite kp cx S c i e' ls ps lsE :=
    fun _ _ _ _ _ _ _ => rfl
  have hc : ∀ rec t c nd, trCase kp { cx with env := env' } rec t c nd = trCase kp cx rec t c nd := by
    intro rec t c nd
    cases nd <;> first
      | (simp only [trCase, hl, ht, hH, hS]; done)
      | (rename_i l; cases l <;> simp only [trCase, hl, ht, hH, hS])
  have hp : ∀ n e, trP kp { cx with env := env' } n e = trP kp cx n e := by
    intro n
    induction n with
    | zero => intro e; rfl
    | succ n ih =>
      have ih' : trP kp { cx with env := env' } n = trP kp cx n := funext ih
      intro e; simp only [trP, trPNode, ih', hc]
  intro n
  induction n with
  | zero => intro t e; rfl
  | succ n ih =>
    have ih' : tr kp { cx with env := env' } n = tr kp cx n := funext fun t => funext fun e => ih t e
    intro t e
    simp only [tr, trOne, trNode, hc, hp, ih']

theorem tr_genv {kp : Soulgem.Spec.KProfile} (cx : TCx) (g : VEnv) : ∀ n t e, tr kp { cx with genv := g } n t e = tr kp cx n t e := by
  have hc : ∀ rec t c nd, trCase kp { cx with genv := g } rec t c nd = trCase kp cx rec t c nd := fun _ _ _ _ => rfl
  have hp : ∀ n e, trP kp { cx with genv := g } n e = trP kp cx n e := by
    intro n
    induction n with
    | zero => intro e; rfl
    | succ n ih =>
      have ih' : trP kp { cx with genv := g } n = trP kp cx n := funext ih
      intro e; simp only [trP, trPNode, ih', hc]
  intro n
  induction n with
  | zero => intro t e; rfl
  | succ n ih =>
    have ih' : tr kp { cx with genv := g } n = tr kp cx n := funext fun t => funext fun e => ih t e
    intro t e
    simp only [tr, trOne, trNode, hc, hp, ih']

end TM
end Sgcheck.U
