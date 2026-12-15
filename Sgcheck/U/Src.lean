import Soulgem.SpecK.Defs
import Sgcheck.U.Store

/-! # The source store: kernel `Expr` nodes over child ids (c34u design, log 4)

The export's expression records are already hash-consed: record `i` is a constructor over records below `i`. The
decoder keeps them as `SNode`s beside the `Expr`s it builds (`Dec.snodes`, `Dec.exprs`), so record `i` denotes
`exprs[i]` by construction. The translator appends derived terms (a `let` body after substitution, a projection's
major type) and memoizes its images by (context, id); interning gives equal derived terms one id, so a repeated
projection type is translated once (the Init OOM, log 2).

As in `Store`, soundness never reads the hash map: `intern` re-checks a hit against the node array. -/

namespace Sgcheck.U
open Lean Soulgem.SpecK

/-! ## Decidable equality where core gives only `BEq` -/

def levelDecEq : (a b : Level) → Decidable (a = b)
  | .zero, .zero => isTrue rfl
  | .succ a, .succ b => match levelDecEq a b with
    | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse fun e => h (Level.succ.inj e)
  | .max a b, .max c d => match levelDecEq a c, levelDecEq b d with
    | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
    | isFalse h, _ => isFalse fun e => h (Level.max.inj e).1
    | _, isFalse h => isFalse fun e => h (Level.max.inj e).2
  | .imax a b, .imax c d => match levelDecEq a c, levelDecEq b d with
    | isTrue h, isTrue h' => isTrue (h ▸ h' ▸ rfl)
    | isFalse h, _ => isFalse fun e => h (Level.imax.inj e).1
    | _, isFalse h => isFalse fun e => h (Level.imax.inj e).2
  | .param a, .param b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => h (Level.param.inj e)
  | .mvar a, .mvar b =>
    if h : a.name = b.name then isTrue (by cases a; cases b; cases h; rfl)
    else isFalse fun e => h (by cases e; rfl)
  | .zero, .succ _ | .zero, .max .. | .zero, .imax .. | .zero, .param _ | .zero, .mvar _
  | .succ _, .zero | .succ _, .max .. | .succ _, .imax .. | .succ _, .param _ | .succ _, .mvar _
  | .max .., .zero | .max .., .succ _ | .max .., .imax .. | .max .., .param _ | .max .., .mvar _
  | .imax .., .zero | .imax .., .succ _ | .imax .., .max .. | .imax .., .param _ | .imax .., .mvar _
  | .param _, .zero | .param _, .succ _ | .param _, .max .. | .param _, .imax .. | .param _, .mvar _
  | .mvar _, .zero | .mvar _, .succ _ | .mvar _, .max .. | .mvar _, .imax .. | .mvar _, .param _ =>
    isFalse Level.noConfusion

instance : DecidableEq Level := levelDecEq

instance : DecidableEq Literal := fun a b => match a, b with
  | .natVal m, .natVal n => if h : m = n then isTrue (h ▸ rfl) else isFalse fun e => h (Literal.natVal.inj e)
  | .strVal s, .strVal t => if h : s = t then isTrue (h ▸ rfl) else isFalse fun e => h (Literal.strVal.inj e)
  | .natVal _, .strVal _ | .strVal _, .natVal _ => isFalse Literal.noConfusion

instance : DecidableEq BinderInfo := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse BinderInfo.noConfusion

/-- A kernel expression constructor over child ids. -/
inductive SNode where
  | bvar (i : Nat)
  | sort (u : Level)
  | const (c : Name) (us : List Level)
  | app (f a : Nat)
  | lam (x : Name) (t b : Nat) (bi : BinderInfo)
  | pi (x : Name) (t b : Nat) (bi : BinderInfo)
  | letE (x : Name) (t v b : Nat) (nd : Bool)
  | lit (l : Literal)
  | proj (S : Name) (i : Nat) (e : Nat)
  deriving DecidableEq, Hashable, Inhabited

/-- Every child id is below `n`. -/
def SNode.Below (n : Nat) : SNode → Prop
  | .app f a | .lam _ f a _ | .pi _ f a _ => f < n ∧ a < n
  | .letE _ t v b _ => t < n ∧ v < n ∧ b < n
  | .proj _ _ e => e < n
  | _ => True

/-- Entry `i` of a table of expressions: the decoder's `Array`, the source store's `TArr`. -/
@[inline] def tmOfE {C : Type} {dom : C → Nat → Prop} [GetElem? C Nat Expr dom] (v : C) (i : Nat) : Expr :=
  v[i]?.getD default

/-- The expression a node denotes, its children read from `v`. -/
def SNode.denote {C : Type} {dom : C → Nat → Prop} [GetElem? C Nat Expr dom] (v : C) : SNode → Expr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (tmOfE v f) (tmOfE v a)
  | .lam x t b bi => .lam x (tmOfE v t) (tmOfE v b) bi
  | .pi x t b bi => .forallE x (tmOfE v t) (tmOfE v b) bi
  | .letE x t w b nd => .letE x (tmOfE v t) (tmOfE v w) (tmOfE v b) nd
  | .lit l => .lit l
  | .proj S i e => .proj S i (tmOfE v e)

/-- The loose-variable range of a node, its children's read from `r`. -/
def SNode.range {C : Type} {dom : C → Nat → Prop} [GetElem? C Nat Nat dom] (r : C) : SNode → Nat
  | .bvar i => i + 1
  | .sort _ | .const .. | .lit _ => 0
  | .app f a => max (r[f]?.getD 0) (r[a]?.getD 0)
  | .lam _ t b _ | .pi _ t b _ => max (r[t]?.getD 0) (r[b]?.getD 0 - 1)
  | .letE _ t w b _ => max (max (r[t]?.getD 0) (r[w]?.getD 0)) (r[b]?.getD 0 - 1)
  | .proj _ _ e => r[e]?.getD 0

/-- A table whose top is empty reads as its base (the source store as the decoder hands it over). -/
theorem TArr.getElem?_base {α : Type} (a : Array α) (i : Nat) : (⟨a, #[]⟩ : TArr α)[i]? = a[i]? := by
  rw [TArr.getElem?_def]
  simp only [TArr.get?]
  split
  · rfl
  · rename_i h
    simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem TArr.exists_of_lt {α : Type} {a : TArr α} {i : Nat} (h : i < a.size) : ∃ x, a[i]? = some x := by
  rw [TArr.getElem?_def]
  cases a with
  | mk b t =>
    simp only [TArr.get?, TArr.size] at h ⊢
    split
    · exact ⟨_, Array.getElem?_eq_getElem ‹_›⟩
    · exact ⟨_, Array.getElem?_eq_getElem (by omega)⟩

theorem TArr.getElem?_eq_getElem {α : Type} {a : TArr α} {i : Nat} (h : i < a.size) : a[i]? = some a[i] := by
  rw [TArr.getElem?_def]
  cases a with
  | mk b t =>
    simp only [TArr.size] at h
    show (if i < b.size then b[i]? else t[i - b.size]?) =
      some (if hb : i < b.size then b[i] else t[i - b.size]'(by omega))
    by_cases hb : i < b.size
    · rw [if_pos hb, dif_pos hb, Array.getElem?_eq_getElem hb]
    · rw [if_neg hb, dif_neg hb, Array.getElem?_eq_getElem (by omega)]

theorem tmOfE_base (a : Array Expr) (i : Nat) : tmOfE (⟨a, #[]⟩ : TArr Expr) i = tmOfE a i := by
  simp only [tmOfE, TArr.getElem?_base]

theorem SNode.denote_base (a : Array Expr) (x : SNode) : x.denote (⟨a, #[]⟩ : TArr Expr) = x.denote a := by
  cases x <;> simp only [SNode.denote, tmOfE_base]

theorem SNode.range_base (a : Array Nat) (x : SNode) : x.range (⟨a, #[]⟩ : TArr Nat) = x.range a := by
  cases x <;> simp only [SNode.range, TArr.getElem?_base]

/-- The node of an expression whose children have ids `f`, `a`, ... (the decoder's records; `none` for `mdata`,
`fvar`, `mvar`, which the export never writes). The three tables are two-level (`TArr`, as `Store`'s): the decoder's
records are the base, the derived nodes of a declaration the top, so a push or a cut on a store that another value
still holds copies the top only (a nested row's stated types copied the 107M-entry base twice: mbo log 6). -/
structure SStore where
  nodes : TArr SNode := {}
  v : TArr Expr := {}
  r : TArr Nat := {}
  ids : Std.HashMap SNode Nat := {}

namespace SStore

@[inline] def size (s : SStore) : Nat := s.nodes.size
@[inline] def tm (s : SStore) (i : Nat) : Expr := tmOfE s.v i
@[inline] def rng (s : SStore) (i : Nat) : Nat := s.r[i]?.getD 0

/-- Append `x`; `share` also records it for `intern` (the decoder's records need not: the export shares them). -/
@[inline] def push (s : SStore) (x : SNode) (share : Bool := true) : SStore × Nat :=
  -- fields taken apart first, as `Store.push` (log 5)
  match s with
  | ⟨nodes, v, r, ids⟩ =>
    let n := nodes.size
    let d := x.denote v
    let k := x.range r
    (⟨nodes.push x, v.push d, r.push k, if share then ids.insert x n else ids⟩, n)

/-- The id of `x`: an existing node equal to it, else a new one. -/
def intern (s : SStore) (x : SNode) : SStore × Nat :=
  match s.ids[x]? with
  | some j => if s.nodes[j]? = some x then (s, j) else s.push x
  | none => s.push x

/-- Drop the ids at or above `n` and their hash entries; the arrays shrink in place (`s` is taken apart, as in
`push`). The sweep truncates to the store it walks from after each declaration: a derived node (a `let` body after
substitution, a projection's major type) is read only through the translator's memo and contexts, which `fresh`
resets, so no id at or above `n` is read again. -/
def truncate (s : SStore) (n : Nat) : SStore :=
  match s with
  | ⟨nodes, v, r, ids⟩ => Id.run do
    let mut ids := ids
    for k in [n:nodes.size] do
      if let some x := nodes[k]? then
        if ids[x]? == some k then ids := ids.erase x
    return ⟨nodes.shrink n, v.shrink n, r.shrink n, ids⟩

/-- The ids of an expression built outside the store (a projection's major type), interned bottom-up. -/
def ofEGo : Expr → EStateM Unit SStore Nat
  | .bvar i => mk (.bvar i)
  | .sort u => mk (.sort u)
  | .const c us => mk (.const c us)
  | .app f a => do let f' ← ofEGo f; let a' ← ofEGo a; mk (.app f' a')
  | .lam x t b bi => do let t' ← ofEGo t; let b' ← ofEGo b; mk (.lam x t' b' bi)
  | .forallE x t b bi => do let t' ← ofEGo t; let b' ← ofEGo b; mk (.pi x t' b' bi)
  | .letE x t w b nd => do let t' ← ofEGo t; let w' ← ofEGo w; let b' ← ofEGo b; mk (.letE x t' w' b' nd)
  | .lit l => mk (.lit l)
  | .proj S i e => do let e' ← ofEGo e; mk (.proj S i e')
  | .fvar _ | .mvar _ | .mdata .. => throw ()
where mk (x : SNode) : EStateM Unit SStore Nat := fun s => let (s', j) := s.intern x; .ok j s'

/-- `ofEGo` run; the store comes back either way (`none`: an fvar, mvar or mdata). -/
def ofE (s : SStore) (e : Expr) : Option Nat × SStore :=
  match (ofEGo e).run s with
  | .ok j s' => (some j, s')
  | .error _ s' => (none, s')

end SStore

/-! ## `liftE` and `instE` on ids, memoized per call by (id, cutoff) -/

/-- As `Ops.MS`: the store, the call's memo, its `liftE` memo by (amount, id, cutoff); `EStateM` keeps the store on
failure. -/
abbrev SMS := SStore × Std.HashMap (Nat × Nat) Nat × Std.HashMap (Nat × Nat × Nat) Nat

abbrev SOpM := EStateM Unit SMS

@[inline] def smk (x : SNode) : SOpM Nat := fun (s, m, l) => let (s', j) := s.intern x; .ok j (s', m, l)

/-- As `Ops.rd`: a read without a second reference to the state. -/
@[inline] def srd {α : Type} (f : SMS → α) : SOpM α := fun st => .ok (f st) st

/-- `liftE n e k` of id `i`. -/
def sliftGo (n : Nat) (i k : Nat) : SOpM Nat := do
  if (← srd (·.1.rng i)) ≤ k then return i
  if let some j := (← srd (·.2.2[(n, i, k)]?)) then return j
  let j ← match (← srd (·.1.nodes[i]?)) with
    | some (.bvar b) => smk (.bvar (if b < k then b else b + n))
    | some (.app f a) =>
      if hb : f < i ∧ a < i then do smk (.app (← sliftGo n f k) (← sliftGo n a k)) else throw ()
    | some (.lam x t b bi) =>
      if hb : t < i ∧ b < i then do smk (.lam x (← sliftGo n t k) (← sliftGo n b (k + 1)) bi) else throw ()
    | some (.pi x t b bi) =>
      if hb : t < i ∧ b < i then do smk (.pi x (← sliftGo n t k) (← sliftGo n b (k + 1)) bi) else throw ()
    | some (.letE x t w b nd) =>
      if hb : t < i ∧ w < i ∧ b < i then do
        smk (.letE x (← sliftGo n t k) (← sliftGo n w k) (← sliftGo n b (k + 1)) nd)
      else throw ()
    | some (.proj S f e) => if hb : e < i then do smk (.proj S f (← sliftGo n e k)) else throw ()
    | some (.sort _) | some (.const ..) | some (.lit _) => pure i
    | none => throw ()
  modify fun (s, m, l) => (s, m, l.insert (n, i, k) j)
  return j
termination_by i
decreasing_by all_goals omega

/-- `instE.go v` of id `i` at cutoff `k`: variable `k` replaced by `liftE k v`. -/
def sinstGo (v : Nat) (i k : Nat) : SOpM Nat := do
  if (← srd (·.1.rng i)) ≤ k then return i
  if let some j := (← srd (·.2.1[(i, k)]?)) then return j
  let j ← match (← srd (·.1.nodes[i]?)) with
    | some (.bvar b) =>
      if b < k then pure i
      else if b = k then sliftGo k v 0
      else smk (.bvar (b - 1))
    | some (.app f a) =>
      if hb : f < i ∧ a < i then do smk (.app (← sinstGo v f k) (← sinstGo v a k)) else throw ()
    | some (.lam x t b bi) =>
      if hb : t < i ∧ b < i then do smk (.lam x (← sinstGo v t k) (← sinstGo v b (k + 1)) bi) else throw ()
    | some (.pi x t b bi) =>
      if hb : t < i ∧ b < i then do smk (.pi x (← sinstGo v t k) (← sinstGo v b (k + 1)) bi) else throw ()
    | some (.letE x t w b nd) =>
      if hb : t < i ∧ w < i ∧ b < i then do
        smk (.letE x (← sinstGo v t k) (← sinstGo v w k) (← sinstGo v b (k + 1)) nd)
      else throw ()
    | some (.proj S f e) => if hb : e < i then do smk (.proj S f (← sinstGo v e k)) else throw ()
    | some (.sort _) | some (.const ..) | some (.lit _) => pure i
    | none => throw ()
  modify fun (s, m, l) => (s, m.insert (i, k) j, l)
  return j
termination_by i
decreasing_by all_goals omega

/-- `instE b v` on ids (the `let` rule's body). -/
def SStore.instE (s : SStore) (b v : Nat) : Option Nat × SStore :=
  match (sinstGo v b 0).run (s, {}, {}) with
  | .ok j (s', _) => (some j, s')
  | .error _ (s', _) => (none, s')

/-! ## Specifications -/

namespace SStore

/-- `e` has no loose bound variable at or above `k`. -/
def Cl : Nat → Expr → Prop
  | k, .bvar i => i < k
  | k, .app f a => Cl k f ∧ Cl k a
  | k, .lam _ t b _ => Cl k t ∧ Cl (k + 1) b
  | k, .forallE _ t b _ => Cl k t ∧ Cl (k + 1) b
  | k, .letE _ t v b _ => Cl k t ∧ Cl k v ∧ Cl (k + 1) b
  | k, .mdata _ e => Cl k e
  | k, .proj _ _ e => Cl k e
  | _, _ => True

theorem Cl.mono : ∀ (e : Expr) {k k' : Nat}, Cl k e → k ≤ k' → Cl k' e
  | .bvar _, _, _, h, hk => by simp only [Cl] at h ⊢; omega
  | .app a b, _, _, h, hk => ⟨Cl.mono a h.1 hk, Cl.mono b h.2 hk⟩
  | .lam _ a b _, _, _, h, hk => ⟨Cl.mono a h.1 hk, Cl.mono b h.2 (by omega)⟩
  | .forallE _ a b _, _, _, h, hk => ⟨Cl.mono a h.1 hk, Cl.mono b h.2 (by omega)⟩
  | .letE _ a w b _, _, _, h, hk => ⟨Cl.mono a h.1 hk, Cl.mono w h.2.1 hk, Cl.mono b h.2.2 (by omega)⟩
  | .mdata _ e, _, _, h, hk => Cl.mono e h hk
  | .proj _ _ e, _, _, h, hk => Cl.mono e h hk
  | .fvar _, _, _, _, _ | .mvar _, _, _, _, _ | .sort _, _, _, _, _ | .const .., _, _, _, _ | .lit _, _, _, _, _ => trivial

theorem liftE_cl (n : Nat) : ∀ (e : Expr) {k : Nat}, Cl k e → liftE n e k = e
  | .bvar i, k, h => by simp only [Cl] at h; simp only [liftE, h, ite_true]
  | .app a b, k, h => by simp only [liftE, liftE_cl n a h.1, liftE_cl n b h.2]
  | .lam _ a b _, k, h => by simp only [liftE, liftE_cl n a h.1, liftE_cl n b h.2]
  | .forallE _ a b _, k, h => by simp only [liftE, liftE_cl n a h.1, liftE_cl n b h.2]
  | .letE _ a w b _, k, h => by simp only [liftE, liftE_cl n a h.1, liftE_cl n w h.2.1, liftE_cl n b h.2.2]
  | .mdata _ e, k, h => by simp only [liftE, liftE_cl n e h]
  | .proj _ _ e, k, h => by simp only [liftE, liftE_cl n e h]
  | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const .., _, _ | .lit _, _, _ => by simp only [liftE]

theorem instGo_cl (v : Expr) : ∀ (e : Expr) {k : Nat}, Cl k e → instE.go v e k = e
  | .bvar i, k, h => by simp only [Cl] at h; simp only [instE.go, h, ite_true]
  | .app a b, k, h => by simp only [instE.go, instGo_cl v a h.1, instGo_cl v b h.2]
  | .lam _ a b _, k, h => by simp only [instE.go, instGo_cl v a h.1, instGo_cl v b h.2]
  | .forallE _ a b _, k, h => by simp only [instE.go, instGo_cl v a h.1, instGo_cl v b h.2]
  | .letE _ a w b _, k, h => by simp only [instE.go, instGo_cl v a h.1, instGo_cl v w h.2.1, instGo_cl v b h.2.2]
  | .mdata _ e, k, h => by simp only [instE.go, instGo_cl v e h]
  | .proj _ _ e, k, h => by simp only [instE.go, instGo_cl v e h]
  | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const .., _, _ | .lit _, _, _ => by simp only [instE.go]

/-- The three arrays are one table, and each node reads its children's entries. -/
structure Inv (s : SStore) : Prop where
  vsz : s.v.size = s.nodes.size
  rsz : s.r.size = s.nodes.size
  node : ∀ {i} {x : SNode}, s.nodes[i]? = some x → x.Below i ∧ s.v[i]? = some (x.denote s.v) ∧ s.r[i]? = some (x.range s.r)

/-- `t` extends `s`: its first `s.size` entries are `s`'s. -/
structure Ext (s t : SStore) : Prop where
  size : s.size ≤ t.size
  nodes : ∀ {i}, i < s.size → t.nodes[i]? = s.nodes[i]?
  v : ∀ {i}, i < s.size → t.v[i]? = s.v[i]?
  r : ∀ {i}, i < s.size → t.r[i]? = s.r[i]?

theorem Ext.refl (s : SStore) : Ext s s := ⟨Nat.le_refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem Ext.trans {s t u : SStore} (h : Ext s t) (h' : Ext t u) : Ext s u :=
  ⟨Nat.le_trans h.size h'.size, fun hi => (h'.nodes (Nat.lt_of_lt_of_le hi h.size)).trans (h.nodes hi),
    fun hi => (h'.v (Nat.lt_of_lt_of_le hi h.size)).trans (h.v hi),
    fun hi => (h'.r (Nat.lt_of_lt_of_le hi h.size)).trans (h.r hi)⟩

theorem Ext.tm {s t : SStore} (h : Ext s t) {i : Nat} (hi : i < s.size) : t.tm i = s.tm i := by
  simp only [SStore.tm, tmOfE, h.v hi]

theorem Ext.rng {s t : SStore} (h : Ext s t) {i : Nat} (hi : i < s.size) : t.rng i = s.rng i := by
  simp only [SStore.rng, h.r hi]

theorem Inv.lt {s : SStore} {i : Nat} {x : SNode} (h : s.nodes[i]? = some x) : i < s.size :=
  TArr.lt_size_of_getElem? h

theorem Inv.tm_node {s : SStore} (hs : Inv s) {i : Nat} {x : SNode} (h : s.nodes[i]? = some x) :
    s.tm i = x.denote s.v := by
  simp only [SStore.tm, tmOfE, (hs.node h).2.1, Option.getD_some]

theorem Inv.rng_node {s : SStore} (hs : Inv s) {i : Nat} {x : SNode} (h : s.nodes[i]? = some x) :
    s.rng i = x.range s.r := by
  simp only [SStore.rng, (hs.node h).2.2, Option.getD_some]

/-- Every entry's loose-variable bound is a bound. -/
theorem Inv.cl {s : SStore} (hs : Inv s) : ∀ i, i < s.size → Cl (s.rng i) (s.tm i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨x, hx⟩ : ∃ x, s.nodes[i]? = some x := TArr.exists_of_lt hi
    have hb := (hs.node hx).1
    rw [hs.tm_node hx, hs.rng_node hx]
    cases x with
    | bvar b => simp only [SNode.denote, SNode.range, Cl]; omega
    | sort _ => simp only [SNode.denote, SNode.range, Cl]
    | const _ _ => simp only [SNode.denote, SNode.range, Cl]
    | lit _ => simp only [SNode.denote, SNode.range, Cl]
    | app f a =>
      simp only [SNode.Below] at hb
      have h1 := ih f hb.1 (Nat.lt_trans hb.1 hi)
      have h2 := ih a hb.2 (Nat.lt_trans hb.2 hi)
      simp only [SNode.denote, SNode.range, Cl]
      exact ⟨Cl.mono _ h1 (by simp only [SStore.rng]; omega), Cl.mono _ h2 (by simp only [SStore.rng]; omega)⟩
    | lam _ t b _ | pi _ t b _ =>
      simp only [SNode.Below] at hb
      have h1 := ih t hb.1 (Nat.lt_trans hb.1 hi)
      have h2 := ih b hb.2 (Nat.lt_trans hb.2 hi)
      simp only [SNode.denote, SNode.range, Cl]
      exact ⟨Cl.mono _ h1 (by simp only [SStore.rng]; omega), Cl.mono _ h2 (by simp only [SStore.rng]; omega)⟩
    | letE _ t w b _ =>
      simp only [SNode.Below] at hb
      have h1 := ih t hb.1 (Nat.lt_trans hb.1 hi)
      have h2 := ih w hb.2.1 (Nat.lt_trans hb.2.1 hi)
      have h3 := ih b hb.2.2 (Nat.lt_trans hb.2.2 hi)
      simp only [SNode.denote, SNode.range, Cl]
      exact ⟨Cl.mono _ h1 (by simp only [SStore.rng]; omega), Cl.mono _ h2 (by simp only [SStore.rng]; omega),
        Cl.mono _ h3 (by simp only [SStore.rng]; omega)⟩
    | proj _ _ e =>
      simp only [SNode.Below] at hb
      have h1 := ih e hb (Nat.lt_trans hb hi)
      simp only [SNode.denote, SNode.range, Cl]
      exact Cl.mono _ h1 (by simp only [SStore.rng]; omega)

theorem tmOfE_push (v : Array Expr) (d : Expr) {c i : Nat} (hc : c < i) (hi : i ≤ v.size) :
    tmOfE (v.push d) c = tmOfE v c := by
  simp only [tmOfE, Array.getElem?_push, show c ≠ v.size by omega, ite_false]

theorem denote_push (v : Array Expr) (d : Expr) {i : Nat} {x : SNode} (hb : x.Below i) (hi : i ≤ v.size) :
    x.denote (v.push d) = x.denote v := by
  cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.denote]
  · rw [tmOfE_push v d hb.1 hi, tmOfE_push v d hb.2 hi]
  · rw [tmOfE_push v d hb.1 hi, tmOfE_push v d hb.2 hi]
  · rw [tmOfE_push v d hb.1 hi, tmOfE_push v d hb.2 hi]
  · rw [tmOfE_push v d hb.1 hi, tmOfE_push v d hb.2.1 hi, tmOfE_push v d hb.2.2 hi]
  · rw [tmOfE_push v d hb hi]

theorem range_push (r : Array Nat) (d : Nat) {i : Nat} {x : SNode} (hb : x.Below i) (hi : i ≤ r.size) :
    x.range (r.push d) = x.range r := by
  have key : ∀ c, c < i → (r.push d)[c]?.getD 0 = r[c]?.getD 0 := fun c hc => by
    simp only [Array.getElem?_push, show c ≠ r.size by omega, ite_false]
  cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.range]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2.1, key _ hb.2.2]
  · rw [key _ hb]

theorem tmOfE_pushT (v : TArr Expr) (d : Expr) {c i : Nat} (hc : c < i) (hi : i ≤ v.size) :
    tmOfE (v.push d) c = tmOfE v c := by
  simp only [tmOfE, TArr.getElem?_push, show c ≠ v.size by omega, ite_false]

theorem denote_pushT (v : TArr Expr) (d : Expr) {i : Nat} {x : SNode} (hb : x.Below i) (hi : i ≤ v.size) :
    x.denote (v.push d) = x.denote v := by
  cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.denote]
  · rw [tmOfE_pushT v d hb.1 hi, tmOfE_pushT v d hb.2 hi]
  · rw [tmOfE_pushT v d hb.1 hi, tmOfE_pushT v d hb.2 hi]
  · rw [tmOfE_pushT v d hb.1 hi, tmOfE_pushT v d hb.2 hi]
  · rw [tmOfE_pushT v d hb.1 hi, tmOfE_pushT v d hb.2.1 hi, tmOfE_pushT v d hb.2.2 hi]
  · rw [tmOfE_pushT v d hb hi]

theorem range_pushT (r : TArr Nat) (d : Nat) {i : Nat} {x : SNode} (hb : x.Below i) (hi : i ≤ r.size) :
    x.range (r.push d) = x.range r := by
  have key : ∀ c, c < i → (r.push d)[c]?.getD 0 = r[c]?.getD 0 := fun c hc => by
    simp only [TArr.getElem?_push, show c ≠ r.size by omega, ite_false]
  cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.range]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2.1, key _ hb.2.2]
  · rw [key _ hb]

theorem push_spec {s : SStore} (hs : Inv s) {x : SNode} (hb : x.Below s.size) (sh : Bool) :
    Inv (s.push x sh).1 ∧ (s.push x sh).2 = s.size ∧ Ext s (s.push x sh).1 ∧
      (s.push x sh).1.tm s.size = x.denote s.v := by
  obtain ⟨nodes, v, r, ids⟩ := s
  have hv : v.size = nodes.size := hs.vsz
  have hr : r.size = nodes.size := hs.rsz
  have hb' : x.Below nodes.size := hb
  have hd : x.denote (v.push (x.denote v)) = x.denote v := denote_pushT v _ hb' (by omega)
  have hrg : x.range (r.push (x.range r)) = x.range r := range_pushT r _ hb' (by omega)
  simp only [SStore.push]
  refine ⟨⟨?_, ?_, ?_⟩, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [TArr.size_push]; omega
  · simp only [TArr.size_push]; omega
  · intro i y hy
    simp only [TArr.getElem?_push] at hy ⊢
    split at hy
    · rename_i hi; cases hy; subst hi
      refine ⟨hb', ?_, ?_⟩
      · simp only [← hv, ite_true, hd]
      · simp only [← hr, ite_true, hrg]
    · rename_i hi
      have hlt : i < nodes.size := TArr.lt_size_of_getElem? hy
      obtain ⟨h1, h2, h3⟩ := hs.node (x := y) hy
      refine ⟨h1, ?_, ?_⟩
      · simp only [show i ≠ v.size by omega, ite_false, denote_pushT v _ h1 (by omega)]; exact h2
      · simp only [show i ≠ r.size by omega, ite_false, range_pushT r _ h1 (by omega)]; exact h3
  · simp only [SStore.size, TArr.size_push]; omega
  · intro i hi
    simp only [SStore.size] at hi
    simp only [TArr.getElem?_push, show i ≠ nodes.size by omega, ite_false]
  · intro i hi
    simp only [SStore.size] at hi
    simp only [TArr.getElem?_push, show i ≠ v.size by omega, ite_false]
  · intro i hi
    simp only [SStore.size] at hi
    simp only [TArr.getElem?_push, show i ≠ r.size by omega, ite_false]
  · simp only [SStore.tm, tmOfE, SStore.size, TArr.getElem?_push, hv, ite_true, Option.getD_some, hd]

theorem push_size (s : SStore) (x : SNode) (sh : Bool) : (s.push x sh).1.size = s.size + 1 := by
  obtain ⟨nodes, v, r, ids⟩ := s
  simp only [SStore.push, SStore.size, TArr.size_push]

theorem intern_spec {s : SStore} (hs : Inv s) {x : SNode} (hb : x.Below s.size) :
    Inv (s.intern x).1 ∧ Ext s (s.intern x).1 ∧ (s.intern x).2 < (s.intern x).1.size ∧
      (s.intern x).1.tm (s.intern x).2 = x.denote s.v := by
  have hpush := push_spec hs hb true
  have hnew : Inv (s.push x true).1 ∧ Ext s (s.push x true).1 ∧ (s.push x true).2 < (s.push x true).1.size ∧
      (s.push x true).1.tm (s.push x true).2 = x.denote s.v := by
    refine ⟨hpush.1, hpush.2.2.1, ?_, ?_⟩
    · rw [hpush.2.1, push_size]; omega
    · rw [hpush.2.1]; exact hpush.2.2.2
  unfold SStore.intern
  split
  · rename_i j hj
    split
    · rename_i hn
      exact ⟨hs, Ext.refl s, Inv.lt hn, hs.tm_node hn⟩
    · exact hnew
  · exact hnew

end SStore

/-! ### The calculus of `SOpM` and the memos -/

def SOk {α : Type} (m : SOpM α) (c : SMS) (Q : α → SMS → Prop) : Prop := ∀ a c', m c = .ok a c' → Q a c'

theorem sok_bind {α β : Type} {m : SOpM α} {f : α → SOpM β} {c : SMS} {Q : β → SMS → Prop}
    (P : α → SMS → Prop) (hm : SOk m c P) (hf : ∀ a c', P a c' → SOk (f a) c' Q) : SOk (m >>= f) c Q := by
  intro b c'' h
  simp only [bind, EStateM.bind] at h
  split at h
  · rename_i a c' hma; exact hf a c' (hm a c' hma) b c'' h
  · cases h

theorem sok_pure {α : Type} {c : SMS} {Q : α → SMS → Prop} (a : α) (h : Q a c) : SOk (pure a) c Q := by
  intro a' c' h'; cases h'; exact h

theorem sok_throw {α : Type} {c : SMS} {Q : α → SMS → Prop} : SOk (throw () : SOpM α) c Q := by
  intro a c' h; cases h

theorem sok_srd {α : Type} (f : SMS → α) (c : SMS) : SOk (srd f) c (fun a c' => a = f c ∧ c = c') := by
  intro a c' h; cases h; exact ⟨rfl, rfl⟩

theorem sok_modify {c : SMS} (f : SMS → SMS) {Q : Unit → SMS → Prop} (h : Q () (f c)) : SOk (modify f : SOpM Unit) c Q := by
  intro a c' h'; cases h'; exact h

open SStore in
/-- `liftE` results recorded in the memo are right. -/
def MemoL (s : SStore) (l : Std.HashMap (Nat × Nat × Nat) Nat) : Prop :=
  ∀ {n i k j}, l[(n, i, k)]? = some j → i < s.size ∧ j < s.size ∧ s.tm j = liftE n (s.tm i) k

open SStore in
/-- `instE.go` results (for the value `v`) recorded in the memo are right. -/
def MemoI (s : SStore) (v : Nat) (m : Std.HashMap (Nat × Nat) Nat) : Prop :=
  ∀ {i k j}, m[(i, k)]? = some j → i < s.size ∧ j < s.size ∧ s.tm j = instE.go (s.tm v) (s.tm i) k

theorem MemoL.ext {s t : SStore} {l} (h : MemoL s l) (e : SStore.Ext s t) : MemoL t l := fun hm =>
  let ⟨h1, h2, h3⟩ := h hm
  ⟨Nat.lt_of_lt_of_le h1 e.size, Nat.lt_of_lt_of_le h2 e.size, by rw [e.tm h2, e.tm h1, h3]⟩

theorem MemoI.ext {s t : SStore} {v : Nat} {m} (hv : v < s.size) (h : MemoI s v m) (e : SStore.Ext s t) :
    MemoI t v m := fun hm =>
  let ⟨h1, h2, h3⟩ := h hm
  ⟨Nat.lt_of_lt_of_le h1 e.size, Nat.lt_of_lt_of_le h2 e.size, by rw [e.tm h2, e.tm h1, e.tm hv, h3]⟩

theorem smk_spec {c : SMS} (hs : SStore.Inv c.1) {x : SNode} (hb : x.Below c.1.size) :
    SOk (smk x) c fun j c' => SStore.Inv c'.1 ∧ SStore.Ext c.1 c'.1 ∧ c'.2 = c.2 ∧ j < c'.1.size ∧
      c'.1.tm j = x.denote c.1.v := by
  obtain ⟨s, m, l⟩ := c
  intro a c' h
  simp only [smk] at h
  cases h
  have := SStore.intern_spec hs hb
  exact ⟨this.1, this.2.1, rfl, this.2.2.1, this.2.2.2⟩

theorem sok_jpL {n i k j : Nat} {c0 c' : SMS}
    (hP : SStore.Inv c'.1 ∧ SStore.Ext c0.1 c'.1 ∧ MemoL c'.1 c'.2.2 ∧ c'.2.1 = c0.2.1 ∧ j < c'.1.size ∧
      c'.1.tm j = liftE n (c0.1.tm i) k) (hi : i < c0.1.size) :
    SOk (do modify (fun x : SMS => match x with | (s, m, l) => (s, m, l.insert (n, i, k) j))
            pure j : SOpM Nat) c' fun j' c'' => SStore.Inv c''.1 ∧ SStore.Ext c0.1 c''.1 ∧ MemoL c''.1 c''.2.2 ∧
      c''.2.1 = c0.2.1 ∧ j' < c''.1.size ∧ c''.1.tm j' = liftE n (c0.1.tm i) k := by
  obtain ⟨hI, hE, hM, hm, hj, ht⟩ := hP
  obtain ⟨s, m, l⟩ := c'
  intro a c'' h
  simp only [bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure] at h
  cases h
  refine ⟨hI, hE, ?_, hm, hj, ht⟩
  intro n' i' k' j' hj'
  simp only [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i hk; cases hj'
    simp only [beq_iff_eq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl, rfl⟩ := hk
    refine ⟨Nat.lt_of_lt_of_le hi hE.size, hj, ?_⟩
    rw [ht, hE.tm hi]
  · exact hM hj'

theorem sliftGo_spec (n : Nat) : ∀ (i k : Nat) (c : SMS), SStore.Inv c.1 → MemoL c.1 c.2.2 → i < c.1.size →
    SOk (sliftGo n i k) c fun j c' => SStore.Inv c'.1 ∧ SStore.Ext c.1 c'.1 ∧ MemoL c'.1 c'.2.2 ∧
      c'.2.1 = c.2.1 ∧ j < c'.1.size ∧ c'.1.tm j = liftE n (c.1.tm i) k := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro k c hs hl hi
    rw [sliftGo.eq_1]
    refine sok_bind (fun a c' => a = c.1.rng i ∧ c = c') (sok_srd _ c) ?_
    rintro a c₁ ⟨rfl, rfl⟩
    split
    · rename_i hle
      refine sok_pure _ ⟨hs, .refl _, hl, rfl, hi, ?_⟩
      exact (SStore.liftE_cl n _ (SStore.Cl.mono _ (hs.cl i hi) hle)).symm
    · rename_i hle
      refine sok_bind (fun a c' => a = c.2.2[(n, i, k)]? ∧ c = c') (sok_srd _ c) ?_
      rintro a c₁ ⟨rfl, rfl⟩
      split
      · rename_i j hj
        obtain ⟨h1, h2, h3⟩ := hl hj
        exact sok_pure _ ⟨hs, .refl _, hl, rfl, h2, h3⟩
      · rename_i hnone
        refine sok_bind (fun a c' => a = c.1.nodes[i]? ∧ c = c') (sok_srd _ c) ?_
        rintro a c₁ ⟨rfl, rfl⟩
        dsimp only
        obtain ⟨x, hx⟩ : ∃ x, c.1.nodes[i]? = some x := TArr.exists_of_lt hi
        rw [hx]
        have htm := hs.tm_node hx
        have hbl := (hs.node hx).1
        cases x with
        | bvar b =>
          refine sok_bind _ (smk_spec hs (by simp only [SNode.Below])) ?_
          rintro j c₂ ⟨hI2, hE2, hc2, hj2, ht2⟩
          refine sok_jpL ⟨hI2, hE2, ?_, ?_, hj2, ?_⟩ hi
          · rw [hc2]; exact hl.ext hE2
          · rw [hc2]
          · rw [ht2, htm]; simp only [SNode.denote, liftE]
        | sort u =>
          have hlt : c.1.tm i = liftE n (c.1.tm i) k := by rw [htm]; simp only [SNode.denote, liftE]
          exact sok_jpL ⟨hs, .refl _, hl, rfl, hi, hlt⟩ hi
        | const nm us =>
          have hlt : c.1.tm i = liftE n (c.1.tm i) k := by rw [htm]; simp only [SNode.denote, liftE]
          exact sok_jpL ⟨hs, .refl _, hl, rfl, hi, hlt⟩ hi
        | app f a =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hfi := Nat.lt_trans hbl.1 hi
          have hai := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih f hbl.1 k c hs hl hfi) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hM1, hm1, hj1, ht1⟩
          refine sok_bind _ (ih a hbl.2 k c₁ hI1 hM1 (Nat.lt_of_lt_of_le hai hE1.size)) ?_
          rintro j₂ c₂ ⟨hI2, hE2, hM2, hm2, hj2, ht2⟩
          refine sok_bind _ (smk_spec hI2 (x := .app j₁ j₂) ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
          refine sok_jpL ⟨hI3, (hE1.trans hE2).trans hE3, ?_, ?_, hj3, ?_⟩ hi
          · rw [hc3]; exact hM2.ext hE3
          · rw [hc3, hm2, hm1]
          · rw [ht3, htm]
            show Expr.app (c₂.1.tm j₁) (c₂.1.tm j₂) = _
            rw [hE2.tm hj1, ht1, ht2, hE1.tm hai]
            simp only [SNode.denote, SStore.tm, liftE]
        | lam x t b bi =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hbi := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih t hbl.1 k c hs hl hti) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hM1, hm1, hj1, ht1⟩
          refine sok_bind _ (ih b hbl.2 (k + 1) c₁ hI1 hM1 (Nat.lt_of_lt_of_le hbi hE1.size)) ?_
          rintro j₂ c₂ ⟨hI2, hE2, hM2, hm2, hj2, ht2⟩
          refine sok_bind _ (smk_spec hI2 (x := .lam x j₁ j₂ bi) ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
          refine sok_jpL ⟨hI3, (hE1.trans hE2).trans hE3, ?_, ?_, hj3, ?_⟩ hi
          · rw [hc3]; exact hM2.ext hE3
          · rw [hc3, hm2, hm1]
          · rw [ht3, htm]
            show Expr.lam x (c₂.1.tm j₁) (c₂.1.tm j₂) bi = _
            rw [hE2.tm hj1, ht1, ht2, hE1.tm hbi]
            simp only [SNode.denote, SStore.tm, liftE]
        | pi x t b bi =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hbi := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih t hbl.1 k c hs hl hti) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hM1, hm1, hj1, ht1⟩
          refine sok_bind _ (ih b hbl.2 (k + 1) c₁ hI1 hM1 (Nat.lt_of_lt_of_le hbi hE1.size)) ?_
          rintro j₂ c₂ ⟨hI2, hE2, hM2, hm2, hj2, ht2⟩
          refine sok_bind _ (smk_spec hI2 (x := .pi x j₁ j₂ bi) ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
          refine sok_jpL ⟨hI3, (hE1.trans hE2).trans hE3, ?_, ?_, hj3, ?_⟩ hi
          · rw [hc3]; exact hM2.ext hE3
          · rw [hc3, hm2, hm1]
          · rw [ht3, htm]
            show Expr.forallE x (c₂.1.tm j₁) (c₂.1.tm j₂) bi = _
            rw [hE2.tm hj1, ht1, ht2, hE1.tm hbi]
            simp only [SNode.denote, SStore.tm, liftE]
        | letE x t w b nd =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2.1, hbl.2.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hwi := Nat.lt_trans hbl.2.1 hi
          have hbi := Nat.lt_trans hbl.2.2 hi
          refine sok_bind _ (ih t hbl.1 k c hs hl hti) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hM1, hm1, hj1, ht1⟩
          refine sok_bind _ (ih w hbl.2.1 k c₁ hI1 hM1 (Nat.lt_of_lt_of_le hwi hE1.size)) ?_
          rintro j₂ c₂ ⟨hI2, hE2, hM2, hm2, hj2, ht2⟩
          refine sok_bind _ (ih b hbl.2.2 (k + 1) c₂ hI2 hM2 (Nat.lt_of_lt_of_le hbi (Nat.le_trans hE1.size hE2.size))) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hM3, hm3, hj3, ht3⟩
          refine sok_bind _ (smk_spec hI3 (x := .letE x j₁ j₂ j₃ nd)
            ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj1 hE2.size) hE3.size, Nat.lt_of_lt_of_le hj2 hE3.size, hj3⟩) ?_
          rintro j₄ c₄ ⟨hI4, hE4, hc4, hj4, ht4⟩
          refine sok_jpL ⟨hI4, ((hE1.trans hE2).trans hE3).trans hE4, ?_, ?_, hj4, ?_⟩ hi
          · rw [hc4]; exact hM3.ext hE4
          · rw [hc4, hm3, hm2, hm1]
          · rw [ht4, htm]
            show Expr.letE x (c₃.1.tm j₁) (c₃.1.tm j₂) (c₃.1.tm j₃) nd = _
            rw [hE3.tm (Nat.lt_of_lt_of_le hj1 hE2.size), hE2.tm hj1, hE3.tm hj2, ht1, ht2, ht3,
              hE1.tm hwi, (hE1.trans hE2).tm hbi]
            simp only [SNode.denote, SStore.tm, liftE]
        | lit l =>
          have hlt : c.1.tm i = liftE n (c.1.tm i) k := by rw [htm]; simp only [SNode.denote, liftE]
          exact sok_jpL ⟨hs, .refl _, hl, rfl, hi, hlt⟩ hi
        | proj S f e =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl, ↓reduceDIte]
          have hei := Nat.lt_trans hbl hi
          refine sok_bind _ (ih e hbl k c hs hl hei) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hM1, hm1, hj1, ht1⟩
          refine sok_bind _ (smk_spec hI1 (x := .proj S f j₁) hj1) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
          refine sok_jpL ⟨hI3, hE1.trans hE3, ?_, ?_, hj3, ?_⟩ hi
          · rw [hc3]; exact hM1.ext hE3
          · rw [hc3, hm1]
          · rw [ht3, htm]
            show Expr.proj S f (c₁.1.tm j₁) = _
            rw [ht1]
            simp only [SNode.denote, SStore.tm, liftE]

theorem sok_jpI {v i k j : Nat} {c0 c' : SMS}
    (hP : SStore.Inv c'.1 ∧ SStore.Ext c0.1 c'.1 ∧ MemoI c'.1 v c'.2.1 ∧ MemoL c'.1 c'.2.2 ∧ j < c'.1.size ∧
      c'.1.tm j = Soulgem.SpecK.instE.go (c0.1.tm v) (c0.1.tm i) k) (hv : v < c0.1.size) (hi : i < c0.1.size) :
    SOk (do modify (fun x : SMS => match x with | (s, m, l) => (s, m.insert (i, k) j, l))
            pure j : SOpM Nat) c' fun j' c'' => SStore.Inv c''.1 ∧ SStore.Ext c0.1 c''.1 ∧ MemoI c''.1 v c''.2.1 ∧
      MemoL c''.1 c''.2.2 ∧ j' < c''.1.size ∧ c''.1.tm j' = Soulgem.SpecK.instE.go (c0.1.tm v) (c0.1.tm i) k := by
  obtain ⟨hI, hE, hM, hL, hj, ht⟩ := hP
  obtain ⟨s, m, l⟩ := c'
  intro a c'' h
  simp only [bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure] at h
  cases h
  refine ⟨hI, hE, ?_, hL, hj, ht⟩
  intro i' k' j' hj'
  simp only [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i hk; cases hj'
    simp only [beq_iff_eq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    refine ⟨Nat.lt_of_lt_of_le hi hE.size, hj, ?_⟩
    rw [ht, hE.tm hv, hE.tm hi]
  · exact hM hj'

theorem sinstGo_spec (v : Nat) : ∀ (i k : Nat) (c : SMS), SStore.Inv c.1 → MemoI c.1 v c.2.1 → MemoL c.1 c.2.2 →
    v < c.1.size → i < c.1.size →
    SOk (sinstGo v i k) c fun j c' => SStore.Inv c'.1 ∧ SStore.Ext c.1 c'.1 ∧ MemoI c'.1 v c'.2.1 ∧
      MemoL c'.1 c'.2.2 ∧ j < c'.1.size ∧ c'.1.tm j = Soulgem.SpecK.instE.go (c.1.tm v) (c.1.tm i) k := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro k c hs hm hl hv hi
    rw [sinstGo.eq_1]
    refine sok_bind (fun a c' => a = c.1.rng i ∧ c = c') (sok_srd _ c) ?_
    rintro a c₁ ⟨rfl, rfl⟩
    split
    · rename_i hle
      refine sok_pure _ ⟨hs, .refl _, hm, hl, hi, ?_⟩
      exact (SStore.instGo_cl _ _ (SStore.Cl.mono _ (hs.cl i hi) hle)).symm
    · rename_i hle
      refine sok_bind (fun a c' => a = c.2.1[(i, k)]? ∧ c = c') (sok_srd _ c) ?_
      rintro a c₁ ⟨rfl, rfl⟩
      split
      · rename_i j hj
        obtain ⟨h1, h2, h3⟩ := hm hj
        exact sok_pure _ ⟨hs, .refl _, hm, hl, h2, h3⟩
      · rename_i hnone
        refine sok_bind (fun a c' => a = c.1.nodes[i]? ∧ c = c') (sok_srd _ c) ?_
        rintro a c₁ ⟨rfl, rfl⟩
        dsimp only
        obtain ⟨x, hx⟩ : ∃ x, c.1.nodes[i]? = some x := TArr.exists_of_lt hi
        rw [hx]
        have htm := hs.tm_node hx
        have hbl := (hs.node hx).1
        cases x with
        | bvar b =>
          by_cases hbk : b < k
          · simp only [hbk, ↓reduceIte]
            refine sok_bind (fun a c' => a = i ∧ c' = c) (sok_pure i ⟨rfl, rfl⟩) ?_
            rintro a c₂ ⟨rfl, rfl⟩
            refine sok_jpI ⟨hs, .refl _, hm, hl, hi, ?_⟩ hv hi
            rw [htm]; simp only [SNode.denote, Soulgem.SpecK.instE.go, hbk, ↓reduceIte]
          · by_cases hbe : b = k
            · subst hbe
              simp only [Nat.lt_irrefl, ↓reduceIte]
              refine sok_bind _ (sliftGo_spec b v 0 c hs hl hv) ?_
              rintro j₁ c₂ ⟨hI1, hE1, hM1, hm1, hj1, ht1⟩
              refine sok_jpI ⟨hI1, hE1, ?_, hM1, hj1, ?_⟩ hv hi
              · rw [hm1]; exact MemoI.ext hv hm hE1
              · rw [ht1, htm]; simp only [SNode.denote, Soulgem.SpecK.instE.go, Nat.lt_irrefl, ↓reduceIte]
            · simp only [hbk, hbe, ↓reduceIte]
              refine sok_bind _ (smk_spec hs (x := .bvar (b - 1)) trivial) ?_
              rintro j₁ c₂ ⟨hI1, hE1, hc1, hj1, ht1⟩
              refine sok_jpI ⟨hI1, hE1, ?_, ?_, hj1, ?_⟩ hv hi
              · rw [hc1]; exact MemoI.ext hv hm hE1
              · rw [hc1]; exact hl.ext hE1
              · rw [ht1, htm]; simp only [SNode.denote, Soulgem.SpecK.instE.go, hbe, hbk, ↓reduceIte]
        | sort u =>
          have hlt : c.1.tm i = Soulgem.SpecK.instE.go (c.1.tm v) (c.1.tm i) k := by
            rw [htm]; simp only [SNode.denote, Soulgem.SpecK.instE.go]
          exact sok_jpI ⟨hs, .refl _, hm, hl, hi, hlt⟩ hv hi
        | const nm us =>
          have hlt : c.1.tm i = Soulgem.SpecK.instE.go (c.1.tm v) (c.1.tm i) k := by
            rw [htm]; simp only [SNode.denote, Soulgem.SpecK.instE.go]
          exact sok_jpI ⟨hs, .refl _, hm, hl, hi, hlt⟩ hv hi
        | app f a =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hfi := Nat.lt_trans hbl.1 hi
          have hai := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih f hbl.1 k c hs hm hl hv hfi) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hN1, hM1, hj1, ht1⟩
          have hv1 := Nat.lt_of_lt_of_le hv hE1.size
          refine sok_bind _ (ih a hbl.2 k c₁ hI1 hN1 hM1 hv1 (Nat.lt_of_lt_of_le hai hE1.size)) ?_
          rintro j₂ c₂ ⟨hI2, hE2, hN2, hM2, hj2, ht2⟩
          have hv2 := Nat.lt_of_lt_of_le hv1 hE2.size
          refine sok_bind _ (smk_spec hI2 (x := .app j₁ j₂) ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
          refine sok_jpI ⟨hI3, (hE1.trans hE2).trans hE3, ?_, ?_, hj3, ?_⟩ hv hi
          · rw [hc3]; exact MemoI.ext hv2 hN2 hE3
          · rw [hc3]; exact hM2.ext hE3
          · rw [ht3, htm]
            show Expr.app (c₂.1.tm j₁) (c₂.1.tm j₂) = _
            rw [hE2.tm hj1, ht1, ht2, hE1.tm hai, hE1.tm hv]
            simp only [SNode.denote, SStore.tm, Soulgem.SpecK.instE.go]
        | lam x t b bi =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hbi := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih t hbl.1 k c hs hm hl hv hti) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hN1, hM1, hj1, ht1⟩
          have hv1 := Nat.lt_of_lt_of_le hv hE1.size
          refine sok_bind _ (ih b hbl.2 (k + 1) c₁ hI1 hN1 hM1 hv1 (Nat.lt_of_lt_of_le hbi hE1.size)) ?_
          rintro j₂ c₂ ⟨hI2, hE2, hN2, hM2, hj2, ht2⟩
          have hv2 := Nat.lt_of_lt_of_le hv1 hE2.size
          refine sok_bind _ (smk_spec hI2 (x := .lam x j₁ j₂ bi) ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
          refine sok_jpI ⟨hI3, (hE1.trans hE2).trans hE3, ?_, ?_, hj3, ?_⟩ hv hi
          · rw [hc3]; exact MemoI.ext hv2 hN2 hE3
          · rw [hc3]; exact hM2.ext hE3
          · rw [ht3, htm]
            show Expr.lam x (c₂.1.tm j₁) (c₂.1.tm j₂) bi = _
            rw [hE2.tm hj1, ht1, ht2, hE1.tm hbi, hE1.tm hv]
            simp only [SNode.denote, SStore.tm, Soulgem.SpecK.instE.go]
        | pi x t b bi =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hbi := Nat.lt_trans hbl.2 hi
          refine sok_bind _ (ih t hbl.1 k c hs hm hl hv hti) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hN1, hM1, hj1, ht1⟩
          have hv1 := Nat.lt_of_lt_of_le hv hE1.size
          refine sok_bind _ (ih b hbl.2 (k + 1) c₁ hI1 hN1 hM1 hv1 (Nat.lt_of_lt_of_le hbi hE1.size)) ?_
          rintro j₂ c₂ ⟨hI2, hE2, hN2, hM2, hj2, ht2⟩
          have hv2 := Nat.lt_of_lt_of_le hv1 hE2.size
          refine sok_bind _ (smk_spec hI2 (x := .pi x j₁ j₂ bi) ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
          refine sok_jpI ⟨hI3, (hE1.trans hE2).trans hE3, ?_, ?_, hj3, ?_⟩ hv hi
          · rw [hc3]; exact MemoI.ext hv2 hN2 hE3
          · rw [hc3]; exact hM2.ext hE3
          · rw [ht3, htm]
            show Expr.forallE x (c₂.1.tm j₁) (c₂.1.tm j₂) bi = _
            rw [hE2.tm hj1, ht1, ht2, hE1.tm hbi, hE1.tm hv]
            simp only [SNode.denote, SStore.tm, Soulgem.SpecK.instE.go]
        | letE x t w b nd =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl.1, hbl.2.1, hbl.2.2, and_self, ↓reduceDIte]
          have hti := Nat.lt_trans hbl.1 hi
          have hwi := Nat.lt_trans hbl.2.1 hi
          have hbi := Nat.lt_trans hbl.2.2 hi
          refine sok_bind _ (ih t hbl.1 k c hs hm hl hv hti) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hN1, hM1, hj1, ht1⟩
          have hv1 := Nat.lt_of_lt_of_le hv hE1.size
          refine sok_bind _ (ih w hbl.2.1 k c₁ hI1 hN1 hM1 hv1 (Nat.lt_of_lt_of_le hwi hE1.size)) ?_
          rintro j₂ c₂ ⟨hI2, hE2, hN2, hM2, hj2, ht2⟩
          have hv2 := Nat.lt_of_lt_of_le hv1 hE2.size
          refine sok_bind _ (ih b hbl.2.2 (k + 1) c₂ hI2 hN2 hM2 hv2 (Nat.lt_of_lt_of_le hbi (Nat.le_trans hE1.size hE2.size))) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hN3, hM3, hj3, ht3⟩
          have hv3 := Nat.lt_of_lt_of_le hv2 hE3.size
          refine sok_bind _ (smk_spec hI3 (x := .letE x j₁ j₂ j₃ nd)
            ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj1 hE2.size) hE3.size, Nat.lt_of_lt_of_le hj2 hE3.size, hj3⟩) ?_
          rintro j₄ c₄ ⟨hI4, hE4, hc4, hj4, ht4⟩
          refine sok_jpI ⟨hI4, ((hE1.trans hE2).trans hE3).trans hE4, ?_, ?_, hj4, ?_⟩ hv hi
          · rw [hc4]; exact MemoI.ext hv3 hN3 hE4
          · rw [hc4]; exact hM3.ext hE4
          · rw [ht4, htm]
            show Expr.letE x (c₃.1.tm j₁) (c₃.1.tm j₂) (c₃.1.tm j₃) nd = _
            rw [hE3.tm (Nat.lt_of_lt_of_le hj1 hE2.size), hE2.tm hj1, hE3.tm hj2, ht1, ht2, ht3,
              hE1.tm hwi, (hE1.trans hE2).tm hbi, hE1.tm hv, (hE1.trans hE2).tm hv]
            simp only [SNode.denote, SStore.tm, Soulgem.SpecK.instE.go]
        | lit l =>
          have hlt : c.1.tm i = Soulgem.SpecK.instE.go (c.1.tm v) (c.1.tm i) k := by
            rw [htm]; simp only [SNode.denote, Soulgem.SpecK.instE.go]
          exact sok_jpI ⟨hs, .refl _, hm, hl, hi, hlt⟩ hv hi
        | proj S f e =>
          simp only [SNode.Below] at hbl
          dsimp only
          simp only [hbl, ↓reduceDIte]
          have hei := Nat.lt_trans hbl hi
          refine sok_bind _ (ih e hbl k c hs hm hl hv hei) ?_
          rintro j₁ c₁ ⟨hI1, hE1, hN1, hM1, hj1, ht1⟩
          have hv1 := Nat.lt_of_lt_of_le hv hE1.size
          refine sok_bind _ (smk_spec hI1 (x := .proj S f j₁) hj1) ?_
          rintro j₃ c₃ ⟨hI3, hE3, hc3, hj3, ht3⟩
          refine sok_jpI ⟨hI3, hE1.trans hE3, ?_, ?_, hj3, ?_⟩ hv hi
          · rw [hc3]; exact MemoI.ext hv1 hN1 hE3
          · rw [hc3]; exact hM1.ext hE3
          · rw [ht3, htm]
            show Expr.proj S f (c₁.1.tm j₁) = _
            rw [ht1]
            simp only [SNode.denote, SStore.tm, Soulgem.SpecK.instE.go]

/-- `instE` on ids computes `Spec_K`'s `instE` of the terms the ids denote (the store satisfies `Inv`: it is built by
`push`/`intern` from the empty store). -/
theorem SStore.instE_spec {s t : SStore} (hs : s.Inv) {b v j : Nat} (hb : b < s.size) (hv : v < s.size)
    (h : s.instE b v = (some j, t)) : t.tm j = Soulgem.SpecK.instE (s.tm b) (s.tm v) := by
  have := sinstGo_spec v b 0 (s, {}, {}) hs (fun hm => by simp at hm) (fun hm => by simp at hm) hv hb
  unfold SStore.instE at h
  cases hr : (sinstGo v b 0).run (s, {}, {}) with
  | ok a c' =>
    rw [hr] at h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (this a c' hr).2.2.2.2.2
  | error _ c' => rw [hr] at h; simp at h

/-! ### `truncate` and `ofE` keep the invariant -/

theorem shrink_get? {α : Type} (a : Array α) (n i : Nat) : (a.shrink n)[i]? = if i < n then a[i]? else none := by
  by_cases hn : i < n
  · by_cases ha : i < a.size
    · have h : i < (a.shrink n).size := by rw [Array.size_shrink]; omega
      rw [Array.getElem?_eq_getElem h, if_pos hn, Array.getElem?_eq_getElem ha, Array.getElem_shrink]
    · have h : ¬ i < (a.shrink n).size := by rw [Array.size_shrink]; omega
      rw [Array.getElem?_eq_none (by omega), if_pos hn, Array.getElem?_eq_none (by omega)]
  · have h : ¬ i < (a.shrink n).size := by rw [Array.size_shrink]; omega
    rw [Array.getElem?_eq_none (by omega), if_neg hn]

theorem TArr.shrink_get? {α : Type} (a : TArr α) (n i : Nat) :
    (a.shrink n)[i]? = if i < n then a[i]? else none := by
  by_cases hn : i < n
  · rw [if_pos hn, TArr.getElem?_shrink a hn]
  · rw [if_neg hn]; exact TArr.getElem?_eq_none (by rw [TArr.size_shrink]; omega)

theorem SStore.truncate_eq (s : SStore) (n : Nat) :
    ∃ ids', s.truncate n = ⟨s.nodes.shrink n, s.v.shrink n, s.r.shrink n, ids'⟩ := by
  obtain ⟨nodes, v, r, ids⟩ := s
  unfold SStore.truncate
  exact ⟨_, rfl⟩

theorem SStore.truncate_inv {s : SStore} (hs : s.Inv) {n : Nat} (hn : n ≤ s.size) :
    (s.truncate n).Inv ∧ (s.truncate n).size = n ∧ SStore.Ext (s.truncate n) s := by
  obtain ⟨ids', he⟩ := SStore.truncate_eq s n
  rw [he]
  obtain ⟨nodes, v, r, ids⟩ := s
  have hv : v.size = nodes.size := hs.vsz
  have hr : r.size = nodes.size := hs.rsz
  have hsz : n ≤ nodes.size := hn
  have key : ∀ (a : TArr Expr) c, c < n → tmOfE (a.shrink n) c = tmOfE a c := fun a c hc => by
    simp only [tmOfE, TArr.shrink_get?, hc, ite_true]
  have keyr : ∀ c, c < n → (r.shrink n)[c]?.getD 0 = r[c]?.getD 0 := fun c hc => by
    simp only [TArr.shrink_get?, hc, ite_true]
  have hden : ∀ {i} {x : SNode}, x.Below i → i < n → x.denote (v.shrink n) = x.denote v := fun {i x} hb hi => by
    cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.denote]
    · rw [key v _ (by omega), key v _ (by omega)]
    · rw [key v _ (by omega), key v _ (by omega)]
    · rw [key v _ (by omega), key v _ (by omega)]
    · rw [key v _ (by omega), key v _ (by omega), key v _ (by omega)]
    · rw [key v _ (by omega)]
  have hrg : ∀ {i} {x : SNode}, x.Below i → i < n → x.range (r.shrink n) = x.range r := fun {i x} hb hi => by
    cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.range]
    · rw [keyr _ (by omega), keyr _ (by omega)]
    · rw [keyr _ (by omega), keyr _ (by omega)]
    · rw [keyr _ (by omega), keyr _ (by omega)]
    · rw [keyr _ (by omega), keyr _ (by omega), keyr _ (by omega)]
    · rw [keyr _ (by omega)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [TArr.size_shrink]; omega
  · simp only [TArr.size_shrink]; omega
  · intro i x hx
    simp only [TArr.shrink_get?] at hx
    split at hx
    · rename_i hi
      obtain ⟨h1, h2, h3⟩ := hs.node hx
      refine ⟨h1, ?_, ?_⟩
      · simp only [TArr.shrink_get?, hi, ite_true, hden h1 hi]; exact h2
      · simp only [TArr.shrink_get?, hi, ite_true, hrg h1 hi]; exact h3
    · cases hx
  · simp only [SStore.size, TArr.size_shrink]; omega
  · simp only [SStore.size, TArr.size_shrink]; omega
  · intro i hi
    simp only [SStore.size, TArr.size_shrink] at hi
    simp only [TArr.shrink_get?, show i < n by omega, ite_true]
  · intro i hi
    simp only [SStore.size, TArr.size_shrink] at hi
    simp only [TArr.shrink_get?, show i < n by omega, ite_true]
  · intro i hi
    simp only [SStore.size, TArr.size_shrink] at hi
    simp only [TArr.shrink_get?, show i < n by omega, ite_true]

/-- A run of `m` from `s`: its successes meet `Q`, and its failures keep the store well formed (`EStateM` hands the
store back). -/
def EOk {α : Type} (m : EStateM Unit SStore α) (s : SStore) (Q : α → SStore → Prop) : Prop :=
  (∀ a s', m s = .ok a s' → Q a s') ∧ (∀ s', m s = .error () s' → s'.Inv ∧ SStore.Ext s s')

theorem eok_bind {α β : Type} {m : EStateM Unit SStore α} {f : α → EStateM Unit SStore β} {s : SStore}
    {Q : β → SStore → Prop} (P : α → SStore → Prop) (hm : EOk m s P)
    (hP : ∀ a s₁, P a s₁ → s₁.Inv ∧ SStore.Ext s s₁) (hf : ∀ a s₁, P a s₁ → EOk (f a) s₁ Q) :
    EOk (m >>= f) s Q := by
  refine ⟨fun b s'' h => ?_, fun s'' h => ?_⟩
  · simp only [bind, EStateM.bind] at h
    split at h
    · rename_i a s' hma; exact (hf a s' (hm.1 a s' hma)).1 b s'' h
    · cases h
  · simp only [bind, EStateM.bind] at h
    split at h
    · rename_i a s' hma
      obtain ⟨h1, h2⟩ := (hf a s' (hm.1 a s' hma)).2 s'' h
      exact ⟨h1, (hP a s' (hm.1 a s' hma)).2.trans h2⟩
    · rename_i e s' hme
      cases e; cases h; exact hm.2 _ hme

/-- `ofEGo`'s answer: the store stays well formed and grows, and the id denotes the expression. -/
def OfEQ (e : Expr) (s : SStore) (j : Nat) (s' : SStore) : Prop :=
  s'.Inv ∧ SStore.Ext s s' ∧ j < s'.size ∧ s'.tm j = e

theorem ofEGo_mk {s : SStore} (hs : s.Inv) {x : SNode} (hb : x.Below s.size) :
    EOk (SStore.ofEGo.mk x) s fun j s' => s'.Inv ∧ SStore.Ext s s' ∧ j < s'.size ∧ s'.tm j = x.denote s.v := by
  refine ⟨fun a s' h => ?_, fun s' h => ?_⟩
  · simp only [SStore.ofEGo.mk] at h
    cases h
    exact SStore.intern_spec hs hb
  · simp only [SStore.ofEGo.mk] at h
    cases h

theorem EOk.weaken {α : Type} {m : EStateM Unit SStore α} {s : SStore} {P Q : α → SStore → Prop} (h : EOk m s P)
    (hPQ : ∀ a s', P a s' → Q a s') : EOk m s Q := ⟨fun a s' hm => hPQ a s' (h.1 a s' hm), h.2⟩

theorem ofEGo_spec : ∀ (e : Expr) (s : SStore), s.Inv → EOk (SStore.ofEGo e) s (OfEQ e s)
  | .bvar i, s, hs => by
    simp only [SStore.ofEGo]
    exact (ofEGo_mk hs (x := .bvar i) trivial).weaken fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by rw [h4]; rfl⟩
  | .sort u, s, hs => by
    simp only [SStore.ofEGo]
    exact (ofEGo_mk hs (x := .sort u) trivial).weaken fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by rw [h4]; rfl⟩
  | .const c us, s, hs => by
    simp only [SStore.ofEGo]
    exact (ofEGo_mk hs (x := .const c us) trivial).weaken fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by rw [h4]; rfl⟩
  | .lit l, s, hs => by
    simp only [SStore.ofEGo]
    exact (ofEGo_mk hs (x := .lit l) trivial).weaken fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by rw [h4]; rfl⟩
  | .app f a, s, hs => by
    simp only [SStore.ofEGo]
    refine eok_bind _ (ofEGo_spec f s hs) (fun _ _ h => ⟨h.1, h.2.1⟩) fun f' s₁ ⟨hI1, hE1, hj1, ht1⟩ => ?_
    refine eok_bind _ (ofEGo_spec a s₁ hI1) (fun _ _ h => ⟨h.1, h.2.1⟩) fun a' s₂ ⟨hI2, hE2, hj2, ht2⟩ => ?_
    exact (ofEGo_mk hI2 (x := .app f' a') ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩).weaken
      fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, (hE1.trans hE2).trans h2, h3, by
        rw [h4]; show Expr.app (s₂.tm f') (s₂.tm a') = _; rw [hE2.tm hj1, ht1, ht2]⟩
  | .lam x t b bi, s, hs => by
    simp only [SStore.ofEGo]
    refine eok_bind _ (ofEGo_spec t s hs) (fun _ _ h => ⟨h.1, h.2.1⟩) fun f' s₁ ⟨hI1, hE1, hj1, ht1⟩ => ?_
    refine eok_bind _ (ofEGo_spec b s₁ hI1) (fun _ _ h => ⟨h.1, h.2.1⟩) fun a' s₂ ⟨hI2, hE2, hj2, ht2⟩ => ?_
    exact (ofEGo_mk hI2 (x := .lam x f' a' bi) ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩).weaken
      fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, (hE1.trans hE2).trans h2, h3, by
        rw [h4]; show Expr.lam x (s₂.tm f') (s₂.tm a') bi = _; rw [hE2.tm hj1, ht1, ht2]⟩
  | .forallE x t b bi, s, hs => by
    simp only [SStore.ofEGo]
    refine eok_bind _ (ofEGo_spec t s hs) (fun _ _ h => ⟨h.1, h.2.1⟩) fun f' s₁ ⟨hI1, hE1, hj1, ht1⟩ => ?_
    refine eok_bind _ (ofEGo_spec b s₁ hI1) (fun _ _ h => ⟨h.1, h.2.1⟩) fun a' s₂ ⟨hI2, hE2, hj2, ht2⟩ => ?_
    exact (ofEGo_mk hI2 (x := .pi x f' a' bi) ⟨Nat.lt_of_lt_of_le hj1 hE2.size, hj2⟩).weaken
      fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, (hE1.trans hE2).trans h2, h3, by
        rw [h4]; show Expr.forallE x (s₂.tm f') (s₂.tm a') bi = _; rw [hE2.tm hj1, ht1, ht2]⟩
  | .letE x t w b nd, s, hs => by
    simp only [SStore.ofEGo]
    refine eok_bind _ (ofEGo_spec t s hs) (fun _ _ h => ⟨h.1, h.2.1⟩) fun f' s₁ ⟨hI1, hE1, hj1, ht1⟩ => ?_
    refine eok_bind _ (ofEGo_spec w s₁ hI1) (fun _ _ h => ⟨h.1, h.2.1⟩) fun a' s₂ ⟨hI2, hE2, hj2, ht2⟩ => ?_
    refine eok_bind _ (ofEGo_spec b s₂ hI2) (fun _ _ h => ⟨h.1, h.2.1⟩) fun c' s₃ ⟨hI3, hE3, hj3, ht3⟩ => ?_
    exact (ofEGo_mk hI3 (x := .letE x f' a' c' nd) ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj1 hE2.size) hE3.size,
        Nat.lt_of_lt_of_le hj2 hE3.size, hj3⟩).weaken
      fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, ((hE1.trans hE2).trans hE3).trans h2, h3, by
        rw [h4]; show Expr.letE x (s₃.tm f') (s₃.tm a') (s₃.tm c') nd = _
        rw [hE3.tm (Nat.lt_of_lt_of_le hj1 hE2.size), hE2.tm hj1, hE3.tm hj2, ht1, ht2, ht3]⟩
  | .proj S i e, s, hs => by
    simp only [SStore.ofEGo]
    refine eok_bind _ (ofEGo_spec e s hs) (fun _ _ h => ⟨h.1, h.2.1⟩) fun f' s₁ ⟨hI1, hE1, hj1, ht1⟩ => ?_
    exact (ofEGo_mk hI1 (x := .proj S i f') hj1).weaken
      fun j s' ⟨h1, h2, h3, h4⟩ => ⟨h1, hE1.trans h2, h3, by
        rw [h4]; show Expr.proj S i (s₁.tm f') = _; rw [ht1]⟩
  | .fvar _, s, hs => by
    refine ⟨fun a s' h => ?_, fun s' h => ?_⟩ <;> simp only [SStore.ofEGo] at h <;> cases h
    exact ⟨hs, .refl _⟩
  | .mvar _, s, hs => by
    refine ⟨fun a s' h => ?_, fun s' h => ?_⟩ <;> simp only [SStore.ofEGo] at h <;> cases h
    exact ⟨hs, .refl _⟩
  | .mdata .., s, hs => by
    refine ⟨fun a s' h => ?_, fun s' h => ?_⟩ <;> simp only [SStore.ofEGo] at h <;> cases h
    exact ⟨hs, .refl _⟩

theorem SStore.ofE_spec {s : SStore} (hs : s.Inv) (e : Expr) :
    (s.ofE e).2.Inv ∧ SStore.Ext s (s.ofE e).2 ∧
      ∀ j, (s.ofE e).1 = some j → j < (s.ofE e).2.size ∧ (s.ofE e).2.tm j = e := by
  unfold SStore.ofE
  have h := ofEGo_spec e s hs
  cases hr : (SStore.ofEGo e).run s with
  | ok j s' =>
    have := h.1 j s' hr
    refine ⟨this.1, this.2.1, fun j' hj' => ?_⟩
    simp only [Option.some.injEq] at hj'; subst hj'; exact ⟨this.2.2.1, this.2.2.2⟩
  | error _ s' =>
    have := h.2 s' (by cases ‹Unit›; exact hr)
    exact ⟨this.1, this.2, fun j' hj' => by simp at hj'⟩

end Sgcheck.U
