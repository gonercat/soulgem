import Lean4Lean.Theory.VExpr
import Soulgem.SpecK.NatOps.Fast
import Soulgem.SpecK.NatOps.LevelDec

/-! # A hash-consed store of `VExpr` nodes

The untyped checker's terms are ids into one append-only store. Node `i` holds a constructor over child ids below `i`
(`Node.Below`), the `VExpr` it denotes (`v[i]`, built from its children's, so memory holds one shared DAG), and the
range of its loose bound variables (`r[i]`, the kernel's `looseBVarRange`). `Store.Inv` says the three agree; every
operation keeps it and only appends (`Store.Le`), so a fact `t.tm j = e` stays true in every later store.

Levels are kept in `lnorm` form (`intern` normalizes a sort's or constant's levels), as the kernel and lean4lean
simplify levels when they build them (`mkLevelMax'`, `mkLevelIMax'` in `instantiateLevelParams` and Π inference). Without
it two level-equivalent terms get two ids, and a comparison the kernel settles by syntactic equality descends instead
(e.g. `Nat.below` at `Sort (max 1 1)` and at `Sort 1`). A term
in the store is therefore its source term up to level equivalence (`EqUpToLevels`, Strong.lean).

Soundness never reads the hash map: `intern` re-checks a hit against the node array, so equal ids denote equal terms
whatever the map holds. The map only buys sharing (and with it, that syntactically equal terms get one id). -/

namespace Sgcheck.U
open Lean Lean4Lean

/-- An array in two parts: a `base` the walk froze and a `top` it grows. A state kept beside a running question (the
block oracle's) shares the base and copies only the top on its first write. -/
structure TArr (α : Type) where
  base : Array α := #[]
  top : Array α := #[]

namespace TArr
variable {α : Type}

@[inline] def size (a : TArr α) : Nat := a.base.size + a.top.size

@[inline] def get? (a : TArr α) (i : Nat) : Option α :=
  if i < a.base.size then a.base[i]? else a.top[i - a.base.size]?

instance : GetElem? (TArr α) Nat α (fun a i => i < a.size) where
  getElem a i h := if hb : i < a.base.size then a.base[i] else a.top[i - a.base.size]'(by unfold size at h; omega)
  getElem? a i := a.get? i
  getElem! a i := (a.get? i).getD default

@[inline] def push (a : TArr α) (x : α) : TArr α :=
  match a with
  | ⟨b, t⟩ => ⟨b, t.push x⟩

/-- The top appended to the base (in place when the base is unshared). -/
def freeze (a : TArr α) : TArr α :=
  match a with
  | ⟨b, t⟩ => ⟨b ++ t, #[]⟩

/-- The first `m` entries. -/
def shrink (a : TArr α) (m : Nat) : TArr α :=
  match a with
  | ⟨b, t⟩ => if b.size ≤ m then ⟨b, t.shrink (m - b.size)⟩ else ⟨b.shrink m, #[]⟩

theorem getElem?_def (a : TArr α) (i : Nat) : a[i]? = a.get? i := rfl

theorem size_push (a : TArr α) (x : α) : (a.push x).size = a.size + 1 := by
  cases a; simp only [push, size, Array.size_push]; omega

theorem getElem?_push (a : TArr α) (x : α) (i : Nat) :
    (a.push x)[i]? = if i = a.size then some x else a[i]? := by
  rw [getElem?_def, getElem?_def]
  cases a with
  | mk b t =>
    simp only [get?, push, size]
    by_cases h : i < b.size
    · simp only [h, ite_true]; rw [if_neg (by omega)]
    · simp only [h, ite_false, Array.getElem?_push]
      by_cases h2 : i = b.size + t.size
      · rw [if_pos (by omega), if_pos h2]
      · rw [if_neg (by omega), if_neg h2]

theorem getElem?_push_size (a : TArr α) (x : α) : (a.push x)[a.size]? = some x := by
  rw [getElem?_push, if_pos rfl]

theorem getElem?_push_lt {a : TArr α} {x : α} {i : Nat} (h : i < a.size) : (a.push x)[i]? = a[i]? := by
  rw [getElem?_push, if_neg (by omega)]

theorem getElem?_eq_none {a : TArr α} {i : Nat} (h : a.size ≤ i) : a[i]? = none := by
  rw [getElem?_def]
  cases a with
  | mk b t =>
    simp only [get?, size] at h ⊢
    rw [if_neg (by omega), Array.getElem?_eq_none (by omega)]

theorem lt_size_of_getElem? {a : TArr α} {i : Nat} {x : α} (h : a[i]? = some x) : i < a.size :=
  Nat.lt_of_not_le fun hle => by rw [getElem?_eq_none hle] at h; cases h

theorem size_freeze (a : TArr α) : a.freeze.size = a.size := by
  cases a; simp only [freeze, size, Array.size_append, List.size_toArray, List.length_nil]; omega

theorem getElem?_freeze (a : TArr α) (i : Nat) : a.freeze[i]? = a[i]? := by
  rw [getElem?_def, getElem?_def]
  cases a with
  | mk b t =>
    have hs : (b ++ t).size = b.size + t.size := Array.size_append
    show (if i < (b ++ t).size then (b ++ t)[i]? else (#[] : Array α)[i - (b ++ t).size]?) =
      (if i < b.size then b[i]? else t[i - b.size]?)
    by_cases h : i < b.size
    · rw [if_pos (by omega), if_pos h, Array.getElem?_append_left h]
    · rw [if_neg h]
      by_cases h2 : i < b.size + t.size
      · rw [if_pos (by omega), Array.getElem?_append_right (by omega)]
      · rw [if_neg (by omega), Array.getElem?_eq_none (xs := (#[] : Array α)) (Nat.zero_le _),
          Array.getElem?_eq_none (by omega)]
end TArr

/-- A `VExpr` constructor over child ids. -/
inductive Node where
  | bvar (i : Nat)
  | sort (u : VLevel)
  | const (c : Name) (us : List VLevel)
  | app (f a : Nat)
  | lam (A b : Nat)
  | pi (A b : Nat)
  deriving DecidableEq, Hashable, Inhabited

/-- The node with its levels in `lnorm` form. -/
def Node.normLv : Node → Node
  | .sort u => .sort (Soulgem.SpecK.NatOps.lnorm u)
  | .const c us => .const c (us.map Soulgem.SpecK.NatOps.lnorm)
  | x => x

/-- A term with every level in `lnorm` form: what `intern` makes of the term it is given. -/
def normLvE : VExpr → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort (Soulgem.SpecK.NatOps.lnorm u)
  | .const c us => .const c (us.map Soulgem.SpecK.NatOps.lnorm)
  | .app f a => .app (normLvE f) (normLvE a)
  | .lam A b => .lam (normLvE A) (normLvE b)
  | .forallE A b => .forallE (normLvE A) (normLvE b)

/-- Every child id is below `n`. -/
def Node.Below (n : Nat) : Node → Prop
  | .app f a | .lam f a | .pi f a => f < n ∧ a < n
  | _ => True

instance (n : Nat) (x : Node) : Decidable (x.Below n) := by
  cases x <;> unfold Node.Below <;> infer_instance

/-- The term of id `i` (`default` past the end). -/
@[inline] def tmOf (v : TArr VExpr) (i : Nat) : VExpr := v[i]?.getD default

/-- The term a node denotes, its children read from `v`. -/
def Node.denote (v : TArr VExpr) : Node → VExpr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (tmOf v f) (tmOf v a)
  | .lam A b => .lam (tmOf v A) (tmOf v b)
  | .pi A b => .forallE (tmOf v A) (tmOf v b)

/-- The loose-variable range of a node, its children's read from `r`. -/
def Node.range (r : TArr Nat) : Node → Nat
  | .bvar i => i + 1
  | .sort _ | .const .. => 0
  | .app f a => max (r[f]?.getD 0) (r[a]?.getD 0)
  | .lam A b | .pi A b => max (r[A]?.getD 0) (r[b]?.getD 0 - 1)

/-- The store. Its arrays are two-level (`TArr`) and its hash map is two maps (`ids` over `bids`): the sweep freezes
the store before a block, and each block-oracle question, run from a state the sweep keeps, then copies only what was
added since (with flat arrays every question would copy the whole store). -/
structure Store where
  nodes : TArr Node := {}
  v : TArr VExpr := {}
  r : TArr Nat := {}
  ids : Std.HashMap Node Nat := {}
  bids : Std.HashMap Node Nat := {}

namespace Store

@[inline] def size (s : Store) : Nat := s.nodes.size
@[inline] def tm (s : Store) (i : Nat) : VExpr := tmOf s.v i
@[inline] def rng (s : Store) (i : Nat) : Nat := s.r[i]?.getD 0
@[inline] def node? (s : Store) (i : Nat) : Option Node := s.nodes[i]?

/-- The map's id for `x`: the top's entry, else the base's. -/
@[inline] def look (s : Store) (x : Node) : Option Nat :=
  match s.ids[x]? with
  | some j => some j
  | none => s.bids[x]?

/-- The top made part of the base: ids, terms and lookups unchanged (`TArr.getElem?_freeze`; the map merge keeps
`look`, the top's entries overriding). In place when the store is unshared. -/
def freeze (s : Store) : Store :=
  match s with
  | ⟨nodes, v, r, ids, bids⟩ => ⟨nodes.freeze, v.freeze, r.freeze, {}, ids.fold (fun m x j => m.insert x j) bids⟩

/-- The three arrays agree: each node's children are below it, its term is its denotation, its range bounds its
term's loose variables. -/
structure Inv (s : Store) : Prop where
  v_size : s.v.size = s.nodes.size
  r_size : s.r.size = s.nodes.size
  node : ∀ i x, s.nodes[i]? = some x → x.Below i ∧ s.tm i = x.denote s.v
  closed : ∀ i, (s.tm i).ClosedN (s.rng i)

/-- `t` extends `s`: every id of `s` keeps its term. -/
structure Le (s t : Store) : Prop where
  size : s.size ≤ t.size
  tm : ∀ i, i < s.size → t.tm i = s.tm i

theorem Le.refl (s : Store) : Le s s := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Le.trans {s t u : Store} (h₁ : Le s t) (h₂ : Le t u) : Le s u :=
  ⟨Nat.le_trans h₁.size h₂.size, fun i hi => (h₂.tm i (Nat.lt_of_lt_of_le hi h₁.size)).trans (h₁.tm i hi)⟩

/-- Append `x` (no sharing lookup). -/
def push (s : Store) (x : Node) : Store × Nat :=
  -- the fields are taken apart first, so each array is unshared when it grows (built as a record of
  -- `s.nodes.push x, s.v.push ..`, every push would copy the whole store while `s` still held the other fields)
  match s with
  | ⟨nodes, v, r, ids, bids⟩ =>
    let n := nodes.size
    let d := x.denote v
    let k := x.range r
    (⟨nodes.push x, v.push d, r.push k, ids.insert x n, bids⟩, n)

theorem push_eq (s : Store) (x : Node) : s.push x =
    (⟨s.nodes.push x, s.v.push (x.denote s.v), s.r.push (x.range s.r), s.ids.insert x s.nodes.size, s.bids⟩,
      s.nodes.size) := by
  cases s; rfl

/-- The id of `x`: an existing node equal to it, else a new one. -/
def internRaw (s : Store) (x : Node) : Store × Nat :=
  match s.look x with
  | some j => if s.nodes[j]? = some x then (s, j) else s.push x
  | none => s.push x

/-- The id of `x` with its levels normalized. -/
@[inline] def intern (s : Store) (x : Node) : Store × Nat := s.internRaw x.normLv

/-- The node with its child ids mapped by a partial map: `none` when a child has no image. -/
def _root_.Sgcheck.U.Node.mapIdsM? (f : Nat → Option Nat) : Node → Option Node
  | .app a b => do pure (.app (← f a) (← f b))
  | .lam a b => do pure (.lam (← f a) (← f b))
  | .pi a b => do pure (.pi (← f a) (← f b))
  | x => some x

/-- The marked ids at or above `m`, ascending, with their nodes. -/
def copyList (s : Store) (m : Nat) (keep : Array Bool) : List (Nat × Node) :=
  (List.range (s.size - m)).filterMap fun k => if keep[k]! then (s.nodes[m + k]?).map (m + k, ·) else none

/-- An id's image after compaction: itself below `m`, else its copy's id. -/
@[inline] def image (m : Nat) (remap : Std.HashMap Nat Nat) (c : Nat) : Option Nat :=
  if c < m then some c else remap[c]?

/-- Re-intern `copy` (each an old id and its node) in order into `t`, mapping children through `image`; `none`
when a child was not copied first (the marking pass in `compact` makes that impossible, and the check makes
soundness independent of it). -/
def replay (m : Nat) : List (Nat × Node) → Store → Std.HashMap Nat Nat → Option (Store × Std.HashMap Nat Nat)
  | [], t, remap => some (t, remap)
  | (i, x) :: rest, t, remap => do
    let x' ← x.mapIdsM? (image m remap)
    let (t', j) := t.internRaw x'
    replay m rest t' (remap.insert i j)

/-- The ids at or above `m` that `roots` reach, as flags from `m`: children are below their parent, so one
descending pass marks them all. It only chooses what `replay` copies; soundness does not read it. -/
def marks (s : Store) (m : Nat) (roots : Array Nat) : Array Bool := Id.run do
  let n := s.size
  let mut keep : Array Bool := Array.replicate (n - m) false
  for r in roots do
    if m ≤ r ∧ r < n then keep := keep.set! (r - m) true
  for k in [0:n - m] do
    let i := n - 1 - k
    if keep[i - m]! then
      match s.nodes[i]? with
      | some (.app a b) | some (.lam a b) | some (.pi a b) =>
        if m ≤ a then keep := keep.set! (a - m) true
        if m ≤ b then keep := keep.set! (b - m) true
      | _ => pure ()
  return keep

/-- The hash entries of ids at or above `m` dropped (the base map holds such an id only when `m` is below the last
freeze; the sweep's marks are not). Lookups re-check a hit against the nodes, so soundness does not read it. -/
def dropIds (nodes : TArr Node) (m : Nat) (ids bids : Std.HashMap Node Nat) :
    Std.HashMap Node Nat × Std.HashMap Node Nat := Id.run do
  let mut ids := ids
  let mut bids := bids
  for k in [0:nodes.size - m] do
    if let some x := nodes[m + k]? then
      if ids[x]? == some (m + k) then ids := ids.erase x
      if bids[x]? == some (m + k) then bids := bids.erase x
  return (ids, bids)

/-- The first `m` ids (in place: `s` is taken apart). -/
def truncate (s : Store) (m : Nat) : Store :=
  match s with
  | ⟨nodes, v, r, ids, bids⟩ =>
    let (ids, bids) := dropIds nodes m ids bids
    ⟨nodes.shrink m, v.shrink m, r.shrink m, ids, bids⟩

/-- Keep the ids below `m` and copy what `roots` reach above them, in id order; the roots' new ids. Every other id
at or above `m` is dropped, with its hash entry. The sweep calls it after each value (the store is
append-only, so without it every intermediate term of every declaration stays). The caller drops every other reference to ids at or above `m` (contexts, caches). `none` only on a broken marking. -/
def compact (s : Store) (m : Nat) (roots : Array Nat) : Option (Store × Array Nat) :=
  -- `copy` is read before `truncate` takes `s` apart
  let copy := copyList s m (marks s m roots)
  do
    let (t, remap) ← replay m copy (s.truncate m) {}
    let rs ← roots.mapM (image m remap)
    pure (t, rs)

theorem tmOf_push_lt {v : TArr VExpr} {e : VExpr} {i : Nat} (h : i < v.size) : tmOf (v.push e) i = tmOf v i := by
  simp only [tmOf, TArr.getElem?_push_lt h]

theorem denote_push {v : TArr VExpr} {e : VExpr} {x : Node} (h : x.Below v.size) :
    x.denote (v.push e) = x.denote v := by
  cases x <;> simp only [Node.denote, Node.Below] at h ⊢ <;> simp only [tmOf_push_lt h.1, tmOf_push_lt h.2]

theorem range_push {r : TArr Nat} {k : Nat} {x : Node} (h : x.Below r.size) : x.range (r.push k) = x.range r := by
  cases x <;> simp only [Node.range, Node.Below] at h ⊢ <;>
    simp only [TArr.getElem?_push_lt h.1, TArr.getElem?_push_lt h.2]

theorem closed_denote {s : Store} (hs : s.Inv) (x : Node) : (x.denote s.v).ClosedN (x.range s.r) := by
  have hc := hs.closed
  cases x with
  | bvar i => exact Nat.lt_succ_self i
  | sort _ => trivial
  | const _ _ => trivial
  | app f a => exact ⟨(hc f).mono (Nat.le_max_left ..), (hc a).mono (Nat.le_max_right ..)⟩
  | lam A b | pi A b =>
    refine ⟨(hc A).mono ?_, (hc b).mono ?_⟩ <;> simp only [Node.range, rng] <;> omega

theorem push_spec {s : Store} (hs : s.Inv) {x : Node} (hx : x.Below s.size) :
    (s.push x).1.Inv ∧ Le s (s.push x).1 ∧ (s.push x).2 < (s.push x).1.size ∧
      (s.push x).1.tm (s.push x).2 = x.denote s.v := by
  have hv : x.Below s.v.size := hs.v_size ▸ hx
  have hr : x.Below s.r.size := hs.r_size ▸ hx
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [push_eq, TArr.size_push, hs.v_size]
  · simp only [push_eq, TArr.size_push, hs.r_size]
  · intro i y hy
    simp only [push_eq, TArr.getElem?_push] at hy
    split at hy
    · cases hy; subst i
      refine ⟨hx, ?_⟩
      simp only [push_eq, tm, tmOf, ← hs.v_size, TArr.getElem?_push_size, Option.getD_some, denote_push hv]
    · have hi : i < s.size := by
        rcases Nat.lt_or_ge i s.nodes.size with h | h
        · exact h
        · rw [TArr.getElem?_eq_none (by omega)] at hy; cases hy
      have ⟨hb, ht⟩ := hs.node i y hy
      refine ⟨hb, ?_⟩
      have hvi : i < s.v.size := hs.v_size ▸ hi
      have hbv : y.Below s.v.size := by
        cases y <;> simp only [Node.Below] at hb ⊢ <;> omega
      simp only [push_eq, tm, tmOf_push_lt hvi, denote_push hbv]; exact ht
  · intro i
    by_cases h1 : i = s.nodes.size
    · subst h1
      have hv' : (s.push x).1.tm s.nodes.size = x.denote s.v := by
        simp only [push_eq, tm, tmOf, ← hs.v_size, TArr.getElem?_push_size, Option.getD_some]
      have hr' : (s.push x).1.rng s.nodes.size = x.range s.r := by
        simp only [push_eq, rng, ← hs.r_size, TArr.getElem?_push_size, Option.getD_some]
      rw [hv', hr']; exact closed_denote hs x
    · have hv1 : ¬i = s.v.size := hs.v_size ▸ h1
      have hr1 : ¬i = s.r.size := hs.r_size ▸ h1
      have hv' : (s.push x).1.tm i = s.tm i := by
        simp only [push_eq, tm, tmOf, TArr.getElem?_push, hv1, ↓reduceIte]
      have hr' : (s.push x).1.rng i = s.rng i := by
        simp only [push_eq, rng, TArr.getElem?_push, hr1, ↓reduceIte]
      rw [hv', hr']; exact hs.closed i
  · simp only [push_eq, size, TArr.size_push]; omega
  · intro i hi
    simp only [push_eq, tm, tmOf_push_lt (hs.v_size ▸ hi : i < s.v.size)]
  · simp only [push_eq, size, TArr.size_push]; omega
  · simp only [push_eq, tm, tmOf, ← hs.v_size, TArr.getElem?_push_size, Option.getD_some]

theorem Node.below_normLv {n : Nat} {x : Node} (h : x.Below n) : x.normLv.Below n := by
  cases x <;> exact h

theorem internRaw_spec {s : Store} (hs : s.Inv) {x : Node} (hx : x.Below s.size) :
    (s.internRaw x).1.Inv ∧ Le s (s.internRaw x).1 ∧ (s.internRaw x).2 < (s.internRaw x).1.size ∧
      (s.internRaw x).1.tm (s.internRaw x).2 = x.denote s.v := by
  unfold internRaw
  split
  · split
    · rename_i j _ hj
      refine ⟨hs, Le.refl s, ?_, (hs.node j x hj).2⟩
      rcases Nat.lt_or_ge j s.nodes.size with h | h
      · exact h
      · rw [TArr.getElem?_eq_none h] at hj; cases hj
    · exact push_spec hs hx
  · exact push_spec hs hx

theorem intern_spec {s : Store} (hs : s.Inv) {x : Node} (hx : x.Below s.size) :
    (s.intern x).1.Inv ∧ Le s (s.intern x).1 ∧ (s.intern x).2 < (s.intern x).1.size ∧
      (s.intern x).1.tm (s.intern x).2 = x.normLv.denote s.v :=
  internRaw_spec hs (Node.below_normLv hx)

theorem _root_.Sgcheck.U.TArr.size_shrink {α : Type} (a : TArr α) (m : Nat) : (a.shrink m).size = min m a.size := by
  cases a with
  | mk b t =>
    simp only [TArr.shrink]
    split
    · simp only [TArr.size, Array.size_shrink]; omega
    · simp only [TArr.size, Array.size_shrink, List.size_toArray, List.length_nil]; omega

theorem array_getElem?_shrink {α : Type} {xs : Array α} {m i : Nat} (h : i < m) : (xs.shrink m)[i]? = xs[i]? := by
  rw [← Array.getElem?_toList, Array.toList_shrink, List.getElem?_take_of_lt h, Array.getElem?_toList]

theorem _root_.Sgcheck.U.TArr.getElem?_shrink {α : Type} (a : TArr α) {m i : Nat} (h : i < m) :
    (a.shrink m)[i]? = a[i]? := by
  rw [TArr.getElem?_def, TArr.getElem?_def]
  cases a with
  | mk b t =>
    simp only [TArr.shrink]
    split
    · simp only [TArr.get?]
      split
      · rfl
      · exact array_getElem?_shrink (by omega)
    · simp only [TArr.get?, Array.size_shrink]
      rw [if_pos (by omega), if_pos (by omega), array_getElem?_shrink h]

theorem truncate_spec {s : Store} {m : Nat} (hs : s.Inv) (hm : m ≤ s.size) :
    (s.truncate m).Inv ∧ (s.truncate m).size = m ∧ ∀ i, i < m → (s.truncate m).tm i = s.tm i := by
  obtain ⟨nodes, v, r, ids, bids⟩ := s
  simp only [truncate]
  have hv : v.size = nodes.size := hs.v_size
  have hr : r.size = nodes.size := hs.r_size
  simp only [size] at hm
  have tmE : ∀ i, i < m → tmOf (v.shrink m) i = tmOf v i := fun i h => by
    simp only [tmOf, TArr.getElem?_shrink v h]
  have tmN : ∀ i, m ≤ i → tmOf (v.shrink m) i = tmOf v nodes.size := fun i h => by
    simp only [tmOf, TArr.getElem?_eq_none (by rw [TArr.size_shrink]; omega : (v.shrink m).size ≤ i),
      TArr.getElem?_eq_none (by omega : v.size ≤ nodes.size)]
  have rgE : ∀ i, i < m → (r.shrink m)[i]?.getD 0 = r[i]?.getD 0 := fun i h => by
    rw [TArr.getElem?_shrink r h]
  have rgN : ∀ i, m ≤ i → (r.shrink m)[i]?.getD 0 = r[nodes.size]?.getD 0 := fun i h => by
    rw [TArr.getElem?_eq_none (by rw [TArr.size_shrink]; omega : (r.shrink m).size ≤ i),
      TArr.getElem?_eq_none (by omega : r.size ≤ nodes.size)]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, tmE⟩
  · show (v.shrink m).size = (nodes.shrink m).size; rw [TArr.size_shrink, TArr.size_shrink]; omega
  · show (r.shrink m).size = (nodes.shrink m).size; rw [TArr.size_shrink, TArr.size_shrink]; omega
  · intro i x hx
    have hi : i < m := by
      have := TArr.lt_size_of_getElem? hx; rw [TArr.size_shrink] at this; omega
    rw [TArr.getElem?_shrink nodes hi] at hx
    have ⟨hb, ht⟩ := hs.node i x hx
    refine ⟨hb, ?_⟩
    show tmOf (v.shrink m) i = x.denote (v.shrink m)
    rw [tmE i hi]
    refine ht.trans ?_
    cases x with
    | app a b | lam a b | pi a b =>
      simp only [Node.Below] at hb
      simp only [Node.denote, tmE a (by omega), tmE b (by omega)]
    | bvar _ | sort _ | const _ _ => rfl
  · intro i
    show (tmOf (v.shrink m) i).ClosedN ((r.shrink m)[i]?.getD 0)
    rcases Nat.lt_or_ge i m with h | h
    · rw [tmE i h, rgE i h]; exact hs.closed i
    · rw [tmN i h, rgN i h]; exact hs.closed nodes.size
  · show (nodes.shrink m).size = m; rw [TArr.size_shrink]; omega

theorem mapIdsM?_spec {s t : Store} {f : Nat → Option Nat} {x x' : Node} (hx : x.mapIdsM? f = some x')
    (hf : ∀ c j, f c = some j → j < t.size ∧ t.tm j = s.tm c) :
    x'.Below t.size ∧ x'.denote t.v = x.denote s.v := by
  cases x with
  | app a b | lam a b | pi a b =>
    simp only [Node.mapIdsM?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a', ha, b', hb, rfl⟩ := hx
    have ⟨ha1, ha2⟩ := hf a a' ha
    have ⟨hb1, hb2⟩ := hf b b' hb
    refine ⟨⟨ha1, hb1⟩, ?_⟩
    simp only [Node.denote]
    rw [show tmOf t.v a' = tmOf s.v a from ha2, show tmOf t.v b' = tmOf s.v b from hb2]
  | bvar _ | sort _ | const _ _ =>
    simp only [Node.mapIdsM?, Option.some.injEq] at hx
    subst hx; exact ⟨trivial, rfl⟩

/-- The state `replay` keeps: `t` is a store whose first `m` ids are `s`'s, and `remap` sends each copied id to an id
of `t` with the same term. -/
structure ReplayOK (s : Store) (m : Nat) (t : Store) (remap : Std.HashMap Nat Nat) : Prop where
  inv : t.Inv
  size : m ≤ t.size
  pre : ∀ i, i < m → t.tm i = s.tm i
  img : ∀ c j, remap[c]? = some j → j < t.size ∧ t.tm j = s.tm c

theorem ReplayOK.image_ok {s t : Store} {m : Nat} {remap : Std.HashMap Nat Nat} (h : ReplayOK s m t remap) :
    ∀ c j, Store.image m remap c = some j → j < t.size ∧ t.tm j = s.tm c := by
  intro c j hc
  unfold Store.image at hc
  split at hc
  · cases hc; exact ⟨by have := h.size; omega, h.pre c (by assumption)⟩
  · exact h.img c j hc

theorem replay_spec {s : Store} (hs : s.Inv) {m : Nat} :
    ∀ (copy : List (Nat × Node)) (t : Store) (remap : Std.HashMap Nat Nat) {t' remap'},
    (∀ p ∈ copy, s.nodes[p.1]? = some p.2) → ReplayOK s m t remap →
    replay m copy t remap = some (t', remap') → ReplayOK s m t' remap'
  | [], _, _, _, _, _, h, he => by simp only [replay, Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact h
  | (i, x) :: rest, t, remap, _, _, hc, h, he => by
    simp only [replay, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨x', hx', he⟩ := he
    have ⟨hb, hd⟩ := mapIdsM?_spec hx' h.image_ok
    have ⟨hI, hL, hj, htj⟩ := internRaw_spec h.inv hb
    have hsi : s.tm i = x.denote s.v := (hs.node i x (hc (i, x) (List.mem_cons_self ..))).2
    refine replay_spec hs rest _ _ (fun p hp => hc p (List.mem_cons_of_mem _ hp)) ⟨hI, ?_, ?_, ?_⟩ he
    · exact Nat.le_trans h.size hL.size
    · intro k hk; rw [hL.tm k (Nat.lt_of_lt_of_le hk h.size)]; exact h.pre k hk
    · intro c j hcj
      rw [Std.HashMap.getElem?_insert] at hcj
      split at hcj
      · cases hcj; rename_i hic; have := eq_of_beq hic; subst this
        exact ⟨hj, htj.trans (hd.trans hsi.symm)⟩
      · have ⟨h1, h2⟩ := h.img c j hcj
        exact ⟨Nat.lt_of_lt_of_le h1 hL.size, (hL.tm j h1).trans h2⟩

theorem copyList_mem {s : Store} {m : Nat} {keep : Array Bool} :
    ∀ p ∈ copyList s m keep, s.nodes[p.1]? = some p.2 := by
  intro p hp
  simp only [copyList, List.mem_filterMap] at hp
  obtain ⟨k, _, hk⟩ := hp
  split at hk
  · cases h : s.nodes[m + k]? with
    | none => rw [h] at hk; cases hk
    | some x => rw [h] at hk; simp only [Option.map_some, Option.some.injEq] at hk; subst hk; exact h
  · cases hk

theorem list_mapM_some {f : Nat → Option Nat} :
    ∀ {l l' : List Nat}, l.mapM f = some l' → l'.length = l.length ∧ ∀ k (h : k < l.length) (h' : k < l'.length),
      f l[k] = some l'[k]
  | [], l', h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    have ⟨hlen, hel⟩ := list_mapM_some hbs
    refine ⟨by simp only [List.length_cons, hlen], fun k hk hk' => ?_⟩
    cases k with
    | zero => exact hb
    | succ k => exact hel k (by simp only [List.length_cons] at hk; omega) (by simp only [List.length_cons] at hk'; omega)

/-- What `compact` keeps: the store invariant, the ids below the mark, and each root's term. -/
theorem compact_spec {s : Store} {m : Nat} {roots : Array Nat} {t : Store} {rs : Array Nat} (hs : s.Inv)
    (hm : m ≤ s.size) (h : s.compact m roots = some (t, rs)) :
    t.Inv ∧ m ≤ t.size ∧ (∀ i, i < m → t.tm i = s.tm i) ∧ rs.size = roots.size ∧
    ∀ (j : Nat) (hj : j < roots.size) (hj' : j < rs.size), rs[j] < t.size ∧ t.tm rs[j] = s.tm roots[j] := by
  simp only [compact, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨t1, remap⟩, hr, h⟩ := h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rs1, hrs, rfl, rfl⟩ := h
  have ⟨hI0, hz0, hp0⟩ := truncate_spec hs hm
  have h0 : ReplayOK s m (s.truncate m) {} :=
    ⟨hI0, by omega, hp0, fun c j hc => by simp only [Std.HashMap.getElem?_empty] at hc; cases hc⟩
  have hR := replay_spec hs _ _ _ copyList_mem h0 hr
  rw [Array.mapM_eq_mapM_toList] at hrs
  simp only [Option.map_eq_map, Functor.map, Option.map_eq_some_iff] at hrs
  obtain ⟨l', hl', rfl⟩ := hrs
  have ⟨hlen, hel⟩ := list_mapM_some hl'
  refine ⟨hR.inv, hR.size, hR.pre, by simp only [List.size_toArray, hlen, Array.length_toList], ?_⟩
  intro j hj hj'
  have := hR.image_ok _ _ (hel j (by simpa using hj) (by simpa using hj'))
  simpa using this

end Store
end Sgcheck.U
