module

public import Soulgem.SpecK.Defs
public import Sgcheck.U.Store
import all Init.Data.Array.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Grind.Lemmas
import all Init.Prelude
import all Lean.Expr
import all Lean.Level
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import Std.Data.HashMap.Lemmas
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # The source store: kernel `Expr` nodes over child ids -/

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
  | .byteArrayVal x, .byteArrayVal y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse fun e => h (Literal.byteArrayVal.inj e)
  | .natVal _, .strVal _ | .strVal _, .natVal _ | .natVal _, .byteArrayVal _ | .byteArrayVal _, .natVal _
  | .strVal _, .byteArrayVal _ | .byteArrayVal _, .strVal _ => isFalse Literal.noConfusion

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

/-- The child ids of node `n`, packed in radix `n` (each child is below `n`). -/
def SNode.pack (n : Nat) : SNode → Nat
  | .app f a | .lam _ f a _ | .pi _ f a _ => n * f + a
  | .letE _ t w b _ => n * (n * t + w) + b
  | .proj _ _ e => e
  | _ => 0

def nodeAt (e : Expr) (k n : Nat) : SNode :=
  match e with
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c us => .const c us
  | .lit l => .lit l
  | .app .. => .app (k / n) (k % n)
  | .lam x _ _ bi => .lam x (k / n) (k % n) bi
  | .forallE x _ _ bi => .pi x (k / n) (k % n) bi
  | .letE x _ _ _ nd => .letE x (k / n / n) (k / n % n) (k % n) nd
  | .proj S i _ => .proj S i k
  | .mdata .. | .fvar _ | .mvar _ => default

theorem nodeAt_pack {C : Type} {dom : C → Nat → Prop} [GetElem? C Nat Expr dom] (v : C) {n : Nat} {x : SNode}
    (hb : x.Below n) : nodeAt (x.denote v) (x.pack n) n = x := by
  have two : ∀ {f a : Nat}, a < n → (n * f + a) / n = f ∧ (n * f + a) % n = a := fun ha =>
    ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero], by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]⟩
  cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.denote, SNode.pack, nodeAt]
  · rw [(two hb.2).1, (two hb.2).2]
  · rw [(two hb.2).1, (two hb.2).2]
  · rw [(two hb.2).1, (two hb.2).2]
  · rw [(two hb.2.2).1, (two hb.2.2).2, (two hb.2.1).1, (two hb.2.1).2]

/-- The decoder's node table: entry `i` is `nodeAt ex[i] kids[i] i`, 8 bytes per node beside the expressions. -/
structure KTab where
  ex : Array Expr := #[]
  kids : Array Nat := #[]

namespace KTab

@[inline] def size (a : KTab) : Nat := a.kids.size

@[inline] def get (a : KTab) (i : Nat) (h : i < a.size) : SNode := nodeAt (a.ex[i]?.getD default) a.kids[i] i

instance : GetElem? KTab Nat SNode (fun a i => i < a.size) where
  getElem a i h := a.get i h
  getElem? a i := if h : i < a.size then some (a.get i h) else none
  getElem! a i := if h : i < a.size then a.get i h else default

@[inline] def push (a : KTab) (e : Expr) (k : Nat) : KTab := ⟨a.ex.push e, a.kids.push k⟩

/-- The first `m` entries; the expressions are kept (the source store shares them). -/
@[inline] def shrink (a : KTab) (m : Nat) : KTab := ⟨a.ex, a.kids.shrink m⟩

theorem getElem?_def (a : KTab) (i : Nat) : a[i]? = if h : i < a.size then some (a.get i h) else none := rfl

theorem getElem_def (a : KTab) (i : Nat) (h : i < a.size) : a[i] = a.get i h := rfl

theorem getElem?_eq_getElem {a : KTab} {i : Nat} (h : i < a.size) : a[i]? = some a[i] := by
  rw [getElem?_def, dite_eq_left h]; rfl

theorem getElem?_eq_none {a : KTab} {i : Nat} (h : a.size ≤ i) : a[i]? = none := by
  rw [getElem?_def, dite_eq_right (by omega)]

theorem lt_size_of_getElem? {a : KTab} {i : Nat} {x : SNode} (h : a[i]? = some x) : i < a.size := by
  rw [getElem?_def] at h; split at h; · assumption
  · cases h

theorem size_push (a : KTab) (e : Expr) (k : Nat) : (a.push e k).size = a.size + 1 := by
  simp only [push, size, Array.size_push]

theorem size_shrink (a : KTab) (m : Nat) : (a.shrink m).size = min m a.size := by
  simp only [shrink, size, Array.size_shrink]

theorem getElem?_shrink (a : KTab) {m i : Nat} (h : i < m) : (a.shrink m)[i]? = a[i]? := by
  rw [getElem?_def, getElem?_def]
  by_cases hi : i < a.size
  · have hi' : i < (a.shrink m).size := by rw [size_shrink]; omega
    rw [dite_eq_left hi, dite_eq_left hi']
    simp only [get, shrink, Array.getElem_shrink]; rfl
  · rw [dite_eq_right hi, dite_eq_right (by rw [size_shrink]; omega)]

theorem getElem?_push {a : KTab} (hs : a.ex.size = a.size) {x : SNode} (hb : x.Below a.size) (i : Nat) :
    (a.push (x.denote a.ex) (x.pack a.size))[i]? = if i = a.size then some x else a[i]? := by
  rw [getElem?_def, getElem?_def]
  simp only [size_push]
  by_cases he : i = a.size
  · subst he
    rw [dite_eq_left (Nat.lt_succ_self _), ite_eq_left rfl]
    simp only [get, push, size] at hs ⊢
    rw [Array.getElem?_push, ite_eq_left hs.symm, Option.getD_some, Array.getElem_push_eq]
    exact congrArg some (nodeAt_pack _ hb)
  · rw [ite_eq_right he]
    by_cases hi : i < a.size
    · rw [dite_eq_left (by omega), dite_eq_left hi]
      simp only [get, push, size] at hs hi ⊢
      rw [Array.getElem?_push, ite_eq_right (by omega), Array.getElem_push_lt hi]
    · rw [dite_eq_right (by omega), dite_eq_right hi]

end KTab

/-- The source store's node table: the decoder's `KTab` below derived nodes (as `TArr`). -/
structure NTab where
  base : KTab := {}
  top : Array SNode := #[]

namespace NTab

@[inline] def size (a : NTab) : Nat := a.base.size + a.top.size

@[inline] def get? (a : NTab) (i : Nat) : Option SNode :=
  if i < a.base.size then a.base[i]? else a.top[i - a.base.size]?

instance : GetElem? NTab Nat SNode (fun a i => i < a.size) where
  getElem a i h := if hb : i < a.base.size then a.base[i] else a.top[i - a.base.size]'(by unfold size at h; omega)
  getElem? a i := a.get? i
  getElem! a i := (a.get? i).getD default

@[inline] def push (a : NTab) (x : SNode) : NTab :=
  match a with
  | ⟨b, t⟩ => ⟨b, t.push x⟩

def shrink (a : NTab) (m : Nat) : NTab :=
  match a with
  | ⟨b, t⟩ => if b.size ≤ m then ⟨b, t.shrink (m - b.size)⟩ else ⟨b.shrink m, #[]⟩

theorem getElem?_def (a : NTab) (i : Nat) : a[i]? = a.get? i := rfl

theorem size_push (a : NTab) (x : SNode) : (a.push x).size = a.size + 1 := by
  cases a; simp only [push, size, Array.size_push]; omega

theorem getElem?_push (a : NTab) (x : SNode) (i : Nat) :
    (a.push x)[i]? = if i = a.size then some x else a[i]? := by
  rw [getElem?_def, getElem?_def]
  cases a with
  | mk b t =>
    simp only [get?, push, size]
    by_cases h : i < b.size
    · simp only [h, ite_true]; rw [ite_eq_right (by omega)]
    · simp only [h, ite_false, Array.getElem?_push]
      by_cases he : i = b.size + t.size
      · rw [ite_eq_left (by omega), ite_eq_left he]
      · rw [ite_eq_right (by omega), ite_eq_right he]

theorem getElem?_eq_none {a : NTab} {i : Nat} (h : a.size ≤ i) : a[i]? = none := by
  rw [getElem?_def]
  cases a with
  | mk b t =>
    simp only [get?, size] at h ⊢
    rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]

theorem lt_size_of_getElem? {a : NTab} {i : Nat} {x : SNode} (h : a[i]? = some x) : i < a.size := by
  refine Nat.lt_of_not_le fun hle => ?_
  rw [getElem?_eq_none hle] at h; cases h

theorem getElem?_eq_some {a : NTab} {i : Nat} (h : i < a.size) : a[i]? = some (a[i]'h) := by
  rw [getElem?_def]
  cases a with
  | mk b t =>
    simp only [size] at h
    show (if i < b.size then b[i]? else t[i - b.size]?) =
      some (if hb : i < b.size then b[i] else t[i - b.size]'(by omega))
    by_cases hb : i < b.size
    · rw [ite_eq_left hb, dite_eq_left hb, KTab.getElem?_eq_getElem hb]
    · rw [ite_eq_right hb, dite_eq_right hb, Array.getElem?_eq_getElem (by omega)]

theorem exists_of_lt {a : NTab} {i : Nat} (h : i < a.size) : ∃ x, a[i]? = some x := ⟨_, getElem?_eq_some h⟩

theorem size_shrink (a : NTab) (m : Nat) : (a.shrink m).size = min m a.size := by
  cases a with
  | mk b t =>
    simp only [shrink]
    split
    · simp only [size, Array.size_shrink]; omega
    · simp only [size, KTab.size_shrink, List.size_toArray, List.length_nil]; omega

theorem getElem?_shrink (a : NTab) {m i : Nat} (h : i < m) : (a.shrink m)[i]? = a[i]? := by
  rw [getElem?_def, getElem?_def]
  cases a with
  | mk b t =>
    simp only [shrink]
    split
    · simp only [get?]
      split
      · rfl
      · rw [← Array.getElem?_toList, Array.toList_shrink, List.getElem?_take_of_lt (by omega),
          Array.getElem?_toList]
    · simp only [get?, KTab.size_shrink]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), KTab.getElem?_shrink b h]

theorem getElem?_base (b : KTab) (i : Nat) : (⟨b, #[]⟩ : NTab)[i]? = b[i]? := by
  rw [getElem?_def]
  simp only [get?]
  split
  · rfl
  · rename_i h
    rw [KTab.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp

end NTab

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
    · rw [ite_eq_left hb, dite_eq_left hb, Array.getElem?_eq_getElem hb]
    · rw [ite_eq_right hb, dite_eq_right hb, Array.getElem?_eq_getElem (by omega)]

theorem tmOfE_base (a : Array Expr) (i : Nat) : tmOfE (⟨a, #[]⟩ : TArr Expr) i = tmOfE a i := by
  simp only [tmOfE, TArr.getElem?_base]

theorem SNode.denote_base (a : Array Expr) (x : SNode) : x.denote (⟨a, #[]⟩ : TArr Expr) = x.denote a := by
  cases x <;> simp only [SNode.denote, tmOfE_base]

structure SStore where
  nodes : NTab := {}
  r : NArr := {}
  ids : Std.HashMap SNode Nat := {}
  den : Nat → Expr → Prop := fun _ _ => False

/-- A proof-only table: `f` on `[0, n)`. -/
structure GTab where
  f : Nat → Expr
  n : Nat

instance : GetElem? GTab Nat Expr (fun a i => i < a.n) where
  getElem a i _ := a.f i
  getElem? a i := if i < a.n then some (a.f i) else none
  getElem! a i := if i < a.n then a.f i else default

@[inline] def GTab.size (a : GTab) : Nat := a.n

theorem GTab.getElem?_def (a : GTab) (i : Nat) : a[i]? = if i < a.n then some (a.f i) else none := rfl

def gden (g : Nat → Expr) : Nat → Expr → Prop := fun i e => e = g i

theorem epsilon_gden (g : Nat → Expr) (i : Nat) : Classical.epsilon (gden g i) = g i :=
  Classical.epsilon_spec (p := gden g i) ⟨g i, rfl⟩

/-- The mark of a cut child; the export never writes an `mvar`. -/
def freedE : Expr := .mvar ⟨`_sgfreed⟩

def hollowApp : Expr := .app freedE freedE

/-- `e` with its children cut; `nodeAt` reads it as `e` (`nodeAt_hollow`). -/
def hollow : Expr → Expr
  | .app .. => hollowApp
  | .lam x _ _ bi => .lam x freedE freedE bi
  | .forallE x _ _ bi => .forallE x freedE freedE bi
  | .letE x _ _ _ nd => .letE x freedE freedE freedE nd
  | .proj S i _ => .proj S i freedE
  | e => e

def isHollow : Expr → Bool
  | .mvar _ | .app (.mvar _) _ | .lam _ (.mvar _) _ _ | .forallE _ (.mvar _) _ _ | .letE _ (.mvar _) _ _ _
  | .proj _ _ (.mvar _) => true
  | _ => false

/-- The decoder's cell of base id `i`, unless hollowed. -/
def NTab.cellE (a : NTab) (i : Nat) : Option Expr :=
  if i < a.base.size then
    match a.base.ex[i]? with
    | some e => if isHollow e then none else some e
    | none => none
  else none

abbrev EMemo := Std.HashMap Nat Expr

/-- `m` behind the cell and the memo of id `i`; `m`'s answer is memoized. -/
@[inline] def memoWrap (a : NTab) (i : Nat) (m : EStateM Unit EMemo Expr) : EStateM Unit EMemo Expr := fun em =>
  match a.cellE i with
  | some e => .ok e em
  | none =>
    match em[i]? with
    | some e => .ok e em
    | none =>
      match m em with
      | .ok e em' => .ok e (em'.insert i e)
      | .error u em' => .error u em'

/-- The expression of id `i`: the decoder's cell, else rebuilt from the node table and memoized. -/
def exprGo (a : NTab) (i : Nat) : EStateM Unit EMemo Expr :=
  memoWrap a i fun em => (match a[i]? with
      | some (.bvar b) => pure (.bvar b)
      | some (.sort u) => pure (.sort u)
      | some (.const c us) => pure (.const c us)
      | some (.lit l) => pure (.lit l)
      | some (.app f x) => if _hb : f < i ∧ x < i then do pure (.app (← exprGo a f) (← exprGo a x)) else throw ()
      | some (.lam y t b bi) =>
        if _hb : t < i ∧ b < i then do pure (.lam y (← exprGo a t) (← exprGo a b) bi) else throw ()
      | some (.pi y t b bi) =>
        if _hb : t < i ∧ b < i then do pure (.forallE y (← exprGo a t) (← exprGo a b) bi) else throw ()
      | some (.letE y t w b nd) =>
        if _hb : t < i ∧ w < i ∧ b < i then do pure (.letE y (← exprGo a t) (← exprGo a w) (← exprGo a b) nd)
        else throw ()
      | some (.proj S k e) => if _hb : e < i then do pure (.proj S k (← exprGo a e)) else throw ()
      | none => throw () : EStateM Unit EMemo Expr) em
termination_by i
decreasing_by all_goals omega

def NTab.exprOf (a : NTab) (i : Nat) : Option Expr :=
  match exprGo a i {} with
  | .ok e _ => some e
  | .error .. => none

def KTab.exprOf (kt : KTab) (i : Nat) : Option Expr := NTab.exprOf ⟨kt, #[]⟩ i

def SStore.exprOf (s : SStore) (i : Nat) : Option Expr := s.nodes.exprOf i

namespace SStore

@[inline] def size (s : SStore) : Nat := s.nodes.size
noncomputable def v (s : SStore) : GTab := ⟨fun i => Classical.epsilon (s.den i), s.nodes.size⟩
noncomputable def tm (s : SStore) (i : Nat) : Expr := tmOfE s.v i
@[inline] def rng (s : SStore) (i : Nat) : Nat := s.r[i]?.getD 0

/-- Append `x`; `share` also records it for `intern` (the decoder's records need not: the export shares them). -/
@[inline] def push (s : SStore) (x : SNode) (share : Bool := true) : SStore × Nat :=
  match s with
  | ⟨nodes, r, ids, _⟩ =>
    let n := nodes.size
    let k := x.range r
    (⟨nodes.push x, r.push k, if share then ids.insert x n else ids,
      gden fun i => if i = n then x.denote s.v else s.v.f i⟩, n)

/-- The id of `x`: an existing node equal to it, else a new one. -/
def intern (s : SStore) (x : SNode) : SStore × Nat :=
  match s.ids[x]? with
  | some j => if s.nodes[j]? = some x then (s, j) else s.push x
  | none => s.push x

def truncate (s : SStore) (n : Nat) : SStore :=
  match s with
  | ⟨nodes, r, ids, den⟩ => Id.run do
    let mut ids := ids
    for k in [n:nodes.size] do
      if let some x := nodes[k]? then
        if ids[x]? == some k then ids := ids.erase x
    return ⟨nodes.shrink n, r.shrink n, ids, den⟩

/-- Cut the children of base id `i` (`hollow`); the node table reads the same (`free_ext`). -/
def hollowAt (s : SStore) (i : Nat) : SStore :=
  match s with
  | ⟨⟨⟨ex, kids⟩, top⟩, r, ids, den⟩ =>
    ⟨⟨⟨if i < kids.size then ex.modify i hollow else ex, kids⟩, top⟩, r, ids, den⟩

/-- `hollowAt (lo + k)` for each set bit `k < fuel` of `byte`. -/
def hollowByte (lo : Nat) (byte : UInt8) : Nat → SStore → SStore
  | 0, s => s
  | k + 1, s => hollowByte lo byte k (if (byte >>> k.toUInt8) &&& 1 = 1 then s.hollowAt (lo + k) else s)

/-- Cut base ids `lo + j` for each set bit `j` of `mask` (bit `j % 8` of byte `j / 8`). -/
def free (s : SStore) (lo : Nat) (mask : ByteArray) : SStore := go s 0
where
  go (s : SStore) (b : Nat) : SStore :=
    if h : b < mask.size then
      let byte := mask[b]
      go (if byte = 0 then s else hollowByte (lo + 8 * b) byte 8 s) (b + 1)
    else s
  termination_by mask.size - b

/-- Hollow binder cells by binder name and `hoKey` tag. -/
abbrev HoCache := Std.HashMap (Name × Nat) Expr

def biTag : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

def hoKey : Expr → Option (Name × Nat)
  | .lam x _ _ bi => some (x, biTag bi)
  | .forallE x _ _ bi => some (x, biTag bi + 4)
  | _ => none

/-- `hollow e`, one cell per binder key (`hollowC_spec`). -/
def hollowC (c : HoCache) (e : Expr) : Expr × HoCache :=
  match hoKey e with
  | none => (hollow e, c)
  | some k =>
    match c[k]? with
    | some h => (h, c)
    | none => let h := hollow e; (h, c.insert k h)

def hollowAtC (p : SStore × HoCache) (i : Nat) : SStore × HoCache :=
  match p with
  | (⟨⟨⟨ex, kids⟩, top⟩, r, ids, den⟩, c) =>
    if i < kids.size then
      match ex[i]? with
      | some e =>
        let (h, c') := hollowC c e
        (⟨⟨⟨ex.set! i h, kids⟩, top⟩, r, ids, den⟩, c')
      | none => (⟨⟨⟨ex, kids⟩, top⟩, r, ids, den⟩, c)
    else (⟨⟨⟨ex, kids⟩, top⟩, r, ids, den⟩, c)

def hollowByteC (lo : Nat) (byte : UInt8) : Nat → SStore × HoCache → SStore × HoCache
  | 0, p => p
  | k + 1, p => hollowByteC lo byte k (if (byte >>> k.toUInt8) &&& 1 = 1 then hollowAtC p (lo + k) else p)

def freeGoC (lo : Nat) (mask : ByteArray) (p : SStore × HoCache) (b : Nat) : SStore × HoCache :=
  if h : b < mask.size then
    let byte := mask[b]
    freeGoC lo mask (if byte = 0 then p else hollowByteC (lo + 8 * b) byte 8 p) (b + 1)
  else p
termination_by mask.size - b

/-- `free` with shared hollow binder cells (`free_eq_freeC`). -/
def freeC (s : SStore) (lo : Nat) (mask : ByteArray) : SStore := (freeGoC lo mask (s, {}) 0).1

def HoOK (c : HoCache) : Prop := ∀ e k h, hoKey e = some k → c[k]? = some h → h = hollow e

theorem biTag_lt (bi : BinderInfo) : biTag bi < 4 := by cases bi <;> simp only [biTag] <;> omega

def tagBi : Nat → BinderInfo
  | 0 => .default | 1 => .implicit | 2 => .strictImplicit | _ => .instImplicit

def hoMk (k : Name × Nat) : Expr :=
  if k.2 < 4 then .lam k.1 freedE freedE (tagBi k.2) else .forallE k.1 freedE freedE (tagBi (k.2 - 4))

theorem tagBi_biTag (bi : BinderInfo) : tagBi (biTag bi) = bi := by cases bi <;> rfl

theorem hollow_eq_hoMk {e : Expr} {k : Name × Nat} (h : hoKey e = some k) : hollow e = hoMk k := by
  cases e <;> simp only [hoKey, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · rename_i bi
    simp only [hollow, hoMk, biTag_lt bi, ite_true, tagBi_biTag]
  · rename_i bi
    have := biTag_lt bi
    simp only [hollow, hoMk, show ¬ biTag bi + 4 < 4 by omega, ite_false, Nat.add_sub_cancel, tagBi_biTag]

theorem hollow_of_hoKey {e e' : Expr} {k : Name × Nat} (h : hoKey e = some k) (h' : hoKey e' = some k) :
    hollow e = hollow e' := by
  rw [hollow_eq_hoMk h, hollow_eq_hoMk h']

theorem HoOK.empty : HoOK {} := fun _ _ _ _ h => by simp only [Std.HashMap.getElem?_empty, reduceCtorEq] at h

theorem hollowC_spec {c : HoCache} (hc : HoOK c) (e : Expr) :
    (hollowC c e).1 = hollow e ∧ HoOK (hollowC c e).2 := by
  unfold hollowC
  split
  · exact ⟨rfl, hc⟩
  · rename_i k hk
    split
    · rename_i h hh
      exact ⟨hc e k h hk hh, hc⟩
    · refine ⟨rfl, fun e' k' h' hk' hh => ?_⟩
      rw [Std.HashMap.getElem?_insert] at hh
      split at hh
      · rename_i heq
        have := eq_of_beq heq
        subst this
        cases hh
        exact hollow_of_hoKey hk hk'
      · exact hc e' k' h' hk' hh

theorem hollowAtC_spec (p : SStore × HoCache) (hc : HoOK p.2) (i : Nat) :
    (hollowAtC p i).1 = p.1.hollowAt i ∧ HoOK (hollowAtC p i).2 := by
  obtain ⟨⟨⟨⟨ex, kids⟩, top⟩, r, ids, den⟩, c⟩ := p
  simp only [hollowAtC, hollowAt]
  split
  · split
    · rename_i e he
      have hs := hollowC_spec hc e
      refine ⟨?_, hs.2⟩
      rw [hs.1]
      dsimp only
      congr 3
      apply Array.ext_getElem?
      intro j
      rw [Array.set!, Array.getElem?_setIfInBounds, Array.getElem?_modify]
      by_cases hij : i = j
      · subst hij
        have hlt : i < ex.size := (Array.getElem?_eq_some_iff.1 he).1
        simp only [ite_true, hlt, he, Option.map_some]
      · simp only [hij, ite_false]
    · rename_i he
      refine ⟨?_, hc⟩
      dsimp only
      congr 3
      apply Array.ext_getElem?
      intro j
      rw [Array.getElem?_modify]
      by_cases hij : i = j
      · subst hij; simp only [ite_true, he, Option.map_none]
      · simp only [hij, ite_false]
  · exact ⟨rfl, hc⟩

theorem hollowByteC_spec (lo : Nat) (byte : UInt8) :
    ∀ (k : Nat) (p : SStore × HoCache), HoOK p.2 →
      (hollowByteC lo byte k p).1 = hollowByte lo byte k p.1 ∧ HoOK (hollowByteC lo byte k p).2
  | 0, _, hc => ⟨rfl, hc⟩
  | k + 1, p, hc => by
    simp only [hollowByteC, hollowByte]
    split
    · have h1 := hollowAtC_spec p hc (lo + k)
      have h2 := hollowByteC_spec lo byte k _ h1.2
      exact ⟨h2.1.trans (by rw [h1.1]), h2.2⟩
    · exact hollowByteC_spec lo byte k p hc

theorem freeGoC_spec (lo : Nat) (mask : ByteArray) (p : SStore × HoCache) (hc : HoOK p.2) (b : Nat) :
    (freeGoC lo mask p b).1 = free.go lo mask p.1 b ∧ HoOK (freeGoC lo mask p b).2 := by
  unfold freeGoC free.go
  split
  · dsimp only
    by_cases hb : mask[b] = 0
    · simp only [hb, ite_true]
      exact freeGoC_spec lo mask p hc (b + 1)
    · simp only [hb, ite_false]
      have h1 := hollowByteC_spec (lo + 8 * b) mask[b] 8 p hc
      have h2 := freeGoC_spec lo mask _ h1.2 (b + 1)
      exact ⟨h2.1.trans (by rw [h1.1]), h2.2⟩
  · exact ⟨rfl, hc⟩
termination_by mask.size - b

@[csimp] theorem free_eq_freeC : @free = @freeC := by
  funext s lo mask
  exact ((freeGoC_spec lo mask (s, {}) HoOK.empty 0).1).symm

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

abbrev SMS := SStore × Std.HashMap (Nat × Nat) Nat × Std.HashMap (Nat × Nat × Nat) Nat

abbrev SOpM := EStateM Unit SMS

@[inline] def smk (x : SNode) : SOpM Nat := fun (s, m, l) => let (s', j) := s.intern x; .ok j (s', m, l)

/-- As `Sgcheck.U.rd`: a read without a second reference to the state. -/
@[inline] def srd {α : Type} (f : SMS → α) : SOpM α := fun st => .ok (f st) st

/-- `liftE n e k` of id `i`. -/
def sliftGo (n : Nat) (i k : Nat) : SOpM Nat := do
  if (← srd (·.1.rng i)) ≤ k then return i
  if let some j := (← srd (·.2.2[(n, i, k)]?)) then return j
  let j ← match (← srd (·.1.nodes[i]?)) with
    | some (.bvar b) => smk (.bvar (if b < k then b else b + n))
    | some (.app f a) =>
      if _hb : f < i ∧ a < i then do smk (.app (← sliftGo n f k) (← sliftGo n a k)) else throw ()
    | some (.lam x t b bi) =>
      if hb : t < i ∧ b < i then do smk (.lam x (← sliftGo n t k) (← sliftGo n b (k + 1)) bi) else throw ()
    | some (.pi x t b bi) =>
      if hb : t < i ∧ b < i then do smk (.pi x (← sliftGo n t k) (← sliftGo n b (k + 1)) bi) else throw ()
    | some (.letE x t w b nd) =>
      if hb : t < i ∧ w < i ∧ b < i then do
        smk (.letE x (← sliftGo n t k) (← sliftGo n w k) (← sliftGo n b (k + 1)) nd)
      else throw ()
    | some (.proj S f e) => if _hb : e < i then do smk (.proj S f (← sliftGo n e k)) else throw ()
    | some (.sort _) | some (.const ..) | some (.lit _) => pure i
    | none => throw ()
  modify fun (s, m, l) => (s, m, l.insert (n, i, k) j)
  return j
termination_by i
decreasing_by all_goals omega

def sinstGo (v : Nat) (i k : Nat) : SOpM Nat := do
  if (← srd (·.1.rng i)) ≤ k then return i
  if let some j := (← srd (·.2.1[(i, k)]?)) then return j
  let j ← match (← srd (·.1.nodes[i]?)) with
    | some (.bvar b) =>
      if b < k then pure i
      else if b = k then sliftGo k v 0
      else smk (.bvar (b - 1))
    | some (.app f a) =>
      if _hb : f < i ∧ a < i then do smk (.app (← sinstGo v f k) (← sinstGo v a k)) else throw ()
    | some (.lam x t b bi) =>
      if hb : t < i ∧ b < i then do smk (.lam x (← sinstGo v t k) (← sinstGo v b (k + 1)) bi) else throw ()
    | some (.pi x t b bi) =>
      if hb : t < i ∧ b < i then do smk (.pi x (← sinstGo v t k) (← sinstGo v b (k + 1)) bi) else throw ()
    | some (.letE x t w b nd) =>
      if hb : t < i ∧ w < i ∧ b < i then do
        smk (.letE x (← sinstGo v t k) (← sinstGo v w k) (← sinstGo v b (k + 1)) nd)
      else throw ()
    | some (.proj S f e) => if _hb : e < i then do smk (.proj S f (← sinstGo v e k)) else throw ()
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
  rsz : s.r.size = s.nodes.size
  node : ∀ {i} {x : SNode}, s.nodes[i]? = some x → x.Below i ∧ s.v[i]? = some (x.denote s.v) ∧ s.r[i]? = some (x.range s.r)
  cell : ∀ {i : Nat} {e : Expr}, s.nodes.cellE i = some e → s.v[i]? = some e

theorem Inv.vsz {s : SStore} (_ : Inv s) : s.v.size = s.nodes.size := rfl

theorem GTab.lt_of_getElem? {a : GTab} {i : Nat} {e : Expr} (h : a[i]? = some e) : i < a.n := by
  rw [GTab.getElem?_def] at h
  split at h
  · assumption
  · cases h

theorem tm_of_v {s : SStore} {i : Nat} {e : Expr} (h : s.v[i]? = some e) : s.tm i = e := by
  simp only [SStore.tm, tmOfE, h, Option.getD_some]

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
  NTab.lt_size_of_getElem? h

theorem Inv.tm_node {s : SStore} (hs : Inv s) {i : Nat} {x : SNode} (h : s.nodes[i]? = some x) :
    s.tm i = x.denote s.v := by
  simp only [SStore.tm, tmOfE, (hs.node h).2.1, Option.getD_some]

theorem Inv.rng_node {s : SStore} (hs : Inv s) {i : Nat} {x : SNode} (h : s.nodes[i]? = some x) :
    s.rng i = x.range s.r := by
  simp only [SStore.rng, (hs.node h).2.2, Option.getD_some]

theorem Inv.cl {s : SStore} (hs : Inv s) : ∀ i, i < s.size → Cl (s.rng i) (s.tm i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    obtain ⟨x, hx⟩ : ∃ x, s.nodes[i]? = some x := NTab.exists_of_lt hi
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

theorem range_pushT (r : NArr) (d : Nat) {i : Nat} {x : SNode} (hb : x.Below i) (hi : i ≤ r.size) :
    x.range (r.push d) = x.range r := by
  have key : ∀ c, c < i → (r.push d)[c]?.getD 0 = r[c]?.getD 0 := fun c hc => by
    simp only [NArr.getElem?_push, show c ≠ r.size by omega, ite_false]
  cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.range]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2]
  · rw [key _ hb.1, key _ hb.2.1, key _ hb.2.2]
  · rw [key _ hb]

theorem denote_congr {C C' : Type} {dom : C → Nat → Prop} {dom' : C' → Nat → Prop} [GetElem? C Nat Expr dom]
    [GetElem? C' Nat Expr dom'] {v : C} {v' : C'} {i : Nat} {x : SNode} (hb : x.Below i)
    (h : ∀ c, c < i → tmOfE v' c = tmOfE v c) : x.denote v' = x.denote v := by
  cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.denote]
  · rw [h _ hb.1, h _ hb.2]
  · rw [h _ hb.1, h _ hb.2]
  · rw [h _ hb.1, h _ hb.2]
  · rw [h _ hb.1, h _ hb.2.1, h _ hb.2.2]
  · rw [h _ hb]

theorem push_v (s : SStore) (x : SNode) (sh : Bool) :
    (s.push x sh).1.v = ⟨fun i => if i = s.size then x.denote s.v else s.v.f i, s.size + 1⟩ := by
  obtain ⟨nodes, r, ids, den⟩ := s
  simp only [SStore.push, SStore.v, SStore.size, NTab.size_push]
  congr 1
  funext i
  exact epsilon_gden _ i

theorem push_spec {s : SStore} (hs : Inv s) {x : SNode} (hb : x.Below s.size) (sh : Bool) :
    Inv (s.push x sh).1 ∧ (s.push x sh).2 = s.size ∧ Ext s (s.push x sh).1 ∧
      (s.push x sh).1.tm s.size = x.denote s.v := by
  have hV := push_v s x sh
  have vnew : (s.push x sh).1.v[s.size]? = some (x.denote s.v) := by
    simp only [hV, GTab.getElem?_def, Nat.lt_succ_self, ite_true]
  have vold : ∀ i, i < s.size → (s.push x sh).1.v[i]? = s.v[i]? := fun i hi => by
    simp only [hV, GTab.getElem?_def, show i < s.size + 1 by omega, show i ≠ s.size by omega,
      show i < s.v.n from hi, ite_true, ite_false]
  have hcong : ∀ {i} {y : SNode}, y.Below i → i ≤ s.size → y.denote (s.push x sh).1.v = y.denote s.v :=
    fun hy hi => denote_congr hy fun c hc => by simp only [tmOfE, vold c (by omega)]
  have hd := hcong hb (Nat.le_refl _)
  obtain ⟨⟨b, t⟩, r, ids, den⟩ := s
  have hr : r.size = b.size + t.size := hs.rsz
  have hb' : x.Below (b.size + t.size) := hb
  have hrg : x.range (r.push (x.range r)) = x.range r := range_pushT r _ hb' (by omega)
  refine ⟨⟨?_, ?_, fun {i e} he => ?_⟩, rfl, ⟨?_, ?_, fun {i} hi => vold i hi, ?_⟩, ?_⟩
  · simp only [SStore.push, NTab.push, NArr.size_push, NTab.size, Array.size_push]; omega
  · intro i y hy
    simp only [SStore.push, NTab.getElem?_push] at hy
    split at hy
    · rename_i hi; cases hy; subst hi
      refine ⟨hb', vnew.trans (congrArg some hd.symm), ?_⟩
      simp only [SStore.push, NArr.getElem?_push, NTab.size, show r.size = b.size + t.size from hr, ite_true, hrg]
    · rename_i hi
      have hlt : i < b.size + t.size := NTab.lt_size_of_getElem? hy
      obtain ⟨h1, h2, h3⟩ := hs.node (x := y) hy
      refine ⟨h1, ?_, ?_⟩
      · rw [vold i hlt, hcong h1 (Nat.le_of_lt hlt)]; exact h2
      · simp only [SStore.push, NArr.getElem?_push, show i ≠ r.size by omega, ite_false,
          range_pushT r _ h1 (by omega)]; exact h3
  · have h := hs.cell (e := e) he
    rw [vold i (GTab.lt_of_getElem? h)]; exact h
  · simp only [SStore.size, SStore.push, NTab.size_push]; omega
  · intro i hi
    simp only [SStore.size, NTab.size] at hi
    simp only [SStore.push, NTab.getElem?_push, show i ≠ NTab.size ⟨b, t⟩ from (by simp only [NTab.size]; omega),
      ite_false]
  · intro i hi
    simp only [SStore.size, NTab.size] at hi
    simp only [SStore.push, NArr.getElem?_push, show i ≠ r.size by omega, ite_false]
  · exact tm_of_v vnew

theorem push_size (s : SStore) (x : SNode) (sh : Bool) : (s.push x sh).1.size = s.size + 1 := by
  obtain ⟨nodes, r, ids, den⟩ := s
  simp only [SStore.push, SStore.size, NTab.size_push]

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
  · split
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
        obtain ⟨x, hx⟩ : ∃ x, c.1.nodes[i]? = some x := NTab.exists_of_lt hi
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
        obtain ⟨x, hx⟩ : ∃ x, c.1.nodes[i]? = some x := NTab.exists_of_lt hi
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
      rw [Array.getElem?_eq_getElem h, ite_eq_left hn, Array.getElem?_eq_getElem ha, Array.getElem_shrink]
    · have h : ¬ i < (a.shrink n).size := by rw [Array.size_shrink]; omega
      rw [Array.getElem?_eq_none (by omega), ite_eq_left hn, Array.getElem?_eq_none (by omega)]
  · have h : ¬ i < (a.shrink n).size := by rw [Array.size_shrink]; omega
    rw [Array.getElem?_eq_none (by omega), ite_eq_right hn]

theorem NTab.shrink_get? (a : NTab) (n i : Nat) : (a.shrink n)[i]? = if i < n then a[i]? else none := by
  by_cases hn : i < n
  · rw [ite_eq_left hn, NTab.getElem?_shrink a hn]
  · rw [ite_eq_right hn]; exact NTab.getElem?_eq_none (by rw [NTab.size_shrink]; omega)

theorem SStore.truncate_eq (s : SStore) (n : Nat) :
    ∃ ids', s.truncate n = ⟨s.nodes.shrink n, s.r.shrink n, ids', s.den⟩ := by
  obtain ⟨nodes, r, ids, den⟩ := s
  unfold SStore.truncate
  exact ⟨_, rfl⟩

theorem SStore.truncate_inv {s : SStore} (hs : s.Inv) {n : Nat} (hn : n ≤ s.size) :
    (s.truncate n).Inv ∧ (s.truncate n).size = n ∧ SStore.Ext (s.truncate n) s := by
  obtain ⟨ids', he⟩ := SStore.truncate_eq s n
  rw [he]
  obtain ⟨⟨b, t⟩, r, ids, den⟩ := s
  have hr : r.size = b.size + t.size := hs.rsz
  have hsz : n ≤ b.size + t.size := hn
  have hns : (NTab.shrink ⟨b, t⟩ n).size = n := by rw [NTab.size_shrink]; simp only [NTab.size]; omega
  have hvf : ∀ i, (SStore.v ⟨NTab.shrink ⟨b, t⟩ n, r.shrink n, ids', den⟩)[i]? =
      if i < n then (SStore.v ⟨⟨b, t⟩, r, ids, den⟩)[i]? else none := fun i => by
    rw [GTab.getElem?_def, GTab.getElem?_def]
    show (if i < (NTab.shrink ⟨b, t⟩ n).size then _ else _) =
      if i < n then (if i < b.size + t.size then _ else _) else none
    rw [hns]
    by_cases hi : i < n
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right hi, ite_eq_right hi]
  have keyr : ∀ c, c < n → (r.shrink n)[c]?.getD 0 = r[c]?.getD 0 := fun c hc => by
    simp only [NArr.shrink_get?, hc, ite_true]
  have hden : ∀ {i} {x : SNode}, x.Below i → i < n →
      x.denote (SStore.v ⟨NTab.shrink ⟨b, t⟩ n, r.shrink n, ids', den⟩) =
        x.denote (SStore.v ⟨⟨b, t⟩, r, ids, den⟩) := fun {i x} hb hi =>
    SStore.denote_congr hb fun c hc => by simp only [tmOfE, hvf c, show c < n by omega, ite_true]
  have hrg : ∀ {i} {x : SNode}, x.Below i → i < n → x.range (r.shrink n) = x.range r := fun {i x} hb hi => by
    cases x <;> simp only [SNode.Below] at hb <;> simp only [SNode.range]
    · rw [keyr _ (by omega), keyr _ (by omega)]
    · rw [keyr _ (by omega), keyr _ (by omega)]
    · rw [keyr _ (by omega), keyr _ (by omega)]
    · rw [keyr _ (by omega), keyr _ (by omega), keyr _ (by omega)]
    · rw [keyr _ (by omega)]
  have hold : ∀ {i e}, NTab.cellE ⟨b, t⟩ i = some e → i < n →
      (SStore.v ⟨NTab.shrink ⟨b, t⟩ n, r.shrink n, ids', den⟩)[i]? = some e :=
    fun hc hi => by rw [hvf, ite_eq_left hi]; exact hs.cell hc
  refine ⟨⟨?_, ?_, fun {i e} he => ?_⟩, hns, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [NArr.size_shrink, hns]; omega
  · intro i x hx
    simp only [NTab.shrink_get?] at hx
    split at hx
    · rename_i hi
      obtain ⟨h1, h2, h3⟩ := hs.node hx
      refine ⟨h1, ?_, ?_⟩
      · rw [hvf, ite_eq_left hi, hden h1 hi]; exact h2
      · simp only [NArr.shrink_get?, hi, ite_true, hrg h1 hi]; exact h3
    · cases hx
  · have hex : (NTab.shrink ⟨b, t⟩ n).base.ex = b.ex := by simp only [NTab.shrink]; split <;> rfl
    have hbs : (NTab.shrink ⟨b, t⟩ n).base.size = min n b.size := by
      simp only [NTab.shrink]; split <;> simp only [KTab.size_shrink] <;> omega
    unfold NTab.cellE at he
    dsimp only at he
    split at he
    · rename_i hib
      rw [hbs] at hib
      rw [hex] at he
      exact hold (by unfold NTab.cellE; dsimp only; rw [ite_eq_left (by omega)]; exact he) (by omega)
    · cases he
  · show (NTab.shrink ⟨b, t⟩ n).size ≤ b.size + t.size; rw [hns]; exact hsz
  · intro i hi
    simp only [SStore.size, hns] at hi
    simp only [NTab.shrink_get?, hi, ite_true]
  · intro i hi
    simp only [SStore.size, hns] at hi
    rw [hvf, ite_eq_left hi]
  · intro i hi
    simp only [SStore.size, hns] at hi
    simp only [NArr.shrink_get?, hi, ite_true]

theorem nodeAt_hollow (e : Expr) (k n : Nat) : nodeAt (hollow e) k n = nodeAt e k n := by
  cases e <;> rfl

theorem hollow_or (e : Expr) : hollow e = e ∨ isHollow (hollow e) = true := by
  cases e <;> first | (left; rfl) | (right; rfl)

theorem hollow_hollow (e : Expr) : hollow (hollow e) = hollow e := by
  cases e <;> rfl

/-- `ex'` is `ex` with some entries hollowed. -/
def HollowOf (ex' ex : Array Expr) : Prop := ex'.size = ex.size ∧ ∀ i : Nat, ex'[i]? = ex[i]? ∨ ex'[i]? = ex[i]?.map hollow

theorem HollowOf.refl (ex : Array Expr) : HollowOf ex ex := ⟨rfl, fun _ => Or.inl rfl⟩

theorem HollowOf.trans {a b c : Array Expr} (h : HollowOf a b) (h' : HollowOf b c) : HollowOf a c := by
  refine ⟨h.1.trans h'.1, fun i => ?_⟩
  rcases h.2 i with h1 | h1 <;> rcases h'.2 i with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inr (by rw [h1, h2])
  · refine Or.inr ?_
    rw [h1, h2]
    cases c[i]? <;> simp only [Option.map, hollow_hollow]

theorem HollowOf.modify (ex : Array Expr) (i : Nat) : HollowOf (ex.modify i hollow) ex := by
  refine ⟨Array.size_modify .., fun j => ?_⟩
  rw [Array.getElem?_modify]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Two stores that differ only in hollowed base entries. -/
def SStore.HollowRel (t s : SStore) : Prop :=
  t.nodes.base.kids = s.nodes.base.kids ∧ HollowOf t.nodes.base.ex s.nodes.base.ex ∧ t.nodes.top = s.nodes.top ∧
    t.r = s.r ∧ t.den = s.den

theorem SStore.HollowRel.refl (s : SStore) : s.HollowRel s :=
  ⟨rfl, HollowOf.refl _, rfl, rfl, rfl⟩

theorem SStore.HollowRel.trans {a b c : SStore} (h : a.HollowRel b) (h' : b.HollowRel c) : a.HollowRel c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.trans h'.2.2.2.2⟩

theorem KTab.getElem?_hollow {ex' ex : Array Expr} {kids : Array Nat} (h : HollowOf ex' ex) (i : Nat) :
    (⟨ex', kids⟩ : KTab)[i]? = (⟨ex, kids⟩ : KTab)[i]? := by
  rw [KTab.getElem?_def, KTab.getElem?_def]
  by_cases hi : i < kids.size
  · rw [dite_eq_left (show i < (⟨ex', kids⟩ : KTab).size from hi),
      dite_eq_left (show i < (⟨ex, kids⟩ : KTab).size from hi)]
    simp only [KTab.get]
    rcases h.2 i with h1 | h1
    · rw [h1]; rfl
    · rw [h1]; cases ex[i]? <;> simp only [Option.map, Option.getD, nodeAt_hollow] <;> rfl
  · rw [dite_eq_right (show ¬ i < (⟨ex', kids⟩ : KTab).size from hi),
      dite_eq_right (show ¬ i < (⟨ex, kids⟩ : KTab).size from hi)]

theorem SStore.HollowRel.nodes {t s : SStore} (h : t.HollowRel s) (i : Nat) : t.nodes[i]? = s.nodes[i]? := by
  obtain ⟨⟨⟨ex', kids'⟩, top'⟩, r', ids', den'⟩ := t
  obtain ⟨⟨⟨ex, kids⟩, top⟩, r, ids, den⟩ := s
  obtain ⟨hk, hx, ht, -⟩ := h
  simp only at hk hx ht
  subst hk ht
  show NTab.get? _ i = NTab.get? _ i
  unfold NTab.get?
  dsimp only
  by_cases hi : i < kids'.size
  · rw [ite_eq_left (show i < KTab.size ⟨ex', kids'⟩ from hi), ite_eq_left (show i < KTab.size ⟨ex, kids'⟩ from hi)]
    exact KTab.getElem?_hollow hx i
  · rw [ite_eq_right (show ¬ i < KTab.size ⟨ex', kids'⟩ from hi),
      ite_eq_right (show ¬ i < KTab.size ⟨ex, kids'⟩ from hi)]
    rfl

theorem SStore.HollowRel.v {t s : SStore} (h : t.HollowRel s) : t.v = s.v := by
  obtain ⟨⟨⟨ex', kids'⟩, top'⟩, r', ids', den'⟩ := t
  obtain ⟨⟨⟨ex, kids⟩, top⟩, r, ids, den⟩ := s
  obtain ⟨hk, -, ht, -, hd⟩ := h
  simp only at hk ht hd
  subst hk ht hd
  rfl

theorem SStore.HollowRel.inv {t s : SStore} (h : t.HollowRel s) (hs : s.Inv) : t.Inv := by
  have hv := h.v
  have hnodes := h.nodes
  have hsz : t.nodes.size = s.nodes.size := by
    simp only [NTab.size, KTab.size, h.1, h.2.2.1]
  obtain ⟨hk, hx, -, hr, -⟩ := h
  refine ⟨?_, fun {i x} hi => ?_, fun {i e} he => ?_⟩
  · rw [hr, hsz]; exact hs.rsz
  · rw [hnodes] at hi; rw [hv, hr]; exact hs.node hi
  · rw [hv]
    apply hs.cell
    have hbs : t.nodes.base.size = s.nodes.base.size := by simp only [KTab.size, hk]
    unfold NTab.cellE at he ⊢
    rw [hbs] at he
    split at he
    · rename_i hib
      rw [ite_eq_left hib]
      rcases hx.2 i with h1 | h1
      · rw [h1] at he; exact he
      · rw [h1] at he
        cases ho : s.nodes.base.ex[i]? with
        | none => rw [ho] at he; cases he
        | some e0 =>
          rw [ho] at he
          simp only [Option.map] at he
          rcases hollow_or e0 with h2 | h2
          · rw [h2] at he; exact he
          · simp only [h2, ite_true] at he; cases he
    · cases he

theorem SStore.HollowRel.ext {t s : SStore} (h : t.HollowRel s) : SStore.Ext s t ∧ SStore.Ext t s := by
  have hv := h.v
  have hnodes := h.nodes
  have hsz : t.size = s.size := by
    simp only [SStore.size, NTab.size, KTab.size, h.1, h.2.2.1]
  have hr := h.2.2.2.1
  exact ⟨⟨by omega, fun _ => hnodes _, fun _ => by rw [hv], fun _ => by rw [hr]⟩,
    ⟨by omega, fun _ => (hnodes _).symm, fun _ => by rw [hv], fun _ => by rw [hr]⟩⟩

theorem SStore.hollowAt_rel (s : SStore) (i : Nat) : (s.hollowAt i).HollowRel s := by
  obtain ⟨⟨⟨ex, kids⟩, top⟩, r, ids, den⟩ := s
  simp only [SStore.hollowAt]
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  split
  · exact HollowOf.modify ex i
  · exact HollowOf.refl ex

theorem SStore.hollowByte_rel (lo : Nat) (byte : UInt8) :
    ∀ (k : Nat) (s : SStore), (hollowByte lo byte k s).HollowRel s
  | 0, s => HollowRel.refl s
  | k + 1, s => by
    simp only [hollowByte]
    refine (hollowByte_rel lo byte k _).trans ?_
    split
    · exact hollowAt_rel s _
    · exact HollowRel.refl s

theorem SStore.free_go_rel (lo : Nat) (mask : ByteArray) (s : SStore) (b : Nat) :
    (free.go lo mask s b).HollowRel s := by
  unfold free.go
  split
  · refine (free_go_rel lo mask _ (b + 1)).trans ?_
    split
    · exact HollowRel.refl s
    · exact hollowByte_rel _ _ 8 s
  · exact HollowRel.refl s
termination_by mask.size - b

theorem SStore.free_rel (s : SStore) (lo : Nat) (mask : ByteArray) : (s.free lo mask).HollowRel s :=
  free_go_rel lo mask s 0

theorem SStore.free_inv {s : SStore} (hs : s.Inv) (lo : Nat) (mask : ByteArray) : (s.free lo mask).Inv :=
  (s.free_rel lo mask).inv hs

theorem SStore.free_ext (s : SStore) (lo : Nat) (mask : ByteArray) :
    SStore.Ext s (s.free lo mask) ∧ SStore.Ext (s.free lo mask) s :=
  (s.free_rel lo mask).ext

theorem SStore.free_tm (s : SStore) (lo : Nat) (mask : ByteArray) : (s.free lo mask).tm = s.tm := by
  funext i; simp only [SStore.tm, (s.free_rel lo mask).v]

theorem SStore.free_size (s : SStore) (lo : Nat) (mask : ByteArray) : (s.free lo mask).size = s.size := by
  have := (s.free_ext lo mask).1.size; have := (s.free_ext lo mask).2.size; omega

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

/-- `a`'s nodes and cells denote `v`. -/
structure TabOK (a : NTab) (v : GTab) : Prop where
  node : ∀ {i} {x : SNode}, a[i]? = some x → x.Below i ∧ v[i]? = some (x.denote v)
  cell : ∀ {i : Nat} {e : Expr}, a.cellE i = some e → v[i]? = some e

def MemoOK (v : GTab) (m : EMemo) : Prop := ∀ {i : Nat} {e : Expr}, m[i]? = some e → v[i]? = some e

theorem MemoOK.empty (v : GTab) : MemoOK v {} := by
  intro i e he; simp only [Std.HashMap.getElem?_empty, reduceCtorEq] at he

theorem MemoOK.insert {v : GTab} {m : EMemo} (hm : MemoOK v m) {i : Nat} {e : Expr} (h : v[i]? = some e) :
    MemoOK v (m.insert i e) := by
  intro j e' he
  rw [Std.HashMap.getElem?_insert] at he
  split at he
  · rename_i hj; cases he; have := Nat.eq_of_beq_eq_true hj; subst this; exact h
  · exact hm he

/-- `exprGo`'s outcome: the memo stays sound; an answer is the id's denotation, a failure is out of range. -/
def ERes (v : GTab) (n i : Nat) : EStateM.Result Unit EMemo Expr → Prop
  | .ok e m => MemoOK v m ∧ v[i]? = some e
  | .error _ m => MemoOK v m ∧ n ≤ i

theorem eres_bind {v : GTab} {n i j : Nat} {x : EStateM Unit EMemo Expr} {f : Expr → EStateM Unit EMemo Expr}
    {m : EMemo} (hx : ERes v n j (x m)) (hj : j < i)
    (hf : ∀ e m', MemoOK v m' → v[j]? = some e → ERes v n i (f e m')) : ERes v n i ((x >>= f) m) := by
  simp only [bind, EStateM.bind]
  split
  · rename_i e m' h; rw [h] at hx; obtain ⟨h1, h2⟩ := hx; exact hf e m' h1 h2
  · rename_i u m' h; rw [h] at hx; obtain ⟨h1, h2⟩ := hx; exact ⟨h1, by omega⟩

theorem memoWrap_res {a : NTab} {v : GTab} (hT : TabOK a v) {i : Nat} {k : EStateM Unit EMemo Expr}
    (hk : ∀ m, MemoOK v m → ERes v a.size i (k m)) (m : EMemo) (hm : MemoOK v m) :
    ERes v a.size i (memoWrap a i k m) := by
  unfold memoWrap
  split
  · rename_i e hc; exact ⟨hm, hT.cell hc⟩
  · split
    · rename_i e hq; exact ⟨hm, hm hq⟩
    · have h := hk m hm
      split
      · rename_i e m' hr; rw [hr] at h; obtain ⟨h1, h2⟩ := h; exact ⟨h1.insert h2, h2⟩
      · rename_i u m' hr; rw [hr] at h; exact h

theorem exprGo_res {a : NTab} {v : GTab} (hT : TabOK a v) (i : Nat) :
    ∀ m, MemoOK v m → ERes v a.size i (exprGo a i m) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro m hm
    rw [exprGo]
    refine memoWrap_res hT (fun m hm => ?_) m hm
    cases hx : a[i]? with
    | none =>
      exact ⟨hm, Nat.le_of_not_lt fun h => by rw [NTab.getElem?_eq_some h] at hx; cases hx⟩
    | some x =>
      obtain ⟨hbx, hv⟩ := hT.node hx
      cases x with
      | bvar b => exact ⟨hm, hv⟩
      | sort u => exact ⟨hm, hv⟩
      | const c us => exact ⟨hm, hv⟩
      | lit l => exact ⟨hm, hv⟩
      | app f x =>
        dsimp only; rw [dif_pos (show f < i ∧ x < i from hbx)]
        refine eres_bind (ih f hbx.1 m hm) hbx.1 fun e1 m1 hm1 h1 => ?_
        refine eres_bind (ih x hbx.2 m1 hm1) hbx.2 fun e2 m2 hm2 h2 => ⟨hm2, ?_⟩
        rw [hv]; simp only [SNode.denote, tmOfE, h1, h2, Option.getD_some]
      | lam y t b bi =>
        dsimp only; rw [dif_pos (show t < i ∧ b < i from hbx)]
        refine eres_bind (ih t hbx.1 m hm) hbx.1 fun e1 m1 hm1 h1 => ?_
        refine eres_bind (ih b hbx.2 m1 hm1) hbx.2 fun e2 m2 hm2 h2 => ⟨hm2, ?_⟩
        rw [hv]; simp only [SNode.denote, tmOfE, h1, h2, Option.getD_some]
      | pi y t b bi =>
        dsimp only; rw [dif_pos (show t < i ∧ b < i from hbx)]
        refine eres_bind (ih t hbx.1 m hm) hbx.1 fun e1 m1 hm1 h1 => ?_
        refine eres_bind (ih b hbx.2 m1 hm1) hbx.2 fun e2 m2 hm2 h2 => ⟨hm2, ?_⟩
        rw [hv]; simp only [SNode.denote, tmOfE, h1, h2, Option.getD_some]
      | letE y t w b nd =>
        dsimp only; rw [dif_pos (show t < i ∧ w < i ∧ b < i from hbx)]
        refine eres_bind (ih t hbx.1 m hm) hbx.1 fun e1 m1 hm1 h1 => ?_
        refine eres_bind (ih w hbx.2.1 m1 hm1) hbx.2.1 fun e2 m2 hm2 h2 => ?_
        refine eres_bind (ih b hbx.2.2 m2 hm2) hbx.2.2 fun e3 m3 hm3 h3 => ⟨hm3, ?_⟩
        rw [hv]; simp only [SNode.denote, tmOfE, h1, h2, h3, Option.getD_some]
      | proj S k e =>
        dsimp only; rw [dif_pos (show e < i from hbx)]
        refine eres_bind (ih e hbx m hm) hbx fun e1 m1 hm1 h1 => ⟨hm1, ?_⟩
        rw [hv]; simp only [SNode.denote, tmOfE, h1, Option.getD_some]

theorem NTab.exprOf_spec {a : NTab} {v : GTab} (hT : TabOK a v) {i : Nat} (hi : i < a.size) :
    ∃ e, a.exprOf i = some e ∧ v[i]? = some e := by
  have h := exprGo_res hT i {} (MemoOK.empty v)
  unfold NTab.exprOf
  cases hr : exprGo a i {} with
  | ok e m => rw [hr] at h; exact ⟨e, rfl, h.2⟩
  | error u m => rw [hr] at h; exact absurd h.2 (by omega)

theorem NTab.exprOf_some {a : NTab} {v : GTab} (hT : TabOK a v) {i : Nat} {e : Expr}
    (h : a.exprOf i = some e) : v[i]? = some e := by
  have h0 := exprGo_res hT i {} (MemoOK.empty v)
  unfold NTab.exprOf at h
  cases hr : exprGo a i {} with
  | ok e' m => rw [hr] at h h0; cases h; exact h0.2
  | error u m => rw [hr] at h; cases h

theorem SStore.Inv.tabOK {s : SStore} (hs : s.Inv) : TabOK s.nodes s.v :=
  ⟨fun hx => ⟨(hs.node hx).1, (hs.node hx).2.1⟩, hs.cell⟩

theorem SStore.exprOf_tm {s : SStore} (hs : s.Inv) {i : Nat} {e : Expr} (h : s.exprOf i = some e) :
    s.tm i = e :=
  tm_of_v (NTab.exprOf_some hs.tabOK h)

theorem KTab.exprOf_tm {s : SStore} (hs : s.Inv) {i : Nat} (hi : i < s.nodes.base.size) :
    s.nodes.base.exprOf i = some (s.tm i) := by
  have hT : TabOK ⟨s.nodes.base, #[]⟩ s.v := by
    refine ⟨fun {j x} hx => ?_, fun he => hs.cell he⟩
    rw [NTab.getElem?_base] at hx
    have h' : s.nodes[j]? = some x := by
      rw [NTab.getElem?_def]; unfold NTab.get?; rw [if_pos (KTab.lt_size_of_getElem? hx)]; exact hx
    exact ⟨(hs.node h').1, (hs.node h').2.1⟩
  obtain ⟨e, he, hv⟩ := NTab.exprOf_spec hT (i := i) hi
  rw [SStore.tm_of_v hv]; exact he

theorem SStore.push_base (s : SStore) (x : SNode) (sh : Bool) : (s.push x sh).1.nodes.base = s.nodes.base := by
  obtain ⟨⟨b, t⟩, r, ids, den⟩ := s; rfl

theorem SStore.truncate_base {s : SStore} {n : Nat} (h : s.nodes.base.size ≤ n) :
    (s.truncate n).nodes.base = s.nodes.base := by
  obtain ⟨ids', he⟩ := SStore.truncate_eq s n
  rw [he]
  obtain ⟨⟨b, t⟩, r, ids, den⟩ := s
  simp only [NTab.shrink]
  split
  · rfl
  · exact absurd h ‹_›

theorem SStore.free_base_size (s : SStore) (lo : Nat) (mask : ByteArray) :
    (s.free lo mask).nodes.base.size = s.nodes.base.size := by
  simp only [KTab.size, (s.free_rel lo mask).1]

end Sgcheck.U
