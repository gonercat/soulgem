module

public import Lean4Lean.Theory.VExpr
public import Soulgem.SpecK.NatOps.Fast
public import Soulgem.SpecK.NatOps.LevelDec
public import Soulgem.SpecK.Sound
import all Init.Data.Array.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw
public import Std.Data.HashMap.Basic

@[expose] public section

/-! # A hash-consed store of `VExpr` nodes -/

namespace Sgcheck.U
open Lean Lean4Lean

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
    · simp only [h, ite_true]; rw [ite_eq_right (by omega)]
    · simp only [h, ite_false, Array.getElem?_push]
      by_cases h2 : i = b.size + t.size
      · rw [ite_eq_left (by omega), ite_eq_left h2]
      · rw [ite_eq_right (by omega), ite_eq_right h2]

theorem getElem?_push_size (a : TArr α) (x : α) : (a.push x)[a.size]? = some x := by
  rw [getElem?_push, ite_eq_left rfl]

theorem getElem?_push_lt {a : TArr α} {x : α} {i : Nat} (h : i < a.size) : (a.push x)[i]? = a[i]? := by
  rw [getElem?_push, ite_eq_right (by omega)]

theorem getElem?_eq_none {a : TArr α} {i : Nat} (h : a.size ≤ i) : a[i]? = none := by
  rw [getElem?_def]
  cases a with
  | mk b t =>
    simp only [get?, size] at h ⊢
    rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]

theorem lt_size_of_getElem? {a : TArr α} {i : Nat} {x : α} (h : a[i]? = some x) : i < a.size :=
  Nat.lt_of_not_le fun hle => by rw [getElem?_eq_none hle] at h; cases h

theorem getElem?_eq_some {a : TArr α} {i : Nat} (h : i < a.size) : a[i]? = some (a[i]'h) := by
  rw [getElem?_def]
  cases a with
  | mk b t =>
    simp only [get?, size] at h ⊢
    show (if i < b.size then b[i]? else t[i - b.size]?) =
      some (if hb : i < b.size then b[i] else t[i - b.size]'(by omega))
    split <;> simp_all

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
    · rw [ite_eq_left (by omega), ite_eq_left h, Array.getElem?_append_left h]
    · rw [ite_eq_right h]
      by_cases h2 : i < b.size + t.size
      · rw [ite_eq_left (by omega), Array.getElem?_append_right (by omega)]
      · rw [ite_eq_right (by omega), Array.getElem?_eq_none (xs := (#[] : Array α)) (Nat.zero_le _),
          Array.getElem?_eq_none (by omega)]

def toList (a : TArr α) : List α := a.base.toList ++ a.top.toList

theorem length_toList (a : TArr α) : a.toList.length = a.size := by
  cases a; simp [toList, size]

theorem toList_push (a : TArr α) (x : α) : (a.push x).toList = a.toList ++ [x] := by
  cases a; simp [toList, push, List.append_assoc]

theorem toList_freeze (a : TArr α) : a.freeze.toList = a.toList := by
  cases a; simp [toList, freeze]

theorem toList_shrink (a : TArr α) (m : Nat) : (a.shrink m).toList = a.toList.take m := by
  cases a with
  | mk b t =>
    simp only [shrink, toList]
    split
    · rename_i hle
      rw [List.take_append, List.take_of_length_le (by simpa using hle), Array.toList_shrink]
      simp
    · rename_i hlt
      rw [List.take_append, Array.toList_shrink]
      have h0 : m - b.toList.length = 0 := by simp; omega
      rw [h0, List.take_zero, List.append_nil]
end TArr


/-- log2 of the entries in one chunk of a `CArr`'s frozen part. -/
def chunkBits : Nat := 12
def chunkLen : Nat := 2 ^ chunkBits

theorem chunkLen_pos : 0 < chunkLen := Nat.two_pow_pos chunkBits

abbrev Chunk (α : Type) := { c : Array α // c.size = chunkLen }

/-- Append-only array: full chunks, a tail and a top. A freeze copies the tail and the chunk index, never a chunk. -/
structure CArr (α : Type) where
  chunks : Array (Chunk α) := #[]
  tail : Array α := #[]
  top : Array α := #[]

namespace CArr
variable {α : Type}

@[inline] def nFull (a : CArr α) : Nat := a.chunks.size * chunkLen
@[inline] def baseSize (a : CArr α) : Nat := a.nFull + a.tail.size
@[inline] def size (a : CArr α) : Nat := a.baseSize + a.top.size

theorem nFull_eq (a : CArr α) : a.nFull = a.chunks.size * chunkLen := by unfold nFull; rfl

theorem idx_lt {a : CArr α} {i : Nat} (h : i < a.nFull) : i >>> chunkBits < a.chunks.size := by
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_lt_iff_lt_mul chunkLen_pos).2 (by rw [nFull_eq] at h; exact h)

theorem off_lt (c : Chunk α) (i : Nat) : i &&& (chunkLen - 1) < c.1.size := by
  rw [c.2]
  show i &&& (2 ^ chunkBits - 1) < 2 ^ chunkBits
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ chunkLen_pos

@[inline] def get? (a : CArr α) (i : Nat) : Option α :=
  if h : i < a.nFull then
    let c := a.chunks[i >>> chunkBits]'(idx_lt h)
    some (c.1[i &&& (chunkLen - 1)]'(off_lt c i))
  else if i < a.baseSize then a.tail[i - a.nFull]? else a.top[i - a.baseSize]?

@[inline] def get (a : CArr α) (i : Nat) (h : i < a.size) : α :=
  if hf : i < a.nFull then
    let c := a.chunks[i >>> chunkBits]'(idx_lt hf)
    c.1[i &&& (chunkLen - 1)]'(off_lt c i)
  else if hb : i < a.baseSize then a.tail[i - a.nFull]'(by unfold baseSize at hb; omega)
  else a.top[i - a.baseSize]'(by unfold size at h; omega)

instance : GetElem? (CArr α) Nat α (fun a i => i < a.size) where
  getElem a i h := a.get i h
  getElem? a i := a.get? i
  getElem! a i := (a.get? i).getD default

@[inline] def push (a : CArr α) (x : α) : CArr α :=
  match a with
  | ⟨cs, tl, tp⟩ => ⟨cs, tl, tp.push x⟩

def pushChunks (t : Array α) (cs : Array (Chunk α)) (j : Nat) : Nat → Array (Chunk α)
  | 0 => cs
  | n + 1 =>
    if h : j * chunkLen + chunkLen ≤ t.size then
      pushChunks t (cs.push ⟨t.extract (j * chunkLen) (j * chunkLen + chunkLen),
        by rw [Array.size_extract]; omega⟩) (j + 1) n
    else cs

/-- The top appended to the tail (in place when the tail is unshared), full chunks cut off the front. -/
def freeze (a : CArr α) : CArr α :=
  match a with
  | ⟨cs, tl, tp⟩ =>
    let t := tl ++ tp
    let k := t.size / chunkLen
    if k = 0 then ⟨cs, t, #[]⟩
    else ⟨pushChunks t cs 0 k, t.extract (k * chunkLen) t.size, #[]⟩

def shrink (a : CArr α) (m : Nat) : CArr α :=
  match a with
  | ⟨cs, tl, tp⟩ =>
    let nf := cs.size * chunkLen
    if nf + tl.size ≤ m then ⟨cs, tl, tp.shrink (m - (nf + tl.size))⟩
    else if nf ≤ m then ⟨cs, tl.shrink (m - nf), #[]⟩
    else if h : m / chunkLen < cs.size then
      ⟨cs.shrink (m / chunkLen), (cs[m / chunkLen]'h).1.extract 0 (m % chunkLen), #[]⟩
    else ⟨#[], #[], #[]⟩

theorem alen {β : Type} (xs : Array β) : xs.toList.length = xs.size := Array.length_toList

def flat (cs : List (Chunk α)) : List α := cs.flatMap (·.1.toList)

def toList (a : CArr α) : List α := flat a.chunks.toList ++ a.tail.toList ++ a.top.toList

theorem flat_cons (c : Chunk α) (cs : List (Chunk α)) : flat (c :: cs) = c.1.toList ++ flat cs :=
  List.flatMap_cons

theorem flat_append (l l' : List (Chunk α)) : flat (l ++ l') = flat l ++ flat l' := List.flatMap_append

theorem flat_nil : flat ([] : List (Chunk α)) = [] := rfl

theorem length_flat (cs : List (Chunk α)) : (flat cs).length = cs.length * chunkLen := by
  induction cs with
  | nil => rw [flat_nil, List.length_nil, List.length_nil, Nat.zero_mul]
  | cons c cs ih =>
    rw [flat_cons, List.length_append, ih, alen c.1, c.2, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem getElem?_flat (cs : List (Chunk α)) {i : Nat} (h : i < cs.length * chunkLen) :
    (flat cs)[i]? = (cs[i / chunkLen]?).bind (fun c => c.1[i % chunkLen]?) := by
  induction cs generalizing i with
  | nil => simp at h
  | cons c cs ih =>
    rw [flat_cons]
    by_cases hi : i < chunkLen
    · rw [List.getElem?_append_left (by rw [alen c.1, c.2]; exact hi), Nat.div_eq_of_lt hi,
        Nat.mod_eq_of_lt hi, List.getElem?_cons_zero, Option.bind_some, Array.getElem?_toList]
    · have hle : chunkLen ≤ i := Nat.le_of_not_lt hi
      have h' : i - chunkLen < cs.length * chunkLen := by
        rw [List.length_cons, Nat.succ_mul] at h; generalize cs.length * chunkLen = n at h ⊢; omega
      rw [List.getElem?_append_right (by rw [alen c.1, c.2]; exact hle), alen c.1, c.2,
        ih h', Nat.div_eq_sub_div chunkLen_pos hle, Nat.mod_eq_sub_mod hle, List.getElem?_cons_succ]

theorem length_toList (a : CArr α) : a.toList.length = a.size := by
  rw [toList, List.length_append, List.length_append, length_flat, alen a.chunks, alen a.tail,
    alen a.top, size, baseSize, nFull_eq]

theorem get?_eq (a : CArr α) (i : Nat) : a.get? i = a.toList[i]? := by
  have hl := length_flat a.chunks.toList
  rw [alen a.chunks, ← nFull_eq] at hl
  unfold get? toList
  split
  · rename_i h
    rw [List.getElem?_append_left (by rw [List.length_append, hl]; omega), List.getElem?_append_left (by rw [hl]; omega),
      getElem?_flat _ (by rw [alen a.chunks, ← nFull_eq]; exact h)]
    have hk : i >>> chunkBits = i / chunkLen := Nat.shiftRight_eq_div_pow _ _
    have hm : i &&& (chunkLen - 1) = i % chunkLen := Nat.and_two_pow_sub_one_eq_mod _ _
    have hk' : i / chunkLen < a.chunks.size := hk ▸ idx_lt h
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hk', Option.bind_some,
      Array.getElem?_eq_getElem (by rw [(a.chunks[i / chunkLen]).2]; exact Nat.mod_lt _ chunkLen_pos)]
    simp only [hk, hm]
  · rename_i h
    split
    · rename_i h2
      unfold baseSize at h2
      rw [List.getElem?_append_left (by rw [List.length_append, hl, alen a.tail]; omega),
        List.getElem?_append_right (by rw [hl]; omega), hl, Array.getElem?_toList]
    · rename_i h2
      unfold baseSize at h2
      rw [List.getElem?_append_right (by rw [List.length_append, hl, alen a.tail]; omega),
        List.length_append, hl, alen a.tail, Array.getElem?_toList]
      rfl

theorem getElem?_def (a : CArr α) (i : Nat) : a[i]? = a.get? i := rfl

theorem getElem?_eq_toList (a : CArr α) (i : Nat) : a[i]? = a.toList[i]? := get?_eq a i

theorem get?_eq_some_get (a : CArr α) {i : Nat} (h : i < a.size) : a.get? i = some (a.get i h) := by
  unfold get? get
  split
  · rfl
  · split
    · rw [Array.getElem?_eq_getElem]
    · rw [Array.getElem?_eq_getElem]

theorem toList_push (a : CArr α) (x : α) : (a.push x).toList = a.toList ++ [x] := by
  cases a; simp only [push, toList, Array.toList_push, List.append_assoc]

theorem size_push (a : CArr α) (x : α) : (a.push x).size = a.size + 1 := by
  rw [← length_toList, ← length_toList, toList_push, List.length_append, List.length_singleton]

theorem getElem?_push (a : CArr α) (x : α) (i : Nat) :
    (a.push x)[i]? = if i = a.size then some x else a[i]? := by
  rw [getElem?_eq_toList, getElem?_eq_toList, toList_push, List.getElem?_append, ← length_toList]
  by_cases h : i < a.toList.length
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, List.getElem?_singleton]
    by_cases h2 : i = a.toList.length
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2, List.getElem?_eq_none (by omega)]

theorem getElem?_push_size (a : CArr α) (x : α) : (a.push x)[a.size]? = some x := by
  rw [getElem?_push, ite_eq_left rfl]

theorem getElem?_push_lt {a : CArr α} {x : α} {i : Nat} (h : i < a.size) : (a.push x)[i]? = a[i]? := by
  rw [getElem?_push, ite_eq_right (by omega)]

theorem getElem?_eq_none {a : CArr α} {i : Nat} (h : a.size ≤ i) : a[i]? = none := by
  rw [getElem?_eq_toList]; exact List.getElem?_eq_none (by rw [length_toList]; exact h)

theorem getElem?_empty (i : Nat) : ({} : CArr α)[i]? = none := by
  rw [getElem?_eq_toList]; rfl

theorem size_empty : ({} : CArr α).size = 0 := by rw [← length_toList]; rfl

theorem lt_size_of_getElem? {a : CArr α} {i : Nat} {x : α} (h : a[i]? = some x) : i < a.size :=
  Nat.lt_of_not_le fun hle => by rw [getElem?_eq_none hle] at h; cases h

theorem getElem?_eq_some {a : CArr α} {i : Nat} (h : i < a.size) : a[i]? = some (a[i]'h) :=
  get?_eq_some_get a h

theorem getElem?_eq_getElem {a : CArr α} {i : Nat} (h : i < a.size) : a[i]? = some a[i] := getElem?_eq_some h

theorem exists_of_lt {a : CArr α} {i : Nat} (h : i < a.size) : ∃ x, a[i]? = some x := ⟨_, getElem?_eq_some h⟩

theorem flat_pushChunks (t : Array α) (cs : Array (Chunk α)) (j n : Nat) (h : j * chunkLen + n * chunkLen ≤ t.size) :
    flat (pushChunks t cs j n).toList = flat cs.toList ++ (t.toList.drop (j * chunkLen)).take (n * chunkLen) := by
  induction n generalizing cs j with
  | zero => simp only [pushChunks, Nat.zero_mul, List.take_zero, List.append_nil]
  | succ n ih =>
    have hj : j * chunkLen + chunkLen ≤ t.size := by
      rw [Nat.succ_mul] at h; generalize n * chunkLen = q at h; omega
    have h1 : (j + 1) * chunkLen + n * chunkLen ≤ t.size := by
      rw [Nat.add_mul, Nat.one_mul]; rw [Nat.add_mul, Nat.one_mul] at h; omega
    simp only [pushChunks, dite_eq_left hj]
    rw [ih _ _ h1, Array.toList_push, flat_append, flat_cons, flat_nil, List.append_nil, List.append_assoc]
    congr 1
    rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left, Nat.add_mul n, Nat.one_mul,
      Nat.add_comm (n * chunkLen), List.take_add, List.drop_drop, Nat.add_mul j, Nat.one_mul]

theorem toList_freeze (a : CArr α) : a.freeze.toList = a.toList := by
  cases a with
  | mk cs tl tp =>
    have ht : (tl ++ tp).toList = tl.toList ++ tp.toList := Array.toList_append
    simp only [freeze]
    split
    · show flat cs.toList ++ (tl ++ tp).toList ++ [] = flat cs.toList ++ tl.toList ++ tp.toList
      rw [ht, List.append_nil, List.append_assoc]
    · have hle : (tl ++ tp).size / chunkLen * chunkLen ≤ (tl ++ tp).size := Nat.div_mul_le_self _ _
      show flat (pushChunks (tl ++ tp) cs 0 ((tl ++ tp).size / chunkLen)).toList
          ++ ((tl ++ tp).extract ((tl ++ tp).size / chunkLen * chunkLen) (tl ++ tp).size).toList ++ []
        = flat cs.toList ++ tl.toList ++ tp.toList
      have hx : ((tl ++ tp).extract ((tl ++ tp).size / chunkLen * chunkLen) (tl ++ tp).size).toList =
          (tl ++ tp).toList.drop ((tl ++ tp).size / chunkLen * chunkLen) := by
        rw [Array.toList_extract, List.extract_eq_take_drop,
          List.take_of_length_le (by rw [List.length_drop, alen (tl ++ tp)]; exact Nat.le_refl _)]
      rw [flat_pushChunks _ _ _ _ (by rw [Nat.zero_mul, Nat.zero_add]; exact hle), Nat.zero_mul, List.drop_zero, hx,
        List.append_nil, List.append_assoc, List.take_append_drop, ht, List.append_assoc]

theorem size_freeze (a : CArr α) : a.freeze.size = a.size := by
  rw [← length_toList, ← length_toList, toList_freeze]

theorem getElem?_freeze (a : CArr α) (i : Nat) : a.freeze[i]? = a[i]? := by
  rw [getElem?_eq_toList, getElem?_eq_toList, toList_freeze]

theorem toList_shrink (a : CArr α) (m : Nat) : (a.shrink m).toList = a.toList.take m := by
  cases a with
  | mk cs tl tp =>
    have hF : (flat cs.toList).length = cs.size * chunkLen := by rw [length_flat, alen cs]
    have hT := alen tl
    simp only [shrink]
    split
    · rename_i h
      show flat cs.toList ++ tl.toList ++ (tp.shrink _).toList = (flat cs.toList ++ tl.toList ++ tp.toList).take m
      rw [Array.toList_shrink, List.take_append,
        List.take_of_length_le (l := flat cs.toList ++ tl.toList) (by rw [List.length_append, hF, hT]; omega),
        List.length_append, hF, hT]
    · rename_i h
      split
      · rename_i h2
        show flat cs.toList ++ (tl.shrink _).toList ++ [] = (flat cs.toList ++ tl.toList ++ tp.toList).take m
        rw [List.take_append_of_le_length (by rw [List.length_append, hF, hT]; omega), List.take_append,
          List.take_of_length_le (l := flat cs.toList) (by rw [hF]; omega), hF, Array.toList_shrink, List.append_nil]
      · rename_i h2
        split
        · rename_i hk
          show flat (cs.shrink (m / chunkLen)).toList ++ ((cs[m / chunkLen]'hk).1.extract 0 (m % chunkLen)).toList
              ++ [] = (flat cs.toList ++ tl.toList ++ tp.toList).take m
          rw [List.take_append_of_le_length (by rw [List.length_append, hF, hT]; omega),
            List.take_append_of_le_length (by rw [hF]; omega)]
          have hsplit : cs.toList = cs.toList.take (m / chunkLen) ++ cs.toList.drop (m / chunkLen) :=
            (List.take_append_drop _ _).symm
          have hkl : m / chunkLen < cs.toList.length := by rw [alen cs]; exact hk
          have hlen : (flat (cs.toList.take (m / chunkLen))).length = m / chunkLen * chunkLen := by
            rw [length_flat, List.length_take, alen cs, Nat.min_eq_left (Nat.le_of_lt hk)]
          have hmod : m - m / chunkLen * chunkLen = m % chunkLen := by
            have := Nat.div_add_mod m chunkLen; rw [Nat.mul_comm] at this; omega
          have hr : m % chunkLen ≤ (cs.toList[m / chunkLen]).1.toList.length := by
            rw [alen (cs.toList[m / chunkLen]).1, (cs.toList[m / chunkLen]).2]
            exact Nat.le_of_lt (Nat.mod_lt _ chunkLen_pos)
          rw [hsplit, flat_append, List.drop_eq_getElem_cons hkl, flat_cons, List.take_append, hlen,
            List.take_of_length_le (l := flat (cs.toList.take (m / chunkLen)))
              (by rw [hlen]; exact Nat.div_mul_le_self _ _), hmod,
            List.take_append_of_le_length hr, Array.toList_shrink, Array.toList_extract, List.extract_eq_take_drop,
            List.drop_zero, Nat.sub_zero, List.append_nil, Array.getElem_toList]
        · rename_i hk
          exact absurd ((Nat.div_lt_iff_lt_mul chunkLen_pos).2 (by omega)) hk

theorem size_shrink (a : CArr α) (m : Nat) : (a.shrink m).size = min m a.size := by
  rw [← length_toList, toList_shrink, List.length_take, length_toList]

theorem getElem?_shrink (a : CArr α) {m i : Nat} (h : i < m) : (a.shrink m)[i]? = a[i]? := by
  rw [getElem?_eq_toList, getElem?_eq_toList, toList_shrink, List.getElem?_take_of_lt h]

end CArr

attribute [irreducible] CArr.get? CArr.get CArr.nFull

/-! ## Packed number arrays: a `CArr Nat` whose full chunks hold one byte per entry when every entry is below 256 -/

inductive NChunk where
  | bytes (b : ByteArray) (h : b.size = chunkLen)
  | words (c : Chunk Nat)

namespace NChunk

def view : NChunk → Chunk Nat
  | .bytes b h => ⟨b.data.map UInt8.toNat, by rw [Array.size_map]; exact h⟩
  | .words c => c

@[inline] def get (c : NChunk) (i : Nat) (hi : i < chunkLen) : Nat :=
  match c with
  | .bytes b h => (b[i]'(by rw [h]; exact hi)).toNat
  | .words c => c.1[i]'(by rw [c.2]; exact hi)

theorem get_eq (c : NChunk) {i : Nat} (hi : i < chunkLen) (h : i < c.view.1.size) : c.get i hi = c.view.1[i] := by
  cases c with
  | bytes b hb => simp only [get, view, Array.getElem_map]; rfl
  | words c => rfl

def zeros : ByteArray := ⟨Array.replicate chunkLen 0⟩

def ofChunk (c : Chunk Nat) : NChunk :=
  if c.1.all (· == 0) then .bytes zeros (Array.size_replicate ..)
  else if c.1.all (· < 256) then .bytes ⟨c.1.map Nat.toUInt8⟩ (by show (c.1.map _).size = _; rw [Array.size_map]; exact c.2)
  else .words c

theorem view_ofChunk (c : Chunk Nat) : (ofChunk c).view = c := by
  unfold ofChunk
  split
  · rename_i h
    rw [Array.all_eq_true] at h
    refine Subtype.ext (Array.ext (by simp only [view, zeros, Array.size_map, Array.size_replicate, c.2]) fun i _ h2 => ?_)
    simp only [view, zeros, Array.getElem_map, Array.getElem_replicate]
    exact (eq_of_beq (h i h2)).symm
  · split
    · rename_i h
      rw [Array.all_eq_true] at h
      refine Subtype.ext (Array.ext (by simp only [view, Array.size_map]) fun i _ h2 => ?_)
      simp only [view, Array.getElem_map]
      have := of_decide_eq_true (h i h2)
      exact (UInt8.toNat_ofNat' (n := c.1[i])).trans (Nat.mod_eq_of_lt this)
    · rfl

end NChunk

attribute [irreducible] NChunk.zeros

structure NArr where
  chunks : Array NChunk := #[]
  tail : Array Nat := #[]
  top : Array Nat := #[]

namespace NArr

def view (a : NArr) : CArr Nat := ⟨a.chunks.map NChunk.view, a.tail, a.top⟩

@[inline] def nFull (a : NArr) : Nat := a.chunks.size * chunkLen
@[inline] def baseSize (a : NArr) : Nat := a.nFull + a.tail.size
@[inline] def size (a : NArr) : Nat := a.baseSize + a.top.size

theorem idx_lt {a : NArr} {i : Nat} (h : i < a.nFull) : i >>> chunkBits < a.chunks.size := by
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_lt_iff_lt_mul chunkLen_pos).2 h

theorem off_lt (i : Nat) : i &&& (chunkLen - 1) < chunkLen := by
  show i &&& (2 ^ chunkBits - 1) < 2 ^ chunkBits
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ chunkLen_pos

@[inline] def get? (a : NArr) (i : Nat) : Option Nat :=
  if h : i < a.nFull then some ((a.chunks[i >>> chunkBits]'(idx_lt h)).get (i &&& (chunkLen - 1)) (off_lt i))
  else if i < a.baseSize then a.tail[i - a.nFull]? else a.top[i - a.baseSize]?

@[inline] def get (a : NArr) (i : Nat) (h : i < a.size) : Nat :=
  if hf : i < a.nFull then (a.chunks[i >>> chunkBits]'(idx_lt hf)).get (i &&& (chunkLen - 1)) (off_lt i)
  else if hb : i < a.baseSize then a.tail[i - a.nFull]'(by unfold baseSize at hb; omega)
  else a.top[i - a.baseSize]'(by unfold size at h; omega)

instance : GetElem? NArr Nat Nat (fun a i => i < a.size) where
  getElem a i h := a.get i h
  getElem? a i := a.get? i
  getElem! a i := (a.get? i).getD default

@[inline] def push (a : NArr) (x : Nat) : NArr :=
  match a with
  | ⟨cs, tl, tp⟩ => ⟨cs, tl, tp.push x⟩

def pushChunks (t : Array Nat) (cs : Array NChunk) (j : Nat) : Nat → Array NChunk
  | 0 => cs
  | n + 1 =>
    if h : j * chunkLen + chunkLen ≤ t.size then
      pushChunks t (cs.push (.ofChunk ⟨t.extract (j * chunkLen) (j * chunkLen + chunkLen),
        by rw [Array.size_extract]; omega⟩)) (j + 1) n
    else cs

def freeze (a : NArr) : NArr :=
  match a with
  | ⟨cs, tl, tp⟩ =>
    let t := tl ++ tp
    let k := t.size / chunkLen
    if k = 0 then ⟨cs, t, #[]⟩
    else ⟨pushChunks t cs 0 k, t.extract (k * chunkLen) t.size, #[]⟩

/-- `push`, with a freeze once the top holds a chunk. -/
@[inline] def pushF (a : NArr) (x : Nat) : NArr :=
  let a := a.push x
  if chunkLen ≤ a.top.size then a.freeze else a

def shrink (a : NArr) (m : Nat) : NArr :=
  match a with
  | ⟨cs, tl, tp⟩ =>
    let nf := cs.size * chunkLen
    if nf + tl.size ≤ m then ⟨cs, tl, tp.shrink (m - (nf + tl.size))⟩
    else if nf ≤ m then ⟨cs, tl.shrink (m - nf), #[]⟩
    else if h : m / chunkLen < cs.size then
      ⟨cs.shrink (m / chunkLen), (cs[m / chunkLen]'h).view.1.extract 0 (m % chunkLen), #[]⟩
    else ⟨#[], #[], #[]⟩

theorem view_size (a : NArr) : a.view.size = a.size := by
  simp only [CArr.size, CArr.baseSize, CArr.nFull_eq, view, Array.size_map, size, baseSize, nFull]

theorem view_get? (a : NArr) (i : Nat) : a.view[i]? = a[i]? := by
  show a.view.get? i = a.get? i
  have hn : a.view.nFull = a.nFull := by simp only [CArr.nFull_eq, view, Array.size_map, nFull]
  have hb : a.view.baseSize = a.baseSize := by simp only [CArr.baseSize, baseSize, hn]; rfl
  unfold CArr.get? get?
  by_cases h : i < a.nFull
  · rw [dite_eq_left (hn ▸ h), dite_eq_left h]
    refine congrArg some ?_
    rw [NChunk.get_eq _ _ (by rw [(NChunk.view _).2]; exact off_lt i)]
    simp only [view, Array.getElem_map]
  · rw [dite_eq_right (hn ▸ h), dite_eq_right h, hn, hb]; rfl

theorem view_push (a : NArr) (x : Nat) : (a.push x).view = a.view.push x := by cases a; rfl

theorem view_pushChunks (t : Array Nat) (n : Nat) : ∀ (cs : Array NChunk) (j : Nat),
    (pushChunks t cs j n).map NChunk.view = CArr.pushChunks t (cs.map NChunk.view) j n := by
  induction n with
  | zero => intro cs j; rfl
  | succ n ih =>
    intro cs j
    simp only [pushChunks, CArr.pushChunks]
    split
    · rw [ih, Array.map_push, NChunk.view_ofChunk]
    · rfl

theorem view_freeze (a : NArr) : a.freeze.view = a.view.freeze := by
  cases a with
  | mk cs tl tp =>
    show NArr.view (if (tl ++ tp).size / chunkLen = 0 then ⟨cs, tl ++ tp, #[]⟩
        else ⟨pushChunks (tl ++ tp) cs 0 ((tl ++ tp).size / chunkLen),
          (tl ++ tp).extract ((tl ++ tp).size / chunkLen * chunkLen) (tl ++ tp).size, #[]⟩) =
      if (tl ++ tp).size / chunkLen = 0 then ⟨cs.map NChunk.view, tl ++ tp, #[]⟩
        else ⟨CArr.pushChunks (tl ++ tp) (cs.map NChunk.view) 0 ((tl ++ tp).size / chunkLen),
          (tl ++ tp).extract ((tl ++ tp).size / chunkLen * chunkLen) (tl ++ tp).size, #[]⟩
    split
    · rfl
    · simp only [view, view_pushChunks]

theorem view_shrink (a : NArr) (m : Nat) : (a.shrink m).view = a.view.shrink m := by
  cases a with
  | mk cs tl tp =>
    have hz : (cs.map NChunk.view).size = cs.size := Array.size_map
    have e : (⟨cs.map NChunk.view, tl, tp⟩ : CArr Nat).shrink m =
        if (cs.map NChunk.view).size * chunkLen + tl.size ≤ m then
          ⟨cs.map NChunk.view, tl, tp.shrink (m - ((cs.map NChunk.view).size * chunkLen + tl.size))⟩
        else if (cs.map NChunk.view).size * chunkLen ≤ m then
          ⟨cs.map NChunk.view, tl.shrink (m - (cs.map NChunk.view).size * chunkLen), #[]⟩
        else if h : m / chunkLen < (cs.map NChunk.view).size then
          ⟨(cs.map NChunk.view).shrink (m / chunkLen),
            ((cs.map NChunk.view)[m / chunkLen]'h).1.extract 0 (m % chunkLen), #[]⟩
        else ⟨#[], #[], #[]⟩ := rfl
    have e' : (⟨cs, tl, tp⟩ : NArr).shrink m =
        if cs.size * chunkLen + tl.size ≤ m then ⟨cs, tl, tp.shrink (m - (cs.size * chunkLen + tl.size))⟩
        else if cs.size * chunkLen ≤ m then ⟨cs, tl.shrink (m - cs.size * chunkLen), #[]⟩
        else if h : m / chunkLen < cs.size then
          ⟨cs.shrink (m / chunkLen), (cs[m / chunkLen]'h).view.1.extract 0 (m % chunkLen), #[]⟩
        else ⟨#[], #[], #[]⟩ := rfl
    show _ = (⟨cs.map NChunk.view, tl, tp⟩ : CArr Nat).shrink m
    rw [e, e']
    have h1' : cs.size * chunkLen + tl.size ≤ m ↔ (cs.map NChunk.view).size * chunkLen + tl.size ≤ m := by rw [hz]
    have h2' : cs.size * chunkLen ≤ m ↔ (cs.map NChunk.view).size * chunkLen ≤ m := by rw [hz]
    by_cases h1 : cs.size * chunkLen + tl.size ≤ m
    · rw [ite_eq_left h1, ite_eq_left (h1'.1 h1), hz]; rfl
    rw [ite_eq_right h1, ite_eq_right (fun h => h1 (h1'.2 h))]
    by_cases h2 : cs.size * chunkLen ≤ m
    · rw [ite_eq_left h2, ite_eq_left (h2'.1 h2), hz]; rfl
    rw [ite_eq_right h2, ite_eq_right (fun h => h2 (h2'.2 h))]
    by_cases h3 : m / chunkLen < cs.size
    · rw [dite_eq_left h3, dite_eq_left (hz.symm ▸ h3)]
      have e1 : (cs.shrink (m / chunkLen)).map NChunk.view = (cs.map NChunk.view).shrink (m / chunkLen) :=
        Array.ext (by simp only [Array.size_map, Array.size_shrink]) fun i h1 h2 => by
          simp only [Array.getElem_map, Array.getElem_shrink]
      simp only [view, e1, Array.getElem_map]
    · rw [dite_eq_right h3, dite_eq_right (hz.symm ▸ h3)]; simp only [view, Array.map_empty]

theorem size_push (a : NArr) (x : Nat) : (a.push x).size = a.size + 1 := by
  rw [← view_size, view_push, CArr.size_push, view_size]

theorem getElem?_push (a : NArr) (x : Nat) (i : Nat) : (a.push x)[i]? = if i = a.size then some x else a[i]? := by
  rw [← view_get?, view_push, CArr.getElem?_push, view_get?, view_size]

theorem getElem?_push_size (a : NArr) (x : Nat) : (a.push x)[a.size]? = some x := by rw [getElem?_push, ite_eq_left rfl]

theorem getElem?_push_lt {a : NArr} {x i : Nat} (h : i < a.size) : (a.push x)[i]? = a[i]? := by
  rw [getElem?_push, ite_eq_right (by omega)]

theorem getElem?_eq_none {a : NArr} {i : Nat} (h : a.size ≤ i) : a[i]? = none := by
  rw [← view_get?]; exact CArr.getElem?_eq_none (by rw [view_size]; exact h)

theorem getElem?_empty (i : Nat) : ({} : NArr)[i]? = none := getElem?_eq_none (Nat.zero_le _)

theorem size_empty : ({} : NArr).size = 0 := rfl

theorem lt_size_of_getElem? {a : NArr} {i x : Nat} (h : a[i]? = some x) : i < a.size :=
  Nat.lt_of_not_le fun hle => by rw [getElem?_eq_none hle] at h; cases h

theorem exists_of_lt {a : NArr} {i : Nat} (h : i < a.size) : ∃ x, a[i]? = some x := by
  obtain ⟨x, hx⟩ := CArr.exists_of_lt (a := a.view) (i := i) (by rw [view_size]; exact h)
  exact ⟨x, by rw [← view_get?]; exact hx⟩

theorem size_freeze (a : NArr) : a.freeze.size = a.size := by
  rw [← view_size, view_freeze, CArr.size_freeze, view_size]

theorem getElem?_freeze (a : NArr) (i : Nat) : a.freeze[i]? = a[i]? := by
  rw [← view_get?, view_freeze, CArr.getElem?_freeze, view_get?]

theorem size_pushF (a : NArr) (x : Nat) : (a.pushF x).size = a.size + 1 := by
  unfold pushF; dsimp only; split
  · rw [size_freeze, size_push]
  · exact size_push a x

theorem getElem?_pushF (a : NArr) (x : Nat) (i : Nat) : (a.pushF x)[i]? = if i = a.size then some x else a[i]? := by
  unfold pushF; dsimp only; split
  · rw [getElem?_freeze, getElem?_push]
  · exact getElem?_push a x i

theorem size_shrink (a : NArr) (m : Nat) : (a.shrink m).size = min m a.size := by
  rw [← view_size, view_shrink, CArr.size_shrink, view_size]

theorem getElem?_shrink (a : NArr) {m i : Nat} (h : i < m) : (a.shrink m)[i]? = a[i]? := by
  rw [← view_get?, view_shrink, CArr.getElem?_shrink _ h, view_get?]

theorem shrink_get? (a : NArr) (n i : Nat) : (a.shrink n)[i]? = if i < n then a[i]? else none := by
  by_cases hn : i < n
  · rw [ite_eq_left hn, getElem?_shrink a hn]
  · rw [ite_eq_right hn]; exact getElem?_eq_none (by rw [size_shrink]; omega)

end NArr

attribute [irreducible] NArr.get? NArr.get NArr.nFull

/-- A `VExpr` constructor over child ids. -/
inductive Node where
  | bvar (i : Nat)
  | sort (u : VLevel)
  | const (c : Name) (us : List VLevel)
  | app (f a : Nat)
  | lam (A b : Nat)
  | pi (A b : Nat)
  | fvar (l : Nat) (A : Nat)
  | lit (n : Nat)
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

theorem normLvE_dblV : normLvE Soulgem.Spec.dblV = Soulgem.Spec.dblV := rfl

theorem normLvE_repeat (k : Nat) :
    normLvE (Nat.repeat Soulgem.Spec.natSuccV k Soulgem.Spec.natZeroV) =
      Nat.repeat Soulgem.Spec.natSuccV k Soulgem.Spec.natZeroV := by
  induction k with
  | zero => rfl
  | succ k ih => show VExpr.app _ (normLvE _) = _; rw [ih]; rfl

theorem normLvE_natB (k : Nat) : normLvE (Soulgem.Spec.natB k) = Soulgem.Spec.natB k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < Soulgem.Spec.natUnaryBelow
    · rw [Soulgem.SpecK.natB_lt h, normLvE_repeat]
    · have hk : k / 2 < k := by unfold Soulgem.Spec.natUnaryBelow at h; omega
      rw [Soulgem.SpecK.natB_ge (by omega)]
      split
      · show VExpr.app (normLvE _) (normLvE _) = _; rw [normLvE_dblV, ih _ hk]
      · show VExpr.app _ (VExpr.app (normLvE _) (normLvE _)) = _; rw [normLvE_dblV, ih _ hk]; rfl

theorem natB_ne_lam (n : Nat) {A b : VExpr} : Soulgem.Spec.natB n ≠ .lam A b := by
  by_cases h : n < Soulgem.Spec.natUnaryBelow
  · rw [Soulgem.SpecK.natB_lt h]; cases n <;> exact fun e => by cases e
  · rw [Soulgem.SpecK.natB_ge (by omega)]; split <;> exact fun e => by cases e

/-- Every child id is below `n`. -/
def Node.Below (n : Nat) : Node → Prop
  | .app f a | .lam f a | .pi f a => f < n ∧ a < n
  | .fvar _ A => A < n
  | _ => True

instance (n : Nat) (x : Node) : Decidable (x.Below n) := by
  cases x <;> unfold Node.Below <;> infer_instance

/-- A denotation: the term read in a context of depth `L` (outer, by level) under `k` local binders. -/
abbrev Den := Nat → Nat → VExpr

/-- The term of id `i` (`default` past the end). -/
@[inline] def tmOf (v : TArr Den) (i : Nat) : Den := v[i]?.getD default

/-- The term a node denotes, its children read from `v`; `fvar l` is `bvar (k + (L - 1 - l))`. -/
def Node.denote (v : TArr Den) : Node → Den
  | .bvar i => fun _ _ => .bvar i
  | .sort u => fun _ _ => .sort u
  | .const c us => fun _ _ => .const c us
  | .app f a => fun L k => .app (tmOf v f L k) (tmOf v a L k)
  | .lam A b => fun L k => .lam (tmOf v A L k) (tmOf v b L (k + 1))
  | .pi A b => fun L k => .forallE (tmOf v A L k) (tmOf v b L (k + 1))
  | .fvar l _ => fun L k => .bvar (k + (L - 1 - l))
  | .lit n => fun _ _ => Soulgem.Spec.natB n

/-- The loose-variable range of a node, its children's read from `r`; a context variable is closed. -/
def Node.range (r : NArr) : Node → Nat
  | .bvar i => i + 1
  | .sort _ | .const .. | .fvar .. | .lit _ => 0
  | .app f a => max (r[f]?.getD 0) (r[a]?.getD 0)
  | .lam A b | .pi A b => max (r[A]?.getD 0) (r[b]?.getD 0 - 1)

def Node.level (lv : NArr) : Node → Nat
  | .fvar l A => max (l + 1) (lv[A]?.getD 0)
  | .app f a | .lam f a | .pi f a => max (lv[f]?.getD 0) (lv[a]?.getD 0)
  | _ => 0

/-- Proof-only step rebuilding the `VExpr` denotation array from `nodes` (never called at runtime). -/
def vFoldStep (acc : TArr Den) (x : Node) : TArr Den := acc.push (x.denote acc)

/-- Proof-only denotation array for a node list (`Store.v` is erased from runtime `Store`). -/
def vFold (xs : List Node) : TArr Den := xs.foldl vFoldStep {}

theorem foldl_vFoldStep_size (xs : List Node) : ∀ acc : TArr Den,
    (xs.foldl vFoldStep acc).size = acc.size + xs.length := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, ih, vFoldStep, TArr.size_push, List.length_cons]
    omega

theorem vFold_size (xs : List Node) : (vFold xs).size = xs.length := by
  simpa [vFold, TArr.size] using foldl_vFoldStep_size xs {}

theorem vFold_snoc (xs : List Node) (x : Node) :
    vFold (xs ++ [x]) = (vFold xs).push (x.denote (vFold xs)) := by
  simp [vFold, List.foldl_append, vFoldStep]

theorem foldl_vFoldStep_getElem?_lt (ys : List Node) : ∀ (acc : TArr Den) {i : Nat}, i < acc.size →
    (ys.foldl vFoldStep acc)[i]? = acc[i]? := by
  induction ys with
  | nil => intro acc i _; rfl
  | cons y ys ih =>
    intro acc i hi
    simp only [List.foldl_cons]
    rw [ih (vFoldStep acc y) (by simp only [vFoldStep, TArr.size_push]; omega)]
    exact TArr.getElem?_push_lt hi

theorem vFold_take_getElem? (xs : List Node) {m i : Nat} (hm : m ≤ xs.length) (h : i < m) :
    (vFold (xs.take m))[i]? = (vFold xs)[i]? := by
  have hlen : (vFold (xs.take m)).size = m := by rw [vFold_size, List.length_take]; omega
  have h1 : xs.take m ++ xs.drop m = xs := List.take_append_drop m xs
  have h2 := foldl_vFoldStep_getElem?_lt (xs.drop m) (vFold (xs.take m)) (i := i) (by omega)
  have h3 : (xs.drop m).foldl vFoldStep (vFold (xs.take m)) = vFold xs := by
    rw [vFold, ← List.foldl_append, h1]; rfl
  rw [h3] at h2
  exact h2.symm

/-- `b` doubled `k` times. -/
def dblBytes (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | k + 1 => dblBytes (b ++ b) k

def zeroPage : ByteArray := dblBytes ((ByteArray.emptyWithCapacity 65536).push 0) 16

/-- `b` grown with zeros to `n` bytes, 64 KiB per step; `n / 65536 + 1` steps always suffice. -/
def zeroFill (n : Nat) (b : ByteArray) : Nat → ByteArray
  | 0 => b
  | fuel + 1 =>
    if b.size < n then zeroFill n (zeroPage.copySlice 0 b b.size (min 65536 (n - b.size)) false) fuel else b

/-- Allocate a zeroed `ByteArray` of `n` bytes with a single allocation (`copySlice` from `zeroPage`). -/
def mkZeroBytes (n : Nat) : ByteArray := zeroFill n (ByteArray.emptyWithCapacity n) (n / 65536 + 1)

structure NodeIdxTbl where
  slots : ByteArray := ByteArray.empty
  tags  : ByteArray := ByteArray.empty
  cap   : Nat := 0
  count : Nat := 0
  used  : Nat := 0
  deriving Inhabited

namespace NodeIdxTbl

@[inline] def mixWord (h : UInt64) : UInt64 :=
  let h := h ^^^ (h >>> 32)
  h * 0x9e3779b97f4a7c15

@[inline] def mixSlot (h : UInt64) : USize :=
  let h := mixWord h
  (h ^^^ (h >>> 32)).toUSize

@[inline] def tagOf (h : UInt64) : UInt8 := (mixWord h >>> 57).toUInt8 ||| 0x80

theorem usize_add_lt_of_le {b sz : USize} {k : Nat} (hk : k ≤ 3)
    (hlt : b + 3 < sz) (hno : b ≤ b + 3) : (b + USize.ofNat k).toNat < sz.toNat := by
  have h1 : (b + 3).toNat < sz.toNat := hlt
  have h2 : b.toNat ≤ (b + 3).toNat := hno
  have h3 : (b + 3).toNat = (b.toNat + 3) % USize.size := by
    simp [USize.toNat_add]
  have hsz : 3 < USize.size := by cases USize.size_eq <;> omega
  have hbn : b.toNat + 3 < USize.size := by
    rcases Nat.lt_or_ge (b.toNat + 3) USize.size with hlt' | hge
    · exact hlt'
    · have hb : b.toNat < USize.size := b.toNat_lt_size
      have hmod : (b.toNat + 3) % USize.size = b.toNat + 3 - USize.size := by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      omega
  have hk2 : (b + USize.ofNat k).toNat = (b.toNat + k % USize.size) % USize.size := by
    simp [USize.toNat_add, USize.toNat_ofNat]
  have hkm : k % USize.size = k := Nat.mod_eq_of_lt (by omega)
  rw [hk2, hkm, Nat.mod_eq_of_lt (by omega)]
  rw [h3, Nat.mod_eq_of_lt hbn] at h1
  omega

theorem size_toUSize_le (a : ByteArray) : a.size.toUSize.toNat ≤ a.size := by
  simp [Nat.toUSize, USize.toNat_ofNat]
  exact Nat.mod_le _ _

@[inline] def getSlotFast (slots : ByteArray) (sz : USize) (hsz : sz.toNat ≤ slots.size) (p : USize) : UInt32 :=
  let b : USize := p <<< 2
  if h : b + 3 < sz ∧ b ≤ b + 3 then
    have h0 : b.toNat < slots.size := by
      have := usize_add_lt_of_le (k := 0) (by omega) h.1 h.2
      simp at this; omega
    have h1 : (b + 1).toNat < slots.size :=
      Nat.lt_of_lt_of_le (usize_add_lt_of_le (k := 1) (by omega) h.1 h.2) hsz
    have h2 : (b + 2).toNat < slots.size :=
      Nat.lt_of_lt_of_le (usize_add_lt_of_le (k := 2) (by omega) h.1 h.2) hsz
    have h3 : (b + 3).toNat < slots.size :=
      Nat.lt_of_lt_of_le (usize_add_lt_of_le (k := 3) (by omega) h.1 h.2) hsz
    (slots.uget b h0).toUInt32 |||
    ((slots.uget (b + 1) h1).toUInt32 <<< 8) |||
    ((slots.uget (b + 2) h2).toUInt32 <<< 16) |||
    ((slots.uget (b + 3) h3).toUInt32 <<< 24)
  else 0

@[inline] def setSlotFast (slots : ByteArray) (p : USize) (v : UInt32) : ByteArray :=
  let b : USize := p <<< 2
  let sz : USize := slots.size.toUSize
  if h : b + 3 < sz ∧ b ≤ b + 3 then
    have hsz : sz.toNat ≤ slots.size := size_toUSize_le slots
    have h0 : b.toNat < slots.size := by
      have := usize_add_lt_of_le (k := 0) (by omega) h.1 h.2
      simp at this; omega
    have h1 : (b + 1).toNat < slots.size :=
      Nat.lt_of_lt_of_le (usize_add_lt_of_le (k := 1) (by omega) h.1 h.2) hsz
    have h2 : (b + 2).toNat < slots.size :=
      Nat.lt_of_lt_of_le (usize_add_lt_of_le (k := 2) (by omega) h.1 h.2) hsz
    have h3 : (b + 3).toNat < slots.size :=
      Nat.lt_of_lt_of_le (usize_add_lt_of_le (k := 3) (by omega) h.1 h.2) hsz
    let s1 := slots.uset b v.toUInt8 h0
    have e1 : s1.size = slots.size := Array.size_set ..
    let s2 := s1.uset (b + 1) (v >>> 8).toUInt8 (e1 ▸ h1)
    have e2 : s2.size = slots.size := (Array.size_set ..).trans e1
    let s3 := s2.uset (b + 2) (v >>> 16).toUInt8 (e2 ▸ h2)
    have e3 : s3.size = slots.size := (Array.size_set ..).trans e2
    s3.uset (b + 3) (v >>> 24).toUInt8 (e3 ▸ h3)
  else slots

/-- The control byte at slot `p` (`0`, read as empty, past the end). -/
@[inline] def getTag (tags : ByteArray) (tsz : USize) (htsz : tsz.toNat ≤ tags.size) (p : USize) : UInt8 :=
  if h : p < tsz then tags.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.1 h) htsz) else 0

@[inline] def setTag (tags : ByteArray) (p : USize) (t : UInt8) : ByteArray :=
  if h : p.toNat < tags.size then tags.uset p t h else tags

/-- The store id a slot value `v` names when that node is `x`. -/
@[inline] def hitAt (nodes : CArr Node) (x : Node) (v : UInt32) : Option Nat :=
  if v ≥ 2 then
    let j := (v - 2).toNat
    if h : j < nodes.size then if nodes[j] = x then some j else none else none
  else none

theorem hitAt_sound {nodes : CArr Node} {x : Node} {v : UInt32} {j : Nat}
    (h : hitAt nodes x v = some j) : nodes[j]? = some x := by
  unfold hitAt at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · cases h; rename_i hlt heq; exact (CArr.getElem?_eq_some hlt).trans (congrArg some heq)
      · cases h
    · cases h
  · cases h

def findGo (slots : ByteArray) (sz : USize) (hsz : sz.toNat ≤ slots.size) (tags : ByteArray) (tsz : USize)
    (htsz : tsz.toNat ≤ tags.size) (mask : USize) (nodes : @& CArr Node) (x : @& Node) (t : UInt8) (miss : Nat)
    (p : USize) : Nat → Nat
  | 0 => miss
  | fuel + 1 =>
    let g := getTag tags tsz htsz p
    if g == 0 then miss
    else
      match (if g == t then hitAt nodes x (getSlotFast slots sz hsz p) else none) with
      | some j => j
      | none => findGo slots sz hsz tags tsz htsz mask nodes x t miss ((p + 1) &&& mask) fuel

theorem findGo_sound {slots sz hsz tags tsz htsz mask nodes x t miss p fuel j}
    (h : findGo slots sz hsz tags tsz htsz mask nodes x t miss p fuel = j) : j = miss ∨ nodes[j]? = some x := by
  induction fuel generalizing p with
  | zero => exact Or.inl h.symm
  | succ fuel ih =>
    simp only [findGo] at h
    split at h
    · exact Or.inl h.symm
    · split at h
      · rename_i j' hhit
        subst h
        split at hhit
        · exact Or.inr (hitAt_sound hhit)
        · cases hhit
      · exact ih h

/-- The id of an entry equal to `x` (hash `h`), or `miss`. -/
@[inline] def findIdx (t : NodeIdxTbl) (nodes : CArr Node) (x : Node) (h : UInt64) (miss : Nat) : Nat :=
  if t.count == 0 || t.cap == 0 then miss
  else
    let mask := t.cap.toUSize - 1
    findGo t.slots t.slots.size.toUSize (size_toUSize_le t.slots) t.tags t.tags.size.toUSize
      (size_toUSize_le t.tags) mask nodes x (tagOf h) miss (mixSlot h &&& mask) t.cap

theorem findIdx_sound {t : NodeIdxTbl} {nodes : CArr Node} {x : Node} {h : UInt64} {miss j : Nat}
    (hf : t.findIdx nodes x h miss = j) : j = miss ∨ nodes[j]? = some x := by
  unfold findIdx at hf
  split at hf
  · exact Or.inl hf.symm
  · exact findGo_sound hf

def probeEmptyGo (tags : @& ByteArray) (tsz : USize) (htsz : tsz.toNat ≤ tags.size) (mask p : USize) :
    Nat → USize
  | 0 => mask + 1
  | fuel + 1 => if getTag tags tsz htsz p == 0 then p else probeEmptyGo tags tsz htsz mask ((p + 1) &&& mask) fuel

/-- Move the live entries of old slots `i ..` (`fuel` of them left) into the new arrays. -/
def rehashGo (oldSlots : @& ByteArray) (oldSz : USize) (hold : oldSz.toNat ≤ oldSlots.size)
    (nodes : @& CArr Node) (newCap : Nat) (i : USize) (newSlots newTags : ByteArray) (newCount : Nat) :
    Nat → NodeIdxTbl
  | 0 => ⟨newSlots, newTags, newCap, newCount, newCount⟩
  | fuel + 1 =>
    let v := getSlotFast oldSlots oldSz hold i
    if v ≥ 2 then
      let j := (v - 2).toNat
      if hj : j < nodes.size then
        let h := hash nodes[j]
        let mask := newCap.toUSize - 1
        let p := probeEmptyGo newTags newTags.size.toUSize (size_toUSize_le newTags) mask (mixSlot h &&& mask)
            newCap
        if p ≤ mask then
          rehashGo oldSlots oldSz hold nodes newCap (i + 1) (setSlotFast newSlots p v)
            (setTag newTags p (tagOf h)) (newCount + 1) fuel
        else rehashGo oldSlots oldSz hold nodes newCap (i + 1) newSlots newTags newCount fuel
      else rehashGo oldSlots oldSz hold nodes newCap (i + 1) newSlots newTags newCount fuel
    else rehashGo oldSlots oldSz hold nodes newCap (i + 1) newSlots newTags newCount fuel

def rehash (t : NodeIdxTbl) (nodes : CArr Node) (newCap : Nat) : NodeIdxTbl :=
  match t with
  | ⟨oldSlots, _, oldCap, _, _⟩ =>
    rehashGo oldSlots oldSlots.size.toUSize (size_toUSize_le oldSlots) nodes newCap 0
      (mkZeroBytes (newCap * 4)) (mkZeroBytes newCap) 0 oldCap

def probeInsertGo (slots : @& ByteArray) (sz : USize) (hsz : sz.toNat ≤ slots.size) (tags : @& ByteArray)
    (tsz : USize) (htsz : tsz.toNat ≤ tags.size) (mask : USize) (nodes : @& CArr Node) (x : @& Node) (t : UInt8)
    (p : USize) (hasTomb : Bool) (tombP : USize) : Nat → USize
  | 0 => if hasTomb then (tombP <<< 2) ||| 1 else 3
  | fuel + 1 =>
    let g := getTag tags tsz htsz p
    if g == 0 then
      if hasTomb then (tombP <<< 2) ||| 1 else (p <<< 2) ||| 2
    else if g == 1 then
      if hasTomb then probeInsertGo slots sz hsz tags tsz htsz mask nodes x t ((p + 1) &&& mask) true tombP fuel
      else probeInsertGo slots sz hsz tags tsz htsz mask nodes x t ((p + 1) &&& mask) true p fuel
    else if g == t && (hitAt nodes x (getSlotFast slots sz hsz p)).isSome then p <<< 2
    else probeInsertGo slots sz hsz tags tsz htsz mask nodes x t ((p + 1) &&& mask) hasTomb tombP fuel

@[inline] def insertNoGrow (slots tags : ByteArray) (cap : Nat) (nodes : CArr Node) (x : Node) (h : UInt64)
    (id : Nat) (count used : Nat) : NodeIdxTbl :=
  let capU := cap.toUSize
  let mask := capU - 1
  let t := tagOf h
  let r := probeInsertGo slots slots.size.toUSize (size_toUSize_le slots) tags tags.size.toUSize
    (size_toUSize_le tags) mask nodes x t (mixSlot h &&& mask) false 0 cap
  let p := r >>> 2
  let kind := (r &&& 3).toUInt8
  let enc : UInt32 := (id + 2).toUInt32
  if kind == 0 then ⟨setSlotFast slots p enc, setTag tags p t, cap, count, used⟩
  else if kind == 1 then ⟨setSlotFast slots p enc, setTag tags p t, cap, count + 1, used⟩
  else if kind == 2 then ⟨setSlotFast slots p enc, setTag tags p t, cap, count + 1, used + 1⟩
  else ⟨slots, tags, cap, count, used⟩

/-- `c` doubled until `need + 1` entries are below a 0.7 load; `need + 1` doublings always suffice. -/
def capGo (need c : Nat) : Nat → Nat
  | 0 => c
  | fuel + 1 => if (need + 1) * 10 ≥ c * 7 then capGo need (c * 2) fuel else c

def nextCapFor (need : Nat) : Nat := capGo need 16 (need + 1)

def insert (t : NodeIdxTbl) (nodes : CArr Node) (x : Node) (h : UInt64) (id : Nat) : NodeIdxTbl :=
  if id ≥ 0xFFFFFFFE then t
  else
    match t with
    | ⟨slots, tags, cap, count, used⟩ =>
      if cap == 0 then
        insertNoGrow (mkZeroBytes 64) (mkZeroBytes 16) 16 nodes x h id 0 0
      else if (used + 1) * 10 ≥ cap * 7 then
        let newCap := if count * 2 ≥ cap then cap * 2 else cap
        match rehash ⟨slots, tags, cap, count, used⟩ nodes newCap with
        | ⟨slots', tags', cap', count', used'⟩ => insertNoGrow slots' tags' cap' nodes x h id count' used'
      else
        insertNoGrow slots tags cap nodes x h id count used

def probeEraseGo (slots : @& ByteArray) (sz : USize) (hsz : sz.toNat ≤ slots.size) (mask : USize)
    (enc : UInt32) (p : USize) : Nat → USize
  | 0 => mask + 1
  | fuel + 1 =>
    let v := getSlotFast slots sz hsz p
    if v == 0 then mask + 1
    else if v == enc then p
    else probeEraseGo slots sz hsz mask enc ((p + 1) &&& mask) fuel

/-- Erase the entry holding exact store id `id` (`enc = id + 2`), mutating the arrays in place (rc=1). -/
def eraseAt (t : NodeIdxTbl) (h : UInt64) (id : Nat) : NodeIdxTbl :=
  if id ≥ 0xFFFFFFFE then t
  else
    match t with
    | ⟨slots, tags, cap, count, used⟩ =>
      if count == 0 || cap == 0 then ⟨slots, tags, cap, count, used⟩
      else
        let capU := cap.toUSize
        let mask := capU - 1
        let p := probeEraseGo slots slots.size.toUSize (size_toUSize_le slots) mask (id + 2).toUInt32
            (mixSlot h &&& mask) cap
        if p ≤ mask then ⟨setSlotFast slots p 1, setTag tags p 1, cap, count - 1, used⟩
        else ⟨slots, tags, cap, count, used⟩

/-- Insert the live entries of source slots `i ..` (`fuel` of them left) into `dst`. -/
def mergeGo (srcSlots : @& ByteArray) (srcSz : USize) (hsrc : srcSz.toNat ≤ srcSlots.size)
    (nodes : @& CArr Node) (i : USize) (dst : NodeIdxTbl) : Nat → NodeIdxTbl
  | 0 => dst
  | fuel + 1 =>
    let v := getSlotFast srcSlots srcSz hsrc i
    if v ≥ 2 then
      let j := (v - 2).toNat
      if hj : j < nodes.size then
        let x := nodes[j]
        mergeGo srcSlots srcSz hsrc nodes (i + 1) (dst.insert nodes x (hash x) j) fuel
      else mergeGo srcSlots srcSz hsrc nodes (i + 1) dst fuel
    else mergeGo srcSlots srcSz hsrc nodes (i + 1) dst fuel

/-- Merge all live entries of `src` into `dst` (used by `Store.freeze`), resizing `dst` at most once. -/
def mergeInto (src dst : NodeIdxTbl) (nodes : CArr Node) : NodeIdxTbl :=
  if src.count == 0 then dst
  else
    let need := dst.used + src.count
    let dst :=
      if dst.cap == 0 then
        let c := nextCapFor src.count
        ⟨mkZeroBytes (c * 4), mkZeroBytes c, c, 0, 0⟩
      else if (need + 1) * 10 ≥ dst.cap * 7 then
        dst.rehash nodes (nextCapFor (dst.count + src.count))
      else dst
    mergeGo src.slots src.slots.size.toUSize (size_toUSize_le src.slots) nodes 0 dst src.cap

/-- Build a fresh compact table for `nodes[lo .. hi)` (used when `truncate` drops most of `top`). -/
def rebuildRange (nodes : CArr Node) (lo hi : Nat) : NodeIdxTbl :=
  if hi ≤ lo then {}
  else Id.run do
    let kept := hi - lo
    let cap := nextCapFor kept
    let mut t : NodeIdxTbl := ⟨mkZeroBytes (cap * 4), mkZeroBytes cap, cap, 0, 0⟩
    for k in [0:kept] do
      let j := lo + k
      if hj : j < nodes.size then
        let x := nodes[j]
        t := t.insert nodes x (hash x) j
    return t

end NodeIdxTbl

attribute [irreducible] zeroPage mkZeroBytes NodeIdxTbl.insert NodeIdxTbl.rehash
  NodeIdxTbl.eraseAt NodeIdxTbl.mergeInto NodeIdxTbl.rebuildRange

/-- The base's hash map: `mid` over `big`; `mid` merges into `big` once `big.count ≤ midShare * mid.count`. -/
structure BaseTbl where
  mid : NodeIdxTbl := {}
  big : NodeIdxTbl := {}
  deriving Inhabited

namespace BaseTbl

def midShare : Nat := 8

@[inline] def findIdx (t : BaseTbl) (nodes : CArr Node) (x : Node) (h : UInt64) (miss : Nat) : Nat :=
  let j := t.mid.findIdx nodes x h miss
  if j < miss then j else t.big.findIdx nodes x h miss

theorem findIdx_sound {t : BaseTbl} {nodes : CArr Node} {x : Node} {h : UInt64} {miss j : Nat}
    (hf : t.findIdx nodes x h miss = j) : j = miss ∨ nodes[j]? = some x := by
  unfold findIdx at hf
  dsimp only at hf
  split at hf
  · exact NodeIdxTbl.findIdx_sound hf
  · exact NodeIdxTbl.findIdx_sound hf

def absorb (ids : NodeIdxTbl) (t : BaseTbl) (nodes : CArr Node) : BaseTbl :=
  match t with
  | ⟨mid, big⟩ =>
    let mid := NodeIdxTbl.mergeInto ids mid nodes
    if big.count ≤ mid.count * midShare then ⟨{}, NodeIdxTbl.mergeInto mid big nodes⟩ else ⟨mid, big⟩

def collapse (t : BaseTbl) (nodes : CArr Node) : NodeIdxTbl :=
  match t with
  | ⟨mid, big⟩ => NodeIdxTbl.mergeInto mid big nodes

end BaseTbl

structure Store where
  nodes : CArr Node := {}
  r : NArr := {}
  lv : NArr := {}
  ids : NodeIdxTbl := {}
  bids : BaseTbl := {}

namespace Store

/-- Proof-only denotation array of `s` (zero runtime storage). -/
def v (s : Store) : TArr Den := vFold s.nodes.toList

theorem v_size_eq (s : Store) : s.v.size = s.nodes.size := by
  rw [Store.v, vFold_size, CArr.length_toList]

@[inline] def size (s : Store) : Nat := s.nodes.size
/-- The denotation of id `i`: `s.tm i L 0` is its term in a context of depth `L`. -/
@[inline] def tm (s : Store) (i : Nat) : Den := tmOf s.v i
@[inline] def rng (s : Store) (i : Nat) : Nat := s.r[i]?.getD 0
/-- One past the highest context-variable level `i` reaches, annotations included. -/
@[inline] def lvl (s : Store) (i : Nat) : Nat := s.lv[i]?.getD 0
@[inline] def node? (s : Store) (i : Nat) : Option Node := s.nodes[i]?

def freeze (s : Store) : Store :=
  match s with
  | ⟨nodes, r, lv, ids, bids⟩ =>
    let bids' := BaseTbl.absorb ids bids nodes
    ⟨nodes.freeze, r.freeze, lv.freeze, {}, bids'⟩

theorem freeze_v (s : Store) : s.freeze.v = s.v := by
  cases s; simp [freeze, Store.v, CArr.toList_freeze]

structure Inv (s : Store) : Prop where
  v_size : s.v.size = s.nodes.size
  r_size : s.r.size = s.nodes.size
  lv_size : s.lv.size = s.nodes.size
  node : ∀ i x, s.nodes[i]? = some x → x.Below i ∧ s.tm i = x.denote s.v
  r_eq : ∀ i (x : Node), s.nodes[i]? = some x → s.rng i = x.range s.r
  lv_eq : ∀ i (x : Node), s.nodes[i]? = some x → s.lvl i = x.level s.lv
  closed : ∀ i L k, s.lvl i ≤ L → (s.tm i L k).ClosedN (max (s.rng i) (k + L))

/-- `t` extends `s`: every id of `s` keeps its node, term, range and level. -/
structure Le (s t : Store) : Prop where
  size : s.size ≤ t.size
  tm : ∀ i, i < s.size → t.tm i = s.tm i
  nodes : ∀ i, i < s.size → t.nodes[i]? = s.nodes[i]?
  rng : ∀ i, i < s.size → t.rng i = s.rng i
  lvl : ∀ i, i < s.size → t.lvl i = s.lvl i

theorem Le.refl (s : Store) : Le s s := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Le.trans {s t u : Store} (h₁ : Le s t) (h₂ : Le t u) : Le s u :=
  ⟨Nat.le_trans h₁.size h₂.size, fun i hi => (h₂.tm i (Nat.lt_of_lt_of_le hi h₁.size)).trans (h₁.tm i hi),
    fun i hi => (h₂.nodes i (Nat.lt_of_lt_of_le hi h₁.size)).trans (h₁.nodes i hi),
    fun i hi => (h₂.rng i (Nat.lt_of_lt_of_le hi h₁.size)).trans (h₁.rng i hi),
    fun i hi => (h₂.lvl i (Nat.lt_of_lt_of_le hi h₁.size)).trans (h₁.lvl i hi)⟩

/-- Append `x` using its precomputed hash `h` (no sharing lookup, no re-hashing). -/
def pushWithHash (s : Store) (x : Node) (h : UInt64) : Store × Nat :=
  match s with
  | ⟨nodes, r, lv, ids, bids⟩ =>
    let n := nodes.size
    let k := x.range r
    let d := x.level lv
    let ids' := ids.insert nodes x h n
    (⟨nodes.push x, r.push k, lv.push d, ids', bids⟩, n)

def pushNode (s : Store) (x : Node) (h : UInt64) : Store :=
  match s with
  | ⟨nodes, r, lv, ids, bids⟩ =>
    let k := x.range r
    let d := x.level lv
    let ids' := ids.insert nodes x h nodes.size
    ⟨nodes.push x, r.push k, lv.push d, ids', bids⟩

/-- Append `x` (no sharing lookup). -/
@[inline] def push (s : Store) (x : Node) : Store × Nat := s.pushWithHash x (hash x)

theorem pushWithHash_eq (s : Store) (x : Node) (h : UInt64) : s.pushWithHash x h =
    (⟨s.nodes.push x, s.r.push (x.range s.r), s.lv.push (x.level s.lv), s.ids.insert s.nodes x h s.nodes.size, s.bids⟩,
      s.nodes.size) := by
  cases s; rfl

theorem pushWithHash_pushNode (s : Store) (x : Node) (h : UInt64) :
    s.pushWithHash x h = (s.pushNode x h, s.size) := by
  cases s; rfl

theorem pushWithHash_v (s : Store) (x : Node) (h : UInt64) : (s.pushWithHash x h).1.v = s.v.push (x.denote s.v) := by
  cases s; simp [pushWithHash, Store.v, CArr.toList_push, vFold_snoc]

@[inline] def lookup (s : @& Store) (x : @& Node) (h : UInt64) : Nat :=
  let n := s.nodes.size
  let j := s.ids.findIdx s.nodes x h n
  if j < n then j else s.bids.findIdx s.nodes x h n

theorem lookup_sound {s : Store} {x : Node} {h : UInt64} {j : Nat} (hl : s.lookup x h = j) (hj : j < s.size) :
    s.nodes[j]? = some x := by
  unfold lookup at hl
  dsimp only at hl
  split at hl
  · rcases NodeIdxTbl.findIdx_sound hl with e | e
    · subst e; unfold size at hj; omega
    · exact e
  · rcases BaseTbl.findIdx_sound hl with e | e
    · subst e; unfold size at hj; omega
    · exact e

theorem lookup_miss {s : Store} {x : Node} {h : UInt64} {j : Nat} (hl : s.lookup x h = j) (hj : ¬ j < s.size) :
    j = s.size := by
  unfold lookup at hl
  dsimp only at hl
  split at hl
  · rcases NodeIdxTbl.findIdx_sound hl with e | e
    · exact e
    · exact absurd (CArr.lt_size_of_getElem? e) hj
  · rcases BaseTbl.findIdx_sound hl with e | e
    · exact e
    · exact absurd (CArr.lt_size_of_getElem? e) hj

def internRaw (s : Store) (x : Node) : Store × Nat :=
  let h := hash x
  let j := s.lookup x h
  (if j < s.size then s else s.pushNode x h, j)

/-- The id of `x` with its levels normalized. -/
@[inline] def intern (s : Store) (x : Node) : Store × Nat := s.internRaw x.normLv

/-- The node with its child ids mapped by a partial map: `none` when a child has no image. -/
def _root_.Sgcheck.U.Node.mapIdsM? (f : Nat → Option Nat) : Node → Option Node
  | .app a b => do pure (.app (← f a) (← f b))
  | .lam a b => do pure (.lam (← f a) (← f b))
  | .pi a b => do pure (.pi (← f a) (← f b))
  | .fvar l a => do pure (.fvar l (← f a))
  | x => some x

/-- The marked ids at or above `m`, ascending, with their nodes. -/
def copyList (s : Store) (m : Nat) (keep : Array Bool) : List (Nat × Node) :=
  (List.range (s.size - m)).filterMap fun k => if keep[k]! then (s.nodes[m + k]?).map (m + k, ·) else none

/-- An id's image after compaction: itself below `m`, else its copy's id. -/
@[inline] def image (m : Nat) (remap : Std.HashMap Nat Nat) (c : Nat) : Option Nat :=
  if c < m then some c else remap[c]?

def replay (m : Nat) : List (Nat × Node) → Store → Std.HashMap Nat Nat → Option (Store × Std.HashMap Nat Nat)
  | [], t, remap => some (t, remap)
  | (i, x) :: rest, t, remap => do
    let x' ← x.mapIdsM? (image m remap)
    let (t', j) := t.internRaw x'
    replay m rest t' (remap.insert i j)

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
      | some (.fvar _ a) => if m ≤ a then keep := keep.set! (a - m) true
      | _ => pure ()
  return keep

def dropIds (nodes : CArr Node) (m : Nat) (ids : NodeIdxTbl) (bids : BaseTbl) :
    NodeIdxTbl × BaseTbl := Id.run do
  let baseSz := nodes.baseSize
  if m == baseSz then
    return ({}, bids)
  else if m < baseSz then
    let mut bids := bids.collapse nodes
    for k in [0:baseSz - m] do
      let idx := m + k
      if h : idx < nodes.size then
        bids := bids.eraseAt (hash nodes[idx]) idx
    return ({}, { big := bids })
  else
    let kept := m - baseSz
    let dropped := nodes.size - m
    if dropped == 0 then
      return (ids, bids)
    else if dropped > 256 && kept * 4 < dropped then
      return (NodeIdxTbl.rebuildRange nodes baseSz m, bids)
    else
      let mut ids := ids
      for k in [0:dropped] do
        let idx := m + k
        if h : idx < nodes.size then
          ids := ids.eraseAt (hash nodes[idx]) idx
      return (ids, bids)

/-- The first `m` ids (in place: `s` is taken apart). -/
def truncate (s : Store) (m : Nat) : Store :=
  match s with
  | ⟨nodes, r, lv, ids, bids⟩ =>
    let (ids, bids) := dropIds nodes m ids bids
    ⟨nodes.shrink m, r.shrink m, lv.shrink m, ids, bids⟩

def compact (s : Store) (m : Nat) (roots : Array Nat) : Option (Store × Array Nat) :=
  let copy := copyList s m (marks s m roots)
  do
    let (t, remap) ← replay m copy (s.truncate m) {}
    let rs ← roots.mapM (image m remap)
    pure (t, rs)

theorem tmOf_push_lt {v : TArr Den} {e : Den} {i : Nat} (h : i < v.size) : tmOf (v.push e) i = tmOf v i := by
  simp only [tmOf, TArr.getElem?_push_lt h]

theorem denote_push {v : TArr Den} {e : Den} {x : Node} (h : x.Below v.size) :
    x.denote (v.push e) = x.denote v := by
  cases x <;> simp only [Node.denote, Node.Below] at h ⊢ <;> simp only [tmOf_push_lt h.1, tmOf_push_lt h.2]

theorem range_push {r : NArr} {k : Nat} {x : Node} (h : x.Below r.size) : x.range (r.push k) = x.range r := by
  cases x <;> simp only [Node.range, Node.Below] at h ⊢ <;>
    simp only [NArr.getElem?_push_lt h.1, NArr.getElem?_push_lt h.2]

theorem level_push {lv : NArr} {k : Nat} {x : Node} (h : x.Below lv.size) : x.level (lv.push k) = x.level lv := by
  cases x with
  | app f a | lam f a | pi f a =>
    simp only [Node.Below] at h
    simp only [Node.level, NArr.getElem?_push_lt h.1, NArr.getElem?_push_lt h.2]
  | fvar l A =>
    simp only [Node.Below] at h
    simp only [Node.level, NArr.getElem?_push_lt h]
  | bvar _ | sort _ | const _ _ | lit _ => rfl

theorem closed_denote {s : Store} (hs : s.Inv) (x : Node) {L k : Nat} (hL : x.level s.lv ≤ L) :
    (x.denote s.v L k).ClosedN (max (x.range s.r) (k + L)) := by
  have hc := hs.closed
  cases x with
  | bvar i => show i < _; simp only [Node.range]; omega
  | sort _ => trivial
  | const _ _ => trivial
  | lit n => exact (Soulgem.SpecK.natB_closed n).mono (Nat.zero_le _)
  | app f a =>
    simp only [Node.level] at hL
    exact ⟨(hc f L k (by simp only [lvl]; omega)).mono (by simp only [Node.range, rng]; omega),
      (hc a L k (by simp only [lvl]; omega)).mono (by simp only [Node.range, rng]; omega)⟩
  | lam A b | pi A b =>
    simp only [Node.level] at hL
    exact ⟨(hc A L k (by simp only [lvl]; omega)).mono (by simp only [Node.range, rng]; omega),
      (hc b L (k + 1) (by simp only [lvl]; omega)).mono (by simp only [Node.range, rng]; omega)⟩
  | fvar l A => show _ < _; simp only [Node.level] at hL; simp only [Node.range]; omega

theorem pushWithHash_spec {s : Store} (hs : s.Inv) {x : Node} (hx : x.Below s.size) (h : UInt64) :
    (s.pushWithHash x h).1.Inv ∧ Le s (s.pushWithHash x h).1 ∧ (s.pushWithHash x h).2 < (s.pushWithHash x h).1.size ∧
      (s.pushWithHash x h).1.tm (s.pushWithHash x h).2 = x.denote s.v := by
  have hv : x.Below s.v.size := hs.v_size ▸ hx
  have hr : x.Below s.r.size := hs.r_size ▸ hx
  have hl : x.Below s.lv.size := hs.lv_size ▸ hx
  have hpv : (s.pushWithHash x h).1.v = s.v.push (x.denote s.v) := pushWithHash_v s x h
  have below : ∀ {i} {y : Node}, s.nodes[i]? = some y → i < s.nodes.size ∧ y.Below i := fun hy =>
    ⟨CArr.lt_size_of_getElem? hy, (hs.node _ _ hy).1⟩
  have mono : ∀ {i n} {y : Node}, y.Below i → i < n → y.Below n := fun {i n y} hb hi => by
    cases y <;> simp only [Node.Below] at hb ⊢ <;> omega
  have nodesP : ∀ i, (s.pushWithHash x h).1.nodes[i]? = if i = s.nodes.size then some x else s.nodes[i]? :=
    fun i => by rw [pushWithHash_eq]; exact CArr.getElem?_push _ _ _
  have tmP : ∀ i, (s.pushWithHash x h).1.tm i = if i = s.nodes.size then x.denote s.v else s.tm i := fun i => by
    simp only [tm, hpv, tmOf, TArr.getElem?_push, CArr.getElem?_push, ← hs.v_size]; split <;> rfl
  have rngP : ∀ i, (s.pushWithHash x h).1.rng i = if i = s.nodes.size then x.range s.r else s.rng i := fun i => by
    simp only [pushWithHash_eq, rng, NArr.getElem?_push, ← hs.r_size]; split <;> rfl
  have lvlP : ∀ i, (s.pushWithHash x h).1.lvl i = if i = s.nodes.size then x.level s.lv else s.lvl i := fun i => by
    simp only [pushWithHash_eq, lvl, NArr.getElem?_push, ← hs.lv_size]; split <;> rfl
  have rP : (s.pushWithHash x h).1.r = s.r.push (x.range s.r) := by rw [pushWithHash_eq]
  have lP : (s.pushWithHash x h).1.lv = s.lv.push (x.level s.lv) := by rw [pushWithHash_eq]
  have szP : (s.pushWithHash x h).1.nodes.size = s.nodes.size + 1 := by
    rw [pushWithHash_eq]; exact CArr.size_push _ _
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact v_size_eq _
  · rw [rP, szP, NArr.size_push, hs.r_size]
  · rw [lP, szP, NArr.size_push, hs.lv_size]
  · intro i y hy
    rw [nodesP] at hy
    split at hy
    · cases hy; subst i
      exact ⟨hx, by rw [tmP, if_pos rfl, hpv, denote_push hv]⟩
    · have ⟨hi, hb⟩ := below hy
      refine ⟨hb, ?_⟩
      rw [tmP, if_neg (by omega), hpv, denote_push (mono hb (hs.v_size ▸ hi))]
      exact (hs.node i y hy).2
  · intro i y hy
    rw [nodesP] at hy
    split at hy
    · cases hy; subst i; rw [rngP, if_pos rfl, rP, range_push hr]
    · have ⟨hi, hb⟩ := below hy
      rw [rngP, if_neg (by omega), rP, range_push (mono hb (hs.r_size ▸ hi))]
      exact hs.r_eq i y hy
  · intro i y hy
    rw [nodesP] at hy
    split at hy
    · cases hy; subst i; rw [lvlP, if_pos rfl, lP, level_push hl]
    · have ⟨hi, hb⟩ := below hy
      rw [lvlP, if_neg (by omega), lP, level_push (mono hb (hs.lv_size ▸ hi))]
      exact hs.lv_eq i y hy
  · intro i L k hL
    rw [lvlP] at hL
    rw [tmP, rngP]
    split
    · rename_i hi; rw [if_pos hi] at hL; exact closed_denote hs x hL
    · rename_i hi; rw [if_neg hi] at hL; exact hs.closed i L k hL
  · simp only [size, szP]; omega
  · intro i hi
    rw [tmP, if_neg (by simp only [size] at hi; omega)]
  · intro i hi
    rw [nodesP, if_neg (by simp only [size] at hi; omega)]
  · intro i hi
    rw [rngP, if_neg (by simp only [size] at hi; omega)]
  · intro i hi
    rw [lvlP, if_neg (by simp only [size] at hi; omega)]
  · rw [pushWithHash_eq]; simp only [size, szP, CArr.size_push]; omega
  · rw [tmP, pushWithHash_eq, if_pos rfl]

theorem push_spec {s : Store} (hs : s.Inv) {x : Node} (hx : x.Below s.size) :
    (s.push x).1.Inv ∧ Le s (s.push x).1 ∧ (s.push x).2 < (s.push x).1.size ∧
      (s.push x).1.tm (s.push x).2 = x.denote s.v :=
  pushWithHash_spec hs hx (hash x)

theorem Node.below_normLv {n : Nat} {x : Node} (h : x.Below n) : x.normLv.Below n := by
  cases x <;> exact h

theorem internRaw_spec {s : Store} (hs : s.Inv) {x : Node} (hx : x.Below s.size) :
    (s.internRaw x).1.Inv ∧ Le s (s.internRaw x).1 ∧ (s.internRaw x).2 < (s.internRaw x).1.size ∧
      (s.internRaw x).1.tm (s.internRaw x).2 = x.denote s.v := by
  unfold internRaw
  dsimp only
  by_cases hlt : s.lookup x (hash x) < s.size
  · rw [if_pos hlt]
    have hj : s.nodes[s.lookup x (hash x)]? = some x := lookup_sound rfl hlt
    exact ⟨hs, Le.refl s, hlt, (hs.node _ x hj).2⟩
  · rw [if_neg hlt, lookup_miss rfl hlt]
    have hp := pushWithHash_spec hs hx (hash x)
    rw [pushWithHash_pushNode] at hp
    exact hp

theorem intern_spec {s : Store} (hs : s.Inv) {x : Node} (hx : x.Below s.size) :
    (s.intern x).1.Inv ∧ Le s (s.intern x).1 ∧ (s.intern x).2 < (s.intern x).1.size ∧
      (s.intern x).1.tm (s.intern x).2 = x.normLv.denote s.v :=
  internRaw_spec hs (Node.below_normLv hx)

theorem internRaw_node {s : Store} (x : Node) : (s.internRaw x).1.nodes[(s.internRaw x).2]? = some x := by
  unfold internRaw
  dsimp only
  by_cases hlt : s.lookup x (hash x) < s.size
  · rw [if_pos hlt]; exact lookup_sound rfl hlt
  · rw [if_neg hlt, lookup_miss rfl hlt]
    have := pushWithHash_pushNode s x (hash x)
    simp only [Prod.ext_iff] at this
    rw [← this.1, pushWithHash_eq]
    exact CArr.getElem?_push_size _ _

theorem intern_node {s : Store} (x : Node) : (s.intern x).1.nodes[(s.intern x).2]? = some x.normLv :=
  internRaw_node x.normLv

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
      rw [ite_eq_left (by omega), ite_eq_left (by omega), array_getElem?_shrink h]

theorem truncate_spec {s : Store} {m : Nat} (hs : s.Inv) (hm : m ≤ s.size) :
    (s.truncate m).Inv ∧ (s.truncate m).size = m ∧ ∀ i, i < m → (s.truncate m).tm i = s.tm i := by
  obtain ⟨nodes, r, lv, ids, bids⟩ := s
  let t : Store :=
    ⟨nodes.shrink m, r.shrink m, lv.shrink m, (dropIds nodes m ids bids).1, (dropIds nodes m ids bids).2⟩
  have ht_eq : ({ nodes, r, lv, ids, bids } : Store).truncate m = t := rfl
  rw [ht_eq]
  have hr : r.size = nodes.size := hs.r_size
  have hlv : lv.size = nodes.size := hs.lv_size
  simp only [size] at hm
  have hml : m ≤ nodes.toList.length := by rw [CArr.length_toList]; exact hm
  have hv_sz : t.v.size = m := by
    show (vFold (nodes.shrink m).toList).size = m
    rw [vFold_size, CArr.toList_shrink, List.length_take]; omega
  have tmE : ∀ i, i < m → t.tm i = Store.tm ⟨nodes, r, lv, ids, bids⟩ i := fun i hi => by
    show tmOf (vFold (nodes.shrink m).toList) i = tmOf (vFold nodes.toList) i
    simp only [tmOf, CArr.toList_shrink, vFold_take_getElem? nodes.toList hml hi]
  have tmN : ∀ i, m ≤ i → t.tm i = Store.tm ⟨nodes, r, lv, ids, bids⟩ nodes.size := fun i hi => by
    simp only [tm, tmOf, TArr.getElem?_eq_none (by omega : t.v.size ≤ i),
      TArr.getElem?_eq_none (by rw [v_size_eq]; exact Nat.le_refl _ : (Store.v ⟨nodes, r, lv, ids, bids⟩).size ≤ nodes.size)]
  have rgE : ∀ i, i < m → t.rng i = Store.rng ⟨nodes, r, lv, ids, bids⟩ i := fun i hi => by
    show (r.shrink m)[i]?.getD 0 = r[i]?.getD 0
    rw [NArr.getElem?_shrink r hi]
  have rgN : ∀ i, m ≤ i → t.rng i = Store.rng ⟨nodes, r, lv, ids, bids⟩ nodes.size := fun i hi => by
    show (r.shrink m)[i]?.getD 0 = r[nodes.size]?.getD 0
    rw [NArr.getElem?_eq_none (by rw [NArr.size_shrink]; omega : (r.shrink m).size ≤ i),
      NArr.getElem?_eq_none (by omega : r.size ≤ nodes.size)]
  have lvE : ∀ i, i < m → t.lvl i = Store.lvl ⟨nodes, r, lv, ids, bids⟩ i := fun i hi => by
    show (lv.shrink m)[i]?.getD 0 = lv[i]?.getD 0
    rw [NArr.getElem?_shrink lv hi]
  have lvN : ∀ i, m ≤ i → t.lvl i = Store.lvl ⟨nodes, r, lv, ids, bids⟩ nodes.size := fun i hi => by
    show (lv.shrink m)[i]?.getD 0 = lv[nodes.size]?.getD 0
    rw [NArr.getElem?_eq_none (by rw [NArr.size_shrink]; omega : (lv.shrink m).size ≤ i),
      NArr.getElem?_eq_none (by omega : lv.size ≤ nodes.size)]
  have nodeE : ∀ {i} {x : Node}, t.nodes[i]? = some x → i < m ∧ nodes[i]? = some x := fun {i x} hx => by
    have hi : i < m := by
      have := CArr.lt_size_of_getElem? hx; rw [CArr.size_shrink] at this; omega
    exact ⟨hi, by rw [← CArr.getElem?_shrink nodes hi]; exact hx⟩
  have rangeE : ∀ {i} {x : Node}, x.Below i → i ≤ m → x.range t.r = x.range r := fun {i x} hb hi => by
    have ht : t.r = r.shrink m := rfl
    cases x with
    | app f a | lam f a | pi f a =>
      obtain ⟨h1, h2⟩ := hb
      simp only [Node.range, ht, NArr.getElem?_shrink r (show f < m by omega),
        NArr.getElem?_shrink r (show a < m by omega)]
    | bvar _ | sort _ | const _ _ | fvar _ _ | lit _ => rfl
  have levelE : ∀ {i} {x : Node}, x.Below i → i ≤ m → x.level t.lv = x.level lv := fun {i x} hb hi => by
    have ht : t.lv = lv.shrink m := rfl
    cases x with
    | app f a | lam f a | pi f a =>
      obtain ⟨h1, h2⟩ := hb
      simp only [Node.level, ht, NArr.getElem?_shrink lv (show f < m by omega),
        NArr.getElem?_shrink lv (show a < m by omega)]
    | fvar l a =>
      simp only [Node.level, ht, NArr.getElem?_shrink lv (show a < m by simp only [Node.Below] at hb; omega)]
    | bvar _ | sort _ | const _ _ | lit _ => rfl
  refine ⟨⟨v_size_eq t, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, tmE⟩
  · show (r.shrink m).size = (nodes.shrink m).size; rw [NArr.size_shrink, CArr.size_shrink]; omega
  · show (lv.shrink m).size = (nodes.shrink m).size; rw [NArr.size_shrink, CArr.size_shrink]; omega
  · intro i x hx
    have hi : i < m := by
      have := CArr.lt_size_of_getElem? hx; rw [CArr.size_shrink] at this; omega
    rw [CArr.getElem?_shrink nodes hi] at hx
    have ⟨hb, ht⟩ := hs.node i x hx
    refine ⟨hb, ?_⟩
    rw [tmE i hi]
    refine ht.trans ?_
    cases x with
    | app a b | lam a b | pi a b =>
      simp only [Node.Below] at hb
      simp only [Node.denote]
      have ea : tmOf t.v a = tmOf (vFold nodes.toList) a := tmE a (by omega)
      have eb : tmOf t.v b = tmOf (vFold nodes.toList) b := tmE b (by omega)
      simp only [ea, eb]; rfl
    | bvar _ | sort _ | const _ _ | fvar _ _ | lit _ => rfl
  · intro i x hx
    have ⟨hi, hx'⟩ := nodeE hx
    rw [rgE i hi, rangeE (hs.node i x hx').1 (Nat.le_of_lt hi)]; exact hs.r_eq i x hx'
  · intro i x hx
    have ⟨hi, hx'⟩ := nodeE hx
    rw [lvE i hi, levelE (hs.node i x hx').1 (Nat.le_of_lt hi)]; exact hs.lv_eq i x hx'
  · intro i L k hL
    rcases Nat.lt_or_ge i m with h | h
    · rw [lvE i h] at hL; rw [tmE i h, rgE i h]; exact hs.closed i L k hL
    · rw [lvN i h] at hL; rw [tmN i h, rgN i h]; exact hs.closed nodes.size L k hL
  · show (nodes.shrink m).size = m; rw [CArr.size_shrink]; omega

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
  | fvar l a =>
    simp only [Node.mapIdsM?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a', ha, rfl⟩ := hx
    exact ⟨(hf a a' ha).1, rfl⟩
  | bvar _ | sort _ | const _ _ | lit _ =>
    simp only [Node.mapIdsM?, Option.some.injEq] at hx
    subst hx; exact ⟨trivial, rfl⟩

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
  simp only [Functor.map, Option.map_eq_some_iff] at hrs
  obtain ⟨l', hl', rfl⟩ := hrs
  have ⟨hlen, hel⟩ := list_mapM_some hl'
  refine ⟨hR.inv, hR.size, hR.pre, by simp only [List.size_toArray, hlen, Array.length_toList], ?_⟩
  intro j hj hj'
  have := hR.image_ok _ _ (hel j (by simpa using hj) (by simpa using hj'))
  simpa using this

end Store
end Sgcheck.U
