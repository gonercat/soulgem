module
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude

@[expose] public section

/-! # A first-order finite map -/
namespace Soulgem.SpecK.NatOps

inductive FMap.T (α β : Type) where
  | emp
  | leaf (l : List (α × β))
  | node (l r : FMap.T α β)

structure FMap (α β : Type) where
  t : FMap.T α β := .emp

namespace FMap
variable {α β : Type} [DecidableEq α] [Hashable α]

/-- Trie depth: 2^16 leaves. -/
def depth : Nat := 16

def bit (h : UInt64) (d : Nat) : Bool := (h >>> d.toUInt64) &&& 1 == 1

def getL : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: t, k => if a = k then some b else getL t k

/-- Lookup at remaining depth `d`: a leaf answers at any depth; a node at depth 0 holds nothing. -/
def getT (h : UInt64) (k : α) : Nat → T α β → Option β
  | _, .emp => none
  | _, .leaf l => getL l k
  | 0, .node _ _ => none
  | d + 1, .node l r => if bit h d then getT h k d r else getT h k d l

def insT (h : UInt64) (k : α) (v : β) : Nat → T α β → T α β
  | 0, .leaf l => .leaf ((k, v) :: l)
  | 0, _ => .leaf [(k, v)]
  | _ + 1, .leaf l => .leaf ((k, v) :: l)
  | d + 1, .emp => if bit h d then .node .emp (insT h k v d .emp) else .node (insT h k v d .emp) .emp
  | d + 1, .node l r => if bit h d then .node l (insT h k v d r) else .node (insT h k v d l) r

def get? (m : FMap α β) (k : α) : Option β := getT (hash k) k depth m.t

def insert (m : FMap α β) (k : α) (v : β) : FMap α β := ⟨insT (hash k) k v depth m.t⟩

instance : GetElem? (FMap α β) α β (fun m k => (m.get? k).isSome) where
  getElem m k h := (m.get? k).get h
  getElem? m k := m.get? k

omit [Hashable α] in
theorem getT_emp (h : UInt64) (k : α) : ∀ d, getT h k d (.emp : T α β) = none
  | 0 | _ + 1 => rfl

theorem getT_insT (k c : α) (v : β) : ∀ (d : Nat) (t : T α β),
    getT (hash c) c d (insT (hash k) k v d t) = if k = c then some v else getT (hash c) c d t
  | 0, .emp | 0, .node _ _ => by simp [insT, getT, getL]
  | 0, .leaf _ | _ + 1, .leaf _ => by simp [insT, getT, getL]
  | d + 1, .emp => by
    by_cases hk : bit (hash k) d <;> by_cases hc : bit (hash c) d <;>
      simp only [insT, getT, hk, hc, ↓reduceIte, Bool.false_eq_true, getT_insT k c v d, getT_emp] <;>
      (try split) <;> (try rfl) <;> (rename_i he; subst he; simp_all)
  | d + 1, .node l r => by
    by_cases hk : bit (hash k) d <;> by_cases hc : bit (hash c) d <;>
      simp only [insT, getT, hk, hc, ↓reduceIte, Bool.false_eq_true, getT_insT k c v d] <;>
      (try split) <;> (try rfl) <;> (rename_i he; subst he; simp_all)

theorem getElem?_insert (m : FMap α β) (k c : α) (v : β) :
    (m.insert k v)[c]? = if k = c then some v else m[c]? :=
  getT_insT k c v depth m.t

@[simp] theorem getElem?_empty (k : α) : ({} : FMap α β)[k]? = none := getT_emp _ _ _

end FMap

structure CMap (α β : Type) where
  t : FMap.T α β := .emp
  size : Nat := 0

namespace CMap
variable {α β : Type} [BEq α] [Hashable α]

def getL : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: t, k => if a == k then some b else getL t k

def hashN (k : α) : Nat := (hash k).toUInt16.toNat

theorem _root_.Soulgem.SpecK.NatOps.FMap.depth_le_hashN_bits : FMap.depth ≤ 16 := by decide

def bit (h d : Nat) : Bool := Nat.beq ((h >>> d) % 2) 1

theorem bit_toNat_toUInt16 (h : UInt64) (d : Nat) (hd : d < 16) :
    bit h.toUInt16.toNat d = FMap.bit h d := by
  have hk : d.toUInt64.toNat % 64 = d := by
    rw [Nat.toUInt64_eq]; simp; omega
  have key : (h.toNat % 2 ^ 16) >>> d % 2 = 1 ↔ h.toNat >>> d % 2 = 1 := by
    have t := Nat.testBit_mod_two_pow h.toNat 16 d
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at t
    simp only [Nat.shiftRight_eq_div_pow]
    simpa [hd] using t
  apply Bool.eq_iff_iff.mpr
  unfold bit FMap.bit
  rw [Nat.beq_eq, UInt64.toNat_toUInt16, key, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    UInt64.toNat_shiftRight, UInt64.toNat_one, hk, Nat.and_one_is_mod]

def getT (h : Nat) (k : α) : Nat → FMap.T α β → Option β
  | _, .emp => none
  | _, .leaf l => getL l k
  | 0, .node _ _ => none
  | d + 1, .node l r => if bit h d then getT h k d r else getT h k d l

def insT (h : Nat) (k : α) (v : β) : Nat → FMap.T α β → FMap.T α β
  | 0, .leaf l => .leaf ((k, v) :: l)
  | 0, _ => .leaf [(k, v)]
  | _ + 1, .leaf l => .leaf ((k, v) :: l)
  | d + 1, .emp => if bit h d then .node .emp (insT h k v d .emp) else .node (insT h k v d .emp) .emp
  | d + 1, .node l r => if bit h d then .node l (insT h k v d r) else .node (insT h k v d l) r

def get? (m : CMap α β) (k : α) : Option β := getT (hashN k) k FMap.depth m.t

def contains (m : CMap α β) (k : α) : Bool := (m.get? k).isSome

def insert (m : CMap α β) (k : α) (v : β) : CMap α β :=
  let s := if m.contains k then m.size else m.size + 1
  ⟨insT (hashN k) k v FMap.depth m.t, s⟩

instance : GetElem? (CMap α β) α β (fun m k => (m.get? k).isSome) where
  getElem m k h := (m.get? k).get h
  getElem? m k := m.get? k

/-- Every entry, newest first within a leaf (Gen's diagnostics; no proof reads it). -/
def foldT {γ : Type} (f : γ → α → β → γ) : γ → FMap.T α β → γ
  | a, .emp => a
  | a, .leaf l => l.foldl (fun a (k, v) => f a k v) a
  | a, .node l r => foldT f (foldT f a l) r

def fold {γ : Type} (f : γ → α → β → γ) (init : γ) (m : CMap α β) : γ := foldT f init m.t

def forM {m : Type → Type} [Monad m] (t : CMap α β) (f : α → β → m PUnit) : m PUnit :=
  t.fold (fun acc k v => acc *> f k v) (pure ⟨⟩)

omit [Hashable α] in
theorem getT_emp (h : Nat) (k : α) : ∀ d, getT h k d (.emp : FMap.T α β) = none
  | 0 | _ + 1 => rfl

theorem getT_insT [LawfulHashable α] (k c : α) (v : β) : ∀ (d : Nat) (t : FMap.T α β),
    getT (hashN c) c d (insT (hashN k) k v d t) = if (k == c) = true then some v else getT (hashN c) c d t
  | 0, .emp | 0, .node _ _ => by simp [insT, getT, getL]
  | 0, .leaf _ | _ + 1, .leaf _ => by simp [insT, getT, getL]
  | d + 1, .emp => by
    have ih := getT_insT k c v d .emp
    by_cases hkc : (k == c) = true
    · have hh : hashN k = hashN c := by unfold hashN; rw [LawfulHashable.hash_eq k c hkc]
      rw [hh] at ih ⊢
      by_cases hc : bit (hashN c) d <;> simp_all [insT, getT]
    · by_cases hk : bit (hashN k) d <;> by_cases hc : bit (hashN c) d <;>
        simp_all [insT, getT, getT_emp]
  | d + 1, .node l r => by
    have ihl := getT_insT k c v d l
    have ihr := getT_insT k c v d r
    by_cases hkc : (k == c) = true
    · have hh : hashN k = hashN c := by unfold hashN; rw [LawfulHashable.hash_eq k c hkc]
      rw [hh] at ihl ihr ⊢
      by_cases hc : bit (hashN c) d <;> simp_all [insT, getT]
    · by_cases hk : bit (hashN k) d <;> by_cases hc : bit (hashN c) d <;>
        simp_all [insT, getT]

theorem getElem?_insert [LawfulHashable α] (m : CMap α β) (k c : α) (v : β) :
    (m.insert k v)[c]? = if (k == c) = true then some v else m[c]? :=
  getT_insT k c v FMap.depth m.t

@[simp] theorem getElem?_empty (k : α) : ({} : CMap α β)[k]? = none := getT_emp _ _ _

theorem contains_insert [LawfulHashable α] (m : CMap α β) (k c : α) (v : β) :
    (m.insert k v).contains c = ((k == c) || m.contains c) := by
  show ((m.insert k v)[c]?).isSome = _
  rw [getElem?_insert]; by_cases h : (k == c) = true <;> simp [h, contains, GetElem?.getElem?] <;> rfl

@[simp] theorem contains_empty (k : α) : ({} : CMap α β).contains k = false := by
  show (({} : CMap α β)[k]?).isSome = false; rw [getElem?_empty]; rfl

theorem size_insert_le (m : CMap α β) (k : α) (v : β) : (m.insert k v).size ≤ m.size + 1 := by
  show (if m.contains k then m.size else m.size + 1) ≤ m.size + 1
  split <;> omega

/-! `Std.HashMap`'s membership and size lemmas under the same statements. -/

instance : Membership α (CMap α β) := ⟨fun m k => m.contains k = true⟩

instance (m : CMap α β) (k : α) : Decidable (k ∈ m) := inferInstanceAs (Decidable (m.contains k = true))

theorem mem_iff_isSome_getElem? {m : CMap α β} {k : α} : k ∈ m ↔ m[k]?.isSome = true := Iff.rfl

@[simp] theorem size_empty : ({} : CMap α β).size = 0 := by
  let _ := ‹BEq α›; let _ := ‹Hashable α›; rfl

theorem size_insert (m : CMap α β) (k : α) (v : β) :
    (m.insert k v).size = if k ∈ m then m.size else m.size + 1 := by
  show (if m.contains k then m.size else m.size + 1) = _
  by_cases h : m.contains k = true
  · rw [ite_eq_left h, ite_eq_left (show k ∈ m from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ k ∈ m from h)]

end CMap
end Soulgem.SpecK.NatOps
