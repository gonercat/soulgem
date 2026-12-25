module

public import Soulgem.Theory.Native.NatRun
public import Soulgem.Theory.Native.DutySound
public import Soulgem.Checker.Numbers.LitSteps
public import Soulgem.Checker.File.StartAll

/-! What the columns and counters of native operations and literals say of the file, and why it is so. -/

@[expose] public section

namespace Soulgem.R

open Lean (Name)
open Soulgem.Tree

variable {Φ : Table} {B : Blocks Φ} {C : Fixed Φ} {m m' : Mem} {nm pn : Nat → Name}

def opNames : List Name := [`Nat.add, `Nat.sub, `Nat.land, `Nat.lor, `Nat.xor, `Nat.mul, `Nat.div, `Nat.mod, `Nat.pow, `Nat.shiftLeft, `Nat.shiftRight,
  `Nat.gcd, `Nat.beq, `Nat.ble]

theorem computes (h : ∀ a r, NativeStep a r → Red B a r) : ∀ o (ho : o < opNames.length), Computes B opNames[o] o := by
  intro o ho w x y
  have op := fun c f (hc : (c, f) ∈ natOps) => (h _ _ (.op hc x y)).at w
  match o, ho with
  | 0, _ => exact op `Nat.add (· + ·) (by simp [natOps])
  | 1, _ => exact op `Nat.sub (· - ·) (by simp [natOps])
  | 2, _ => exact op `Nat.land Nat.land (by simp [natOps])
  | 3, _ => exact op `Nat.lor Nat.lor (by simp [natOps])
  | 4, _ => exact op `Nat.xor Nat.xor (by simp [natOps])
  | 5, _ => exact op `Nat.mul (· * ·) (by simp [natOps])
  | 6, _ => exact op `Nat.div (· / ·) (by simp [natOps])
  | 7, _ => exact op `Nat.mod (· % ·) (by simp [natOps])
  | 8, _ => exact op `Nat.pow (· ^ ·) (by simp [natOps])
  | 9, _ => exact op `Nat.shiftLeft Nat.shiftLeft (by simp [natOps])
  | 10, _ => exact op `Nat.shiftRight Nat.shiftRight (by simp [natOps])
  | 11, _ => exact op `Nat.gcd Nat.gcd (by simp [natOps])
  | 12, _ =>
    have := (h _ _ (.pred (c := `Nat.beq) (f := Nat.beq) (by simp [natPreds]) x y)).at w
    rwa [show natres 12 x y = boolTree (Nat.beq x y) by
      unfold natres boolTree
      by_cases e : x = y
      · subst e; simp
      · simp [e]]
  | 13, _ =>
    have := (h _ _ (.pred (c := `Nat.ble) (f := Nat.ble) (by simp [natPreds]) x y)).at w
    rwa [show natres 13 x y = boolTree (Nat.ble x y) by
      unfold natres boolTree
      by_cases e : x ≤ y
      · simp [Nat.ble_eq.mpr e]; omega
      · simp [e, show ¬ x = y by omega, show ¬ x < y by omega]]

def natUses : List Name := [`Nat.zero, `Nat.succ]
def byteUses : List Name := natUses ++ [`ByteArray.mk, `Array.mk, `List.nil, `List.cons, `UInt8, `UInt8.ofNat]
def strUses : List Name := byteUses ++ [`String.ofByteArray, `ByteArray.IsValidUTF8.intro, `Eq.refl, `ByteArray, `Char, `Char.ofNat]

def litUses : Nat → List Name
  | 0 => natUses
  | 1 => strUses
  | _ => byteUses

theorem natTree_names (n : Nat) : ∀ a ∈ (natTree n).names, a ∈ natUses := by
  induction n with
  | zero => simp [natTree, Tree.names, natUses]
  | succ n ih => intro a ha; simp only [natTree, Tree.names, Set.mem_union, Set.mem_singleton_iff] at ha; rcases ha with rfl | ha; exacts [by simp [natUses], ih a ha]

theorem list_names {A : Tree} {l : List Tree} {S : List Name} (hA : ∀ a ∈ A.names, a ∈ S) (hl : ∀ t ∈ l, ∀ a ∈ t.names, a ∈ S) (h1 : `List.nil ∈ S) (h2 : `List.cons ∈ S) :
    ∀ a ∈ (Tree.list A l).names, a ∈ S := by
  induction l with
  | nil => intro a ha; simp only [Tree.list, Tree.names, Set.mem_union, Set.mem_singleton_iff] at ha; rcases ha with rfl | ha; exacts [h1, hA a ha]
  | cons t l ih =>
    intro a ha
    simp only [Tree.list, Tree.names, Set.mem_union, Set.mem_singleton_iff] at ha
    rcases ha with ((rfl | ha) | ha) | ha
    exacts [h2, hA a ha, hl t (.head _) a ha, ih (fun t h => hl t (.tail _ h)) a ha]

theorem bytes_names (bs : List UInt8) : ∀ a ∈ (Tree.bytesTree bs).names, a ∈ byteUses := by
  intro a ha
  simp only [Tree.bytesTree, Tree.names, Set.mem_union, Set.mem_singleton_iff] at ha
  rcases ha with rfl | (rfl | rfl) | ha
  · simp [byteUses]
  · simp [byteUses]
  · simp [byteUses]
  · refine list_names (S := byteUses) (by simp [Tree.names, byteUses]) (fun t ht a ha => ?_) (by simp [byteUses]) (by simp [byteUses]) a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ht
    simp only [Tree.names, Set.mem_union, Set.mem_singleton_iff] at ha
    rcases ha with rfl | ha
    exacts [by simp [byteUses], List.mem_append_left _ (natTree_names _ a ha)]

theorem expand_names (l : Literal) : ∀ a ∈ (Φ.expand l).names, a ∈ litUses l.kind := by
  cases l with
  | nat n => exact natTree_names n
  | bytes bs => exact bytes_names bs
  | str s =>
    have hb : ∀ bs, ∀ a ∈ (Tree.bytesTree bs).names, a ∈ strUses := fun bs a ha => List.mem_append_left _ (bytes_names bs a ha)
    intro a ha
    show a ∈ strUses
    simp only [Table.expand, Tree.strTree, Tree.names, Set.mem_union, Set.mem_singleton_iff] at ha
    rcases ha with (rfl | ha) | ((rfl | ha) | ha) | (rfl | rfl) | ha
    · simp [strUses]
    · exact hb _ a ha
    · simp [strUses]
    · exact hb _ a ha
    · refine list_names (S := strUses) (by simp [Tree.names, strUses]) (fun t ht a ha => ?_) (by simp [strUses, byteUses]) (by simp [strUses, byteUses]) a ha
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp ht
      simp only [Tree.names, Set.mem_union, Set.mem_singleton_iff] at ha
      rcases ha with rfl | ha
      exacts [by simp [strUses], List.mem_append_left _ (List.mem_append_left _ (natTree_names _ a ha))]
    · simp [strUses]
    · simp [strUses]
    · exact hb _ a ha

theorem Typed.litTyped {l : Literal} {A : Tree} (h : Typed B (.lit l) A) : LitTyped B l := fun w hs => w.typed_of_hasType (h.2 w hs)

def LitClaim (C : Fixed Φ) (m : Mem) (k : Nat) : Prop := litRow m k % 2 ^ 31 ≠ 0 → (∀ a ∈ litUses k, Φ.home a ∈ Φ.safe ∧
  C.rank (Φ.home a) < litRow m k % 2 ^ 31 ∧ (C.out (Φ.home a) = true → 2 ^ 31 ≤ litRow m k)) ∧ ∀ l : Literal, l.kind = k → LitTyped C.B l

def Single (m : Mem) : Prop := Levels.Made m 1 ∧ rd m .li 1 = 1 ∧ Levels.lev m (rd m .li 2) = .zero

def One (m : Mem) : Prop := ∀ i < 9, litLevel i = true → rd m .gl (70 + i) ≠ 0 → Single m

structure Claims (C : Fixed Φ) (m : Mem) : Prop where
  op : ∀ a ≤ lastName m, ∀ o, rd m .na a = o + 1 → o < 14 → Computes C.B (nameOf m a) o
  fixed : ∀ i (h : i < 4), rd m .gl (60 + i) ≠ 0 → rd m .gl (60 + i) ≤ lastName m ∧ nameOf m (rd m .gl (60 + i)) = fixedNames[i]
  lit : ∀ k < 3, LitClaim C m k
  names : ∀ i < 9, rd m .gl (70 + i) ≠ 0 → LitLaw C.B ∧ rd m .gl (70 + i) ≤ lastName m ∧ nameOf m (rd m .gl (70 + i)) = litName i ∧ rd m .gl 79 = 1

theorem Claims.move (h : Claims C m) (c : ∀ c ∈ ([.na, .nm, .nb] : List Col), ∀ i, rd m' c i = rd m c i) (g : ∀ i ∈ 144 :: claimGls, rd m' .gl i = rd m .gl i) : Claims C m' := by
  have n : ∀ i, nameOf m' i = nameOf m i := sameName (c .nm (by decide)) (c .nb (by decide))
  have l : lastName m' = lastName m := g 144 (by decide)
  have g6 : ∀ i < 4, rd m' .gl (60 + i) = rd m .gl (60 + i) := fun i hi => g _ ((by decide : ∀ i < 4, 60 + i ∈ 144 :: claimGls) i hi)
  have g7 : ∀ i < 10, rd m' .gl (70 + i) = rd m .gl (70 + i) := fun i hi => g _ ((by decide : ∀ i < 10, 70 + i ∈ 144 :: claimGls) i hi)
  refine ⟨fun a ha o hv ho => ?_, fun i hi h0 => ?_, fun k hk => ?_, fun i hi h0 => ?_⟩
  · rw [n]; exact h.op a (l ▸ ha) o (c .na (by decide) a ▸ hv) ho
  · rw [g6 i hi] at h0 ⊢; rw [n, l]; exact h.fixed i hi h0
  · have := h.lit k hk
    unfold LitClaim litRow at *
    rw [g _ ((by decide : ∀ k < 3, 100 + k ∈ 144 :: claimGls) k hk)]; exact this
  · rw [g7 i (by omega)] at h0 ⊢; rw [n, l, show rd m' .gl 79 = _ from g7 9 (by decide)]; exact h.names i hi h0

theorem One.move (h : One m) (c : ∀ c ∈ ([.li, .lx, .ln] : List Col), ∀ i, rd m' c i = rd m c i) (g : ∀ i ∈ claimGls, rd m' .gl i = rd m .gl i) : One m' := by
  intro i hi e h0
  rw [g _ ((by decide : ∀ i < 9, 70 + i ∈ claimGls) i hi)] at h0
  obtain ⟨a, b, z⟩ := h i hi e h0
  refine ⟨a.imp_right fun ⟨i, e⟩ => ⟨i, (c .lx (by decide) i).trans e⟩, (c .li (by decide) 1).trans b, ?_⟩
  rw [c .li (by decide), Levels.lev_eq fun i _ => c .ln (by decide) i]; exact z

section
variable (h : Claims C m) (R : Rest C m) (hn : Numbered m nm) (hl : lastName m < 2 ^ 32)
include h R hn hl

theorem Claims.native : Native C.B m (startGhost nm pn m) where
  op a c o ha hv ho := by
    obtain ⟨h1, rfl⟩ := name_some.mp ha
    rw [hn.name a h1]; exact h.op a h1 o hv ho
  names i hi h0 := by
    obtain ⟨h1, h2⟩ := h.fixed i hi h0
    refine ⟨by omega, Levels.cons_some.mpr ⟨.inl rfl, (name_some (pn := pn)).mpr ⟨h1, (hn.name _ h1).trans h2⟩, ?_⟩⟩
    rw [Levels.entry, R.lists.nil]; rfl

theorem Claims.litNames (o : One m) : ∀ i < 9, rd m .gl (70 + i) ≠ 0 → LitLaw C.B ∧ rd m .gl (70 + i) < 2 ^ 32 ∧ rd m .gl 79 < 2 ^ 32 ∧
    (startGhost nm pn m).con (rd m .gl (70 + i)) (if litLevel i then rd m .gl 79 else 0) = some (litName i, if litLevel i then [.zero] else []) := by
  intro i hi h0
  obtain ⟨h1, h2, h3, h4⟩ := h.names i hi h0
  refine ⟨h1, by omega, by omega, Levels.cons_some.mpr ⟨?_, (name_some (pn := pn)).mpr ⟨h2, (hn.name _ h2).trans h3⟩, ?_⟩⟩
  · split
    · next e => rw [h4]; exact (o i hi e h0).1
    · exact .inl rfl
  · split
    · next e =>
      obtain ⟨-, s1, s2⟩ := o i hi e h0
      rw [h4]; unfold Levels.entry
      show (List.range (rd m .li 1)).map (fun j => (Levels.lev m (rd m .li (1 + (j + 1)))).raw pn) = _
      rw [s1]
      show [(Levels.lev m (rd m .li 2)).raw pn] = _
      rw [s2]; rfl
    · rw [Levels.entry, R.lists.nil]; rfl

end

theorem kind_lt (l : Literal) : l.kind < 3 := by cases l <;> simp [Literal.kind]

theorem Claims.lits (h : Claims C m) (l : Literal) (h0 : litRow m l.kind % 2 ^ 31 ≠ 0) : ∀ a ∈ (Φ.expand l).names, Φ.home a ∈ Φ.safe ∧
    C.rank (Φ.home a) < litRow m l.kind % 2 ^ 31 ∧ (C.out (Φ.home a) = true → 2 ^ 31 ≤ litRow m l.kind) :=
  fun a ha => (h.lit _ (kind_lt l) h0).1 a (expand_names l a ha)

theorem Claims.litTyped (h : Claims C m) (l : Literal) (h0 : litRow m l.kind % 2 ^ 31 ≠ 0) : LitTyped C.B l := (h.lit _ (kind_lt l) h0).2 l rfl

theorem One.of {name : Nat → Option Name} (h : ∀ i < 9, rd m .gl (70 + i) ≠ 0 → rd m .gl 79 = 1 ∧
    Levels.cons pn m name (rd m .gl (70 + i)) (if litLevel i then rd m .gl 79 else 0) = some (litName i, if litLevel i then [.zero] else [])) : One m := by
  intro i hi e h0
  obtain ⟨h1, h2⟩ := h i hi h0
  rw [e, ite_eq_left rfl, ite_eq_left rfl, h1] at h2
  obtain ⟨m1, -, e1⟩ := Levels.cons_some.mp h2
  unfold Levels.entry at e1
  have l := congrArg List.length e1
  have l : rd m .li 1 = 1 := by simpa using l
  refine ⟨m1, l, ?_⟩
  have e1 : (List.range (rd m .li 1)).map (fun j => (Levels.lev m (rd m .li (1 + (j + 1)))).raw pn) = [.zero] := e1
  rw [l] at e1
  have e1 : (Levels.lev m (rd m .li 2)).raw pn = .zero := (List.cons.inj e1).1
  cases h : Levels.lev m (rd m .li 2) <;> rw [h] at e1 <;> first | rfl | cases e1

end Soulgem.R
