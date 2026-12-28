module

public import Soulgem.Judge.Cert
public import Soulgem.Theory.Native.NativeStep
public import Soulgem.Theory.Native.LitOps
public import Soulgem.Checker.Evaluate.Spine
public import Soulgem.Theory.Typing.Close

/-! The steps and the types of literals, from values of the file's own definitions. -/

@[expose] public section

namespace Soulgem

open Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {S : Set Name}

theorem Cv.red_self (hB : B.Facts) {a b : Tree} (h : Cv B (a.consts Φ) [] a b) (hb : b.atoms = ∅) : Red B a b :=
  h.red hb (fun _ h => h) fun w hw => hB.declared w b hb (World.right (h w ⟨hw, by simp⟩))

theorem NTy.typed_self (hB : B.Facts) {a A : Tree} (h : NTy B (a.consts Φ) [] a A) (hA : A.atoms = ∅) : Always B a A :=
  ⟨⟨by simp [hA], fun w hw => hB.declared w A hA (.inr (Judge.Lawful.regular (h w ⟨hw, by simp⟩)))⟩, fun w hw => h w ⟨hw.1, by simp⟩⟩

theorem red_app {f g a b : Tree} (h1 : Red B f g) (h2 : Red B a b) : Red B (.app f a) (.app g b) :=
  ⟨supp_app h1.1 h2.1, fun w => (h1.2 w).app (h2.2 w)⟩

theorem Cv.widen {S' : Set Name} {Ts : List Tree} {a b : Tree} (h : Cv B S Ts a b) (hs : S ⊆ S') :
    Cv B S' Ts a b := fun w hw => h w ⟨fun c hc => hw.1 c (hs hc), hw.2⟩

abbrev sizeOfBytes (t : Tree) : Tree := .app (.const `ByteArray.size []) t
abbrev bytesLit (bs : List UInt8) : Tree := .lit (.bytes bs)

abbrev dataOf (l : Tree) : Tree := app₂ (.const `Array.mk [.zero]) u8 l

/-- What the file provides for the names of literals, in worlds with them. -/
structure NameCerts (B : Judge Φ) : Prop where
  lit : ∀ l, NTy B ((Tree.lit l).consts Φ) [] (Φ.expand l) (litType l)
  size : ∀ bs, Cv B ((sizeOfBytes (bytesLit bs)).consts Φ) [] (sizeOfBytes (Φ.expand (.bytes bs)))
    (num bs.length)
  get : ∀ bs i, Cv B ((op₂ `ByteArray.getAsNat! (bytesLit bs) (num i)).consts Φ) []
    (op₂ `ByteArray.getAsNat! (Φ.expand (.bytes bs)) (num i)) (num (bs.getD i 0).toNat)
  data : ∀ bs, Cv B ((Tree.lit (.bytes bs)).consts Φ) [] (.proj `ByteArray 0 (bytesTree bs)) (dataOf (Tree.list u8 (bs.map Tree.byte)))
  bytes : ∀ s, Cv B ((Tree.lit (.str s)).consts Φ) [] (.proj `String 0 (strTree s.toList)) (bytesTree (utf8Of s.toList))

theorem ByteArray.toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r h ih =>
    have h : i < bs.data.toList.length := h
    rw [ih, List.drop_eq_getElem_cons h]
    have : bs.get! i = bs.data.toList[i] :=
      (getElem!_pos bs.data i h).trans (Array.getElem_toList h).symm
    simp [this]
  | case2 i r h =>
    have h : bs.data.toList.length ≤ i := Nat.not_lt.mp h
    simp [List.drop_eq_nil_of_le h]

theorem utf8_bytes (s : String) : s.toUTF8.toList = utf8Of s.toList := by
  have h : s.toUTF8 = s.toList.utf8Encode := String.utf8Encode_toList.symm
  rw [ByteArray.toList, ByteArray.toList_loop, h, List.utf8Encode_eq_toByteArray]
  simp

theorem Num₂.red (hB : B.Facts) {c : Name} {f : Nat → Nat → Nat} (h : Num₂ B {Φ.home c} (.const c []) f) (m n : Nat) :
    Red B (app₂ (.const c []) (num m) (num n)) (num (f m n)) :=
  ((h m n).widen (by simp [Tree.consts])).red_self hB rfl

theorem Bool₂.red (hB : B.Facts) {c : Name} {f : Nat → Nat → Bool} (h : Bool₂ B {Φ.home c} (.const c []) f) (m n : Nat) :
    Red B (app₂ (.const c []) (num m) (num n)) (boolTree (f m n)) := by
  have this := (h m n).widen (S' := (app₂ (.const c []) (num m) (num n)).consts Φ) (by simp [Tree.consts])
  have e : boolTree (f m n) = bl (f m n) := by cases f m n <;> rfl
  exact e ▸ this.red_self hB (by cases f m n <;> rfl)

namespace NameCerts

variable (h : NameCerts B) (hB : B.Facts)
include h hB

theorem lit_typed (l : Literal) : Always B (.lit l) (litType l) :=
  (lit_value hB.lit (h.lit l)).1.typed_self hB (by cases l <;> rfl)

theorem lit_eq (l : Literal) (hs : (Tree.lit l).consts Φ ⊆ S) : Cv B S [] (.lit l) (Φ.expand l) :=
  (lit_value hB.lit (h.lit l)).2.widen hs

theorem litTyped (l : Literal) : LitTyped B l := fun w hs => ⟨_, (h.lit_typed hB l).2 w hs⟩

omit h in
theorem fold_red (l : Literal) : Red B (Φ.expand l) (.lit l) :=
  ⟨.of_sub (Set.subset_of_eq (lit_consts Φ l (Φ.plain_expand l).2.1)) (by simp [Tree.atoms]), fun w _ h => Judge.Lawful.symm (hB.lit w l (.inr h))⟩

omit h in
theorem bytes_red : ∀ bs : List UInt8, Red B (Tree.list u8 (bs.map Tree.byte))
    (bs.foldr (init := Tree.nil u8) fun b r =>
      Tree.cons u8 (.app (.const `UInt8.ofNat []) (.lit (.nat b.toNat))) r)
  | [] => .refl _
  | b :: bs => red_app (red_app (.refl _) (red_app (.refl _) (fold_red hB (.nat b.toNat))))
      (bytes_red bs)

theorem size_red (bs : List UInt8) : Red B (sizeOfBytes (bytesLit bs)) (.lit (.nat bs.length)) :=
  Cv.red_self hB (Cv.symm ((h.size bs).symm.rw (.app (.refl _)
    (.of (h.lit_eq hB (.bytes bs) (by simp [Tree.consts, Set.subset_union_right])).symm)))) rfl

theorem get_red (bs : List UInt8) (i : Nat) :
    Red B (app₂ (.const `ByteArray.getAsNat! []) (bytesLit bs) (num i)) (.lit (.nat (bs.getD i 0).toNat)) :=
  Cv.red_self hB (Cv.symm ((h.get bs i).symm.rw (.app (.app (.refl _)
    (.of (h.lit_eq hB (.bytes bs) (Set.subset_union_right.trans Set.subset_union_left)).symm)) (.refl _)))) rfl

theorem str_red (s : String) : Red B (.proj `String 0 (.lit (.str s))) (.lit (.bytes s.toUTF8.toList)) := by
  have e : Φ.expand (.bytes s.toUTF8.toList) = bytesTree (utf8Of s.toList) := by rw [utf8_bytes]; rfl
  have h1 := (h.bytes s).widen (S' := (Tree.proj `String 0 (.lit (.str s))).consts Φ) Set.subset_union_right
  have h2 := h1.symm.rw (.proj `String 0 (.of (h.lit_eq hB (.str s) Set.subset_union_right).symm))
  have h3 : Cv B ((Tree.proj `String 0 (.lit (.str s))).consts Φ) [] (.lit (.bytes s.toUTF8.toList)) (bytesTree (utf8Of s.toList)) := fun w hw =>
    e ▸ h.lit_eq hB _ subset_rfl w ⟨by
      rw [lit_consts Φ _ (Φ.plain_expand _).2.1]
      exact hB.declared w _ (Φ.plain_expand _).2.2 (e ▸ World.right (h1 w hw)), by simp⟩
  exact Cv.red_self hB (h2.symm.rw (.of h3.symm)) rfl

theorem data_red (bs : List UInt8) : Red B (.proj `ByteArray 0 (.lit (.bytes bs))) (byteData bs) := by
  have h1 := (h.data bs).widen (S' := (Tree.proj `ByteArray 0 (.lit (.bytes bs))).consts Φ) Set.subset_union_right
  have h2 := h1.symm.rw (.proj `ByteArray 0 (.of (h.lit_eq hB (.bytes bs) Set.subset_union_right).symm))
  refine (h2.symm.red_self hB ?_).trans (red_app (.refl _) (bytes_red hB bs))
  have : (bytesTree bs).atoms = ∅ := (Φ.plain_expand (.bytes bs)).2.2
  simpa [bytesTree, Tree.atoms] using this

end NameCerts

end Soulgem
