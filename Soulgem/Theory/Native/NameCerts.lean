module

public import Soulgem.Theory.Typing.Cert
public import Soulgem.Theory.Native.NativeStep
public import Soulgem.Theory.Native.LitOps
public import Soulgem.Theory.Typing.Close

/-! The native steps and the types of literals, from values of the file's own definitions. -/

@[expose] public section

namespace Soulgem

open Metalean Tree

variable {Φ : Table} {B : Blocks Φ} {S : Set Name}

theorem World.tr_sort {w : World B} {l : RawLevel} {S} (h : w.tr (.sort l) = some S) :
    S = .sort (l.eval w.lv) := by
  simp only [World.tr, go, Option.some.injEq] at h
  exact h.symm

theorem World.sat_app {w : World B} {f a : Tree} : w.Sat (.app f a) ↔ w.Sat f ∧ w.Sat a :=
  ⟨fun h => ⟨⟨fun c hc => h.1 c (.inl hc), fun x hx => h.2 x (.inl hx)⟩,
      ⟨fun c hc => h.1 c (.inr hc), fun x hx => h.2 x (.inr hx)⟩⟩,
    fun ⟨h1, h2⟩ => ⟨fun c hc => hc.elim (h1.1 c) (h2.1 c), fun x hx => hx.elim (h1.2 x) (h2.2 x)⟩⟩

theorem World.declares_of_tr {w : World B} {t : Tree} {e} (ha : t.atoms = ∅) (h : w.tr t = some e) :
    w.Declares (t.consts Φ) := by
  rw [World.tr, go_congr _ t w.val noVal [] (by simp [ha])] at h
  exact consts_declared w.env w.place w.lv t [] e h

theorem Cv.red_self {a b : Tree} (h : Cv B (a.consts Φ) [] a b) (hb : b.atoms = ∅) : Red B a b :=
  h.red hb (fun _ h => h) fun w hw =>
    let ⟨_, _, _, _, e, _⟩ := h w ⟨hw, by simp⟩
    w.declares_of_tr hb e

theorem NTy.typed_self {a A : Tree} (h : NTy B (a.consts Φ) [] a A) (hA : A.atoms = ∅) :
    Typed B a A :=
  ⟨⟨by simp [hA], fun w hw =>
    let ⟨_, _, _, e, _⟩ := h w ⟨hw, by simp⟩
    w.declares_of_tr hA e⟩, fun w hw => h w ⟨hw.1, by simp⟩⟩

theorem Cv.widen {S' : Set Name} {Ts : List Tree} {a b : Tree} (h : Cv B S Ts a b) (hs : S ⊆ S') :
    Cv B S' Ts a b := fun w hw => h w ⟨fun c hc => hw.1 c (hs hc), hw.2⟩

abbrev sizeOfBytes (t : Tree) : Tree := .app (.const `ByteArray.size []) t
abbrev bytesLit (bs : List UInt8) : Tree := .lit (.bytes bs)

abbrev dataOf (l : Tree) : Tree := app₂ (.const `Array.mk [.zero]) u8 l

/-- What the file provides for the names the kernel treats specially, in worlds with them. -/
structure NameCerts (B : Blocks Φ) : Prop where
  zero : Typed B Tree.zero nat
  succ : Typed B (.const `Nat.succ []) (.pi nat nat)
  lit : ∀ l, NTy B ((Tree.lit l).consts Φ) [] (Φ.expand l) (litType l)
  op : ∀ c f, (c, f) ∈ natOps → Num₂ B {Φ.home c} (.const c []) f
  pred : ∀ c f, (c, f) ∈ natPreds → Bool₂ B {Φ.home c} (.const c []) f
  size : ∀ bs, Cv B ((sizeOfBytes (bytesLit bs)).consts Φ) [] (sizeOfBytes (Φ.expand (.bytes bs)))
    (num bs.length)
  get : ∀ bs i, Cv B ((op₂ `ByteArray.getAsNat! (bytesLit bs) (num i)).consts Φ) []
    (op₂ `ByteArray.getAsNat! (Φ.expand (.bytes bs)) (num i)) (num (bs.getD i 0).toNat)
  data : ∀ bs, Cv B ((Tree.lit (.bytes bs)).consts Φ) [] (.proj `ByteArray 0 (bytesTree bs)) (dataOf (Tree.list u8 (bs.map Tree.byte)))
  bytes : ∀ s, Cv B ((Tree.lit (.str s)).consts Φ) [] (.proj `String 0 (strTree s.toList)) (bytesTree (utf8Of s.toList))
  boolTrue : ∀ (w : World B) ls e, w.tr (.const `Bool.true ls) = some e → ls = []

theorem World.typed_of_hasType {w : World B} {t A : Tree} (h : w.HasType t A) : w.IsTyped t :=
  let ⟨t', A', ht, _, h⟩ := h; ⟨t', A', ht, h⟩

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

namespace NameCerts

variable (h : NameCerts B) (hB : B.Lawful)
include h hB

theorem lit_typed (l : Literal) : Typed B (.lit l) (litType l) :=
  (lit_value hB (h.lit l)).1.typed_self (by cases l <;> rfl)

theorem lit_eq (l : Literal) (hs : (Tree.lit l).consts Φ ⊆ S) : Cv B S [] (.lit l) (Φ.expand l) :=
  (lit_value hB (h.lit l)).2.widen hs

omit h in
theorem expand_red (l : Literal) : Red B (.lit l) (Φ.expand l) :=
  lit_red hB l (Φ.plain_expand l).1 (Φ.plain_expand l).2.1 (Φ.plain_expand l).2.2

theorem fold_red (l : Literal) : Red B (Φ.expand l) (.lit l) := by
  have e := lit_consts Φ l (Φ.plain_expand l).2.1
  refine .of_eq (.of_sub (Set.subset_of_eq e) (by simp [Tree.atoms])) (expand_red hB l).eq.symm fun w hw _ => ?_
  exact World.typed_of_hasType ((h.lit_typed hB l).2 w ⟨fun c hc => hw.1 c (e ▸ hc), by simp [Tree.atoms]⟩)

theorem bytes_red : ∀ bs : List UInt8, Red B (Tree.list u8 (bs.map Tree.byte))
    (bs.foldr (init := Tree.nil u8) fun b r =>
      Tree.cons u8 (.app (.const `UInt8.ofNat []) (.lit (.nat b.toNat))) r)
  | [] => .refl _
  | b :: bs => red_app (red_app (.refl _) (red_app (.refl _) (h.fold_red hB (.nat b.toNat))))
      (bytes_red bs)

theorem native_red {a r : Tree} (hs : NativeStep a r) : Red B a r := by
  have closed : ∀ bs : List UInt8, (byteData bs).atoms = ∅ := fun bs => by
    simp only [byteData, Tree.atoms, Set.empty_union]
    induction bs <;> simp_all [Tree.atoms]
  cases hs with
  | @op c f hc m n =>
    exact ((h.op c f hc m n).widen (by simp [Tree.consts])).red_self rfl
  | @pred c f hc m n =>
    have := (h.pred c f hc m n).widen (S' := (app₂ (.const c []) (num m) (num n)).consts Φ)
      (by simp [Tree.consts])
    have e : boolTree (f m n) = bl (f m n) := by cases f m n <;> rfl
    exact e ▸ this.red_self (by cases f m n <;> rfl)
  | size bs =>
    refine Cv.red_self (Cv.symm ((h.size bs).symm.rw (.app (.refl _) (.of ?_)))) rfl
    exact (h.lit_eq hB (.bytes bs) (by simp [Tree.consts, Set.subset_union_right])).symm
  | get bs i =>
    refine Cv.red_self (Cv.symm ((h.get bs i).symm.rw
      (.app (.app (.refl _) (.of ?_)) (.refl _)))) rfl
    exact (h.lit_eq hB (.bytes bs)
      (Set.subset_union_right.trans Set.subset_union_left)).symm
  | strBytes s =>
    have e : Φ.expand (.bytes s.toUTF8.toList) = bytesTree (utf8Of s.toList) := by rw [utf8_bytes]; rfl
    have h1 := (h.bytes s).widen (S' := (Tree.proj `String 0 (.lit (.str s))).consts Φ) Set.subset_union_right
    have h2 := h1.symm.rw (.proj `String 0 (.of (h.lit_eq hB (.str s) Set.subset_union_right).symm))
    have h3 := h.lit_eq hB (S := (Tree.proj `String 0 (.lit (.str s))).consts Φ) (.bytes s.toUTF8.toList) (by
      refine Set.Subset.trans ?_ Set.subset_union_right
      rw [lit_consts Φ _ (Φ.plain_expand _).2.1, lit_consts Φ (.str s) (Φ.plain_expand _).2.1, e]
      exact fun x hx => .inl (.inr hx))
    rw [e] at h3
    exact Cv.red_self (h2.symm.rw (.of h3.symm)) rfl
  | bytesData bs =>
    have h1 := (h.data bs).widen (S' := (Tree.proj `ByteArray 0 (.lit (.bytes bs))).consts Φ) Set.subset_union_right
    have h2 := h1.symm.rw (.proj `ByteArray 0 (.of (h.lit_eq hB (.bytes bs) Set.subset_union_right).symm))
    refine (h2.symm.red_self ?_).trans (red_app (.refl _) (h.bytes_red hB bs))
    have : (bytesTree bs).atoms = ∅ := (Φ.plain_expand (.bytes bs)).2.2
    simpa [bytesTree, Tree.atoms] using this

end NameCerts

end Soulgem
