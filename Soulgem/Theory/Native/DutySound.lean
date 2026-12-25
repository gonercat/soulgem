module

public import Soulgem.Theory.Native.Duty
public import Soulgem.Theory.Typing.Blocks

set_option autoImplicit true

/-! What the list of duties proves: `NameCerts` for the file. -/

@[expose] public section

namespace Soulgem

open Metalean Tree

variable {Φ : Table} {B : Blocks Φ} {S : Set Name}

def Sees (B : Blocks Φ) (S : Set Name) (cs : List Name) : Prop :=
  ∀ w : World B, w.Declares S → w.Declares (Φ.homes cs)

theorem Sees.of_mem {cs : List Name} (h : ∀ c ∈ cs, Φ.home c ∈ S) : Sees B S cs := by
  rintro w hw _ ⟨c, hc, rfl⟩
  exact hw _ (h c hc)

theorem Sees.mono {cs ds : List Name} (h : Sees B S cs) (hd : ds ⊆ cs) : Sees B S ds := by
  rintro w hw _ ⟨c, hc, rfl⟩
  exact h w hw _ ⟨c, hd hc, rfl⟩

theorem Sees.uses {cs ds : List Name} (h : Sees B S cs) (hd : Duty.Holds B ⟨cs, [], .uses ds⟩) :
    Sees B S ds := fun w hw => hd w (h w hw)

theorem Sees.home {cs : List Name} (h : Sees B S cs) {c : Name} (hc : c ∈ cs) (w : World B)
    (hw : w.Declares S) : w.Declares {Φ.home c} := by
  rintro _ rfl
  exact h w hw _ ⟨c, hc, rfl⟩

theorem Sees.cv {cs : List Name} {Ts : List Tree} {a b : Tree} (hS : Sees B S cs)
    (h : Duty.Holds B ⟨cs, Ts, .eq a b⟩) : Cv B S Ts a b :=
  fun w hw => h w ⟨hS w hw.1, hw.2⟩

theorem Sees.ty {cs : List Name} {Ts : List Tree} {a A : Tree} (hS : Sees B S cs)
    (h : Duty.Holds B ⟨cs, Ts, .ty a A⟩) : NTy B S Ts a A :=
  fun w hw => h w ⟨hS w hw.1, hw.2⟩

theorem homes_one (c : Name) : Φ.homes [c] = {Φ.home c} := by
  ext x; simp [Table.homes, eq_comm]

theorem typed_const {c : Name} {A : Tree} {ds : List Name} (hA : A.atoms = ∅)
    (h1 : Duty.Holds B ⟨[c], [], .uses ds⟩) (h2 : Duty.Holds B ⟨[c], [], .ty (.const c []) A⟩)
    (hd : ∀ x ∈ A.consts Φ, ∃ d ∈ ds, Φ.home d = x) : Typed B (.const c []) A := by
  have e : ∀ w : World B, w.Declares ((Tree.const c []).consts Φ) → w.Declares (Φ.homes [c]) :=
    fun w hw => by rw [homes_one]; simpa [Tree.consts] using hw
  exact ⟨⟨by simp [hA], fun w hw x hx => h1 w (e w hw) x (hd x hx)⟩,
    fun w hw => h2 w ⟨e w hw.1, by simp⟩⟩

theorem Cv.of_some {Ts : List Tree} {a b : Tree}
    (h : (∃ w : World B, w.Declares S) → Cv B S Ts a b) : Cv B S Ts a b :=
  fun w hw => h ⟨w, hw.1⟩ w hw

theorem Cv.within {S' : Set Name} {Ts : List Tree} {a b : Tree} (h : Cv B S' Ts a b)
    (hS : ∀ w : World B, w.Declares S → w.Declares S') : Cv B S Ts a b :=
  fun w hw => h w ⟨hS w hw.1, hw.2⟩

def Runs (B : Blocks Φ) (S : Set Name) (j : Fn) : Prop :=
  (∃ w : World B, w.Declares S) ∧ Sees B S [j.start]

@[simp] theorem Tree.list_sub (A : Tree) (l : List Tree) (s : Nat × Tree → Tree) :
    (list A l).sub s = list (A.sub s) (l.map (·.sub s)) := by
  induction l <;> simp_all [Tree.list, Tree.sub]

theorem byte_num (hc : Nums B S) (n : Nat) :
    Rw B S [] (byteOf (num n)) (.app (.const `UInt8.ofNat []) (natTree n)) :=
  .app (.refl _) (.of (hc.nat_tree n).symm)

structure BytesTy (B : Blocks Φ) (S : Set Name) (bs : List UInt8) : Prop where
  byte : ∀ b ∈ bs, NTy B S [] (Tree.byte b) u8
  list : NTy B S [] (Tree.list u8 (bs.map Tree.byte)) (listOf u8)
  bytes : NTy B S [] (bytesTree bs) bytes

section
variable {once : Bool} {O : Holes} (H : ∀ d ∈ duties O once, d.Holds B)
include H

theorem duties_base : ∀ d ∈ baseDuties, d.Holds B := fun d h => H d (by simp [duties, h])
theorem duties_row (j : Fn) : ∀ d ∈ rowDuties O j, d.Holds B := fun d h => H d (by
  have : j ∈ fnList := by cases j <;> first | decide | (rename_i o; cases o <;> decide)
  have := List.mem_flatMap.mpr ⟨j, this, h⟩
  simp [duties, this])
theorem duties_test (le : Bool) : ∀ d ∈ testDuties le, d.Holds B :=
  fun d h => H d (by cases le <;> simp [duties, h])
theorem duties_byte : ∀ d ∈ byteDuties, d.Holds B := fun d h => H d (by simp [duties, h])
theorem duties_size : ∀ d ∈ sizeDuties, d.Holds B := fun d h => H d (by simp [duties, h])
theorem duties_get : ∀ d ∈ getDuties, d.Holds B := fun d h => H d (by simp [duties, h])
theorem duties_array : ∀ d ∈ arrayDuties once, d.Holds B := fun d h => H d (by simp [duties, h])
theorem duties_str : ∀ d ∈ strDuties, d.Holds B := fun d h => H d (by simp [duties, h])
theorem duties_char : ∀ d ∈ charDuties O, d.Holds B := fun d h => H d (by simp [duties, h])

theorem zero_typed : Typed B zero nat := by
  have := duties_base H
  simp only [baseDuties, List.forall_mem_cons] at this
  exact typed_const rfl this.1 this.2.1 (by simp [Tree.consts])

theorem succ_typed : Typed B (.const `Nat.succ []) (.pi nat nat) := by
  have := duties_base H
  simp only [baseDuties, List.forall_mem_cons] at this
  exact typed_const (by simp [Tree.atoms]) this.2.2.1 this.2.2.2.1 (by simp [Tree.consts])

theorem nums_of (hB : B.Laws) (hS : Sees B S [`Nat.zero, `Nat.succ]) : Nums B S := by
  refine ⟨hB.lawful, zero_typed H, succ_typed H, fun w hw c hc => hS w hw c ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨_, by simp, rfl⟩
  · exact ⟨_, by simp, rfl⟩

theorem le_of (hS : Sees B S [`Nat.le.refl]) : LeCert B S := by
  have := duties_base H
  simp only [baseDuties, List.forall_mem_cons] at this
  obtain ⟨-, -, -, -, -, h1, h2, -⟩ := this
  exact ⟨hS.ty h1, hS.ty h2⟩

theorem test_value (hB : B.Laws) {le : Bool} (hS : Sees B S [if le then `Nat.ble else `Nat.beq]) :
    Bool₂ B S (.const (if le then `Nat.ble else `Nat.beq) []) (Cmp.fn le) := by
  have := duties_test H le
  simp only [testDuties, List.forall_mem_cons] at this
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := this
  refine CmpCert.value (zz := true) (zs := le) (sz := false)
    ⟨rfl, hS.cv h1, hS.cv h2, hS.cv h3, hS.cv h4⟩ (nums_of H hB (hS.uses h0))
    ?_ (fun n => ?_) (fun n => ?_) fun m n => ?_ <;> cases le <;> rfl

omit H in
theorem flat_of_closed {t : Tree} (h : t.atoms = ∅) : t.flat = true := by
  induction t <;> simp_all [flat, atomFree, noAtoms_iff, atoms]

omit H in
theorem flat_apps (f : Tree) (as : List Tree) (hf : f.flat = true) (h : ∀ a ∈ as, a.flat = true) :
    (f.apps as).flat = true := by
  induction as generalizing f with
  | nil => exact hf
  | cons a as ih =>
    rw [List.forall_mem_cons] at h
    exact ih _ (by simp [flat, hf, h.1]) h.2

omit H in
theorem Holes.Ok.args (hO : O.Ok) (j : Fn) : ∀ a ∈ O.args j, a.atoms = ∅ ∧ a.Closed := by
  cases j with
  | gcdGo =>
    simp only [Holes.args, List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact hO.gcd
  | bitGo o =>
    simp only [Holes.args, List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine fun i hi => ⟨by simp [Tree.atoms, hO.dom.1, (hO.bit i hi).1, (hO.fn o).1], ?_⟩
    rintro j ((h | h) | h)
    · exact hO.dom.2 j h
    · exact absurd ((hO.bit i hi).2 _ h) (Nat.succ_ne_zero j)
    · exact (hO.fn o).2 j h
  | _ => simp [Holes.args]

omit H in
theorem term_flat (hO : O.Ok) (j : Fn) : (term O j).flat = true := by
  have fix (j : Fn) {ls} : ((Tree.const `WellFounded.Nat.fix.go ls).apps (O.args j ++
        [z, (Tree.const `PSigma.mk [.succ .zero, .succ .zero]).apps [nat, .lam nat nat, x, y],
          .atom 3 (lt x z)])).flat = true := by
    refine flat_apps _ _ rfl fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact flat_of_closed (hO.args j a ha).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl
  cases j with
  | gcdGo | bitGo o => exact fix _
  | _ => rfl

theorem cond_of (hB : B.Laws) (o : Test) (a b : Tree)
    (hne : ∃ w : World B, w.Declares ((op₂ o.name a b).consts Φ)) :
    CondIn B (term O) (Runs B) ((op₂ o.name a b).consts Φ) o := by
  have h0 : Sees B ((op₂ o.name a b).consts Φ) [o.name] := .of_mem (by simp [Tree.consts])
  have num (le : Bool) (h0 : Sees B ((op₂ o.name a b).consts Φ) [if le then `Nat.ble else `Nat.beq]) :
      Nums B ((op₂ o.name a b).consts Φ) := by
    have := duties_test H le
    simp only [testDuties, List.forall_mem_cons] at this
    exact nums_of H hB (h0.uses this.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases o with
    | ble => exact num true h0
    | beq => exact num false h0
    | mod =>
      have := duties_row H .mod
      simp only [rowDuties, List.forall_mem_cons] at this
      exact nums_of H hB ((h0.uses this.1).mono (by simp [Fn.needs]))
  · rintro rfl; exact test_value H hB (le := true) h0
  · rintro rfl; exact test_value H hB (le := false) h0
  · rintro rfl; exact ⟨hne, h0⟩

theorem rows_of (hO : O.Ok) (hB : B.Laws) : Rows B (term O) (Runs B) := by
  have key {S} (j : Fn) (hj : Sees B S [j.start]) : Sees B S j.needs := by
    have := duties_row H j
    simp only [rowDuties, List.forall_mem_cons] at this
    exact hj.uses this.1
  have one {S} (j : Fn) (hj : Sees B S [j.start]) (r : NRow) (hr : r ∈ j.rows) (c : Name)
      (hc : c ∈ r.needs) : Sees B S [c] :=
    (key j hj).mono (by
      have := List.mem_flatMap.mpr ⟨r, hr, hc⟩
      simp only [Fn.needs, List.cons_subset, List.mem_append, this, or_true, true_or, true_and]
      simp)
  exact {
    nums := fun hj => nums_of H hB ((key _ hj.2).mono (by simp [Fn.needs]))
    flat := fun _ => term_flat hO _
    rows := fun {S j} hj r hr => by
      have := duties_row H j
      simp only [rowDuties, List.forall_mem_cons] at this
      exact this.2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩) S hj.2
    fns := fun {S j} hj r hr t ht x hx => ⟨hj.1, one j hj.2 r hr _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨x, hx, rfl⟩⟩)))⟩
    order := fun {S j} hj r hr hs => le_of H (one j hj.2 r hr _ (by simp [NRow.needs, hs]))
    conds := fun _ _ _ e _ a b hne => cond_of H hB e.op a b hne
    modT := rfl }

theorem op_value (hO : O.Ok) (hB : B.Laws) {j : Fn} (hj : j.hyps = 0) (hs : term O j = op₂ j.start x y)
    (hS : Sees B S [j.start]) : Num₂ B S (.const j.start []) fun a b => j.val a b 0 := by
  refine fun a b => .of_some fun hne => ?_
  have := (rows_of H hO hB).good S j a b 0 ⟨hne, hS⟩ (by simp [hj]) (.sort .zero) (.sort .zero)
    (by simp [hj]) (by simp [hj])
  rw [hs] at this
  simpa [Tree.sub, at_] using this

theorem ops_value (hO : O.Ok) (hB : B.Laws) :
    (∀ c f, (c, f) ∈ natOps → Num₂ B {Φ.home c} (.const c []) f) ∧
      ∀ c f, (c, f) ∈ natPreds → Bool₂ B {Φ.home c} (.const c []) f := by
  have see (c : Name) : Sees B {Φ.home c} [c] := .of_mem (by simp)
  constructor
  · intro c f hc
    have bit (o : BitOp) (g : Nat → Nat → Nat) (h : ∀ a b, Nat.bitwise o.fn a b = g a b) :
        Num₂ B {Φ.home o.name} (.const o.name []) g := fun a b =>
      h a b ▸ op_value H hO hB (j := .bit o) rfl rfl (see _) a b
    simp only [natOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact op_value H hO hB (j := .add) rfl rfl (see _)
    · exact op_value H hO hB (j := .sub) rfl rfl (see _)
    · exact op_value H hO hB (j := .mul) rfl rfl (see _)
    · exact op_value H hO hB (j := .pow) rfl rfl (see _)
    · exact op_value H hO hB (j := .gcd) rfl rfl (see _)
    · exact op_value H hO hB (j := .mod) rfl rfl (see _)
    · exact op_value H hO hB (j := .div) rfl rfl (see _)
    · exact bit .land _ fun a b => Nat.eq_of_testBit_eq fun i => by simp [BitOp.fn, Nat.testBit_bitwise]
    · exact bit .lor _ fun a b => Nat.eq_of_testBit_eq fun i => by simp [BitOp.fn, Nat.testBit_bitwise]
    · exact bit .xor _ fun a b => Nat.eq_of_testBit_eq fun i => by simp [BitOp.fn, Nat.testBit_bitwise]
    · exact op_value H hO hB (j := .shl) rfl rfl (see _)
    · exact op_value H hO hB (j := .shr) rfl rfl (see _)
  · intro c f hc
    simp only [natPreds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact test_value H hB (le := false) (see _)
    · exact test_value H hB (le := true) (see _)

end

theorem list_ty {cs : List Name} {A : Tree} (hA : A.atoms = ∅) (hS : Sees B S cs)
    (h : ∀ d ∈ listDuties cs A, d.Holds B) : ListTy B S A := by
  simp only [listDuties, List.forall_mem_cons] at h
  exact ⟨hA, hS.ty h.1, hS.ty h.2.1⟩

section
variable {once : Bool} {O : Holes} (H : ∀ d ∈ duties O once, d.Holds B) (hB : B.Laws)
include H

include hB in
theorem byte_typed (hS : Sees B S [`UInt8.ofNat]) (b : UInt8) : NTy B S [] (Tree.byte b) u8 := by
  have := duties_byte H
  simp only [byteDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨-, -, -, h0, h, -⟩ := this
  have hc := nums_of H hB (hS.uses h0)
  have h1 : NTy B S [] (byteOf (num b.toNat)) u8 := by
    row [] using (hS.ty h).inst (Us := []) [num b.toNat] (by simpa [Tree.sub] using hc.num b.toNat)
  exact (h1.refl.rw (byte_num hc _)).symm.ty h1

theorem u8_list (hS : Sees B S [`ByteArray.mk]) : ListTy B S u8 := by
  have := duties_byte H
  simp only [byteDuties, List.forall_mem_append] at this
  exact list_ty rfl hS this.1

include hB in
theorem bytes_typed (hS : Sees B S [`ByteArray.mk]) {bs : List UInt8}
    (hb : bs ≠ [] → Sees B S [`UInt8.ofNat]) : BytesTy B S bs := by
  have h0 : ∀ b ∈ bs, NTy B S [] (Tree.byte b) u8 := fun b h =>
    byte_typed H hB (hb (List.ne_nil_of_mem h)) b
  have := duties_byte H
  simp only [byteDuties, List.forall_mem_append, List.forall_mem_cons] at this
  have h1 := (u8_list H hS).list (l := bs.map Tree.byte) (by simpa using h0)
  refine ⟨h0, h1, ?_⟩
  row [bytesTree] using (hS.ty this.2.1).inst (Us := []) [Tree.list u8 (bs.map Tree.byte)]
    (by simpa [Tree.sub, at_] using h1)

include hB in
theorem size_value (hS : Sees B S [`ByteArray.size]) (hS' : Sees B S [`ByteArray.mk])
    {bs : List UInt8} (hb : bs ≠ [] → Sees B S [`UInt8.ofNat]) :
    Cv B S [] (Tree.size (bytesTree bs)) (num bs.length) := by
  have ht := fun {l : List UInt8} (h : l ≠ [] → Sees B S [`UInt8.ofNat]) =>
    bytes_typed H hB hS' h
  have := duties_size H
  simp only [sizeDuties, List.forall_mem_cons] at this
  obtain ⟨h0, h1, h2, -⟩ := this
  have hc := nums_of H hB (hS.uses h0)
  induction bs with
  | nil => exact (hS.cv h1).trans hc.zero_num
  | cons b bs ih =>
    have t0 := ht hb
    have t1 := ht (l := bs) fun _ => hb (by simp)
    refine (Cv.rw ?_ (.app (.refl _) (.of (ih fun _ => hb (by simp))))).trans (hc.succ_num _)
    row [bytesTree, Tree.list, consBytes] using
      (hS.cv h2).inst (Us := []) [Tree.byte b, Tree.list u8 (bs.map Tree.byte)]
        (by simpa [Tree.sub, at_] using ⟨t0.byte b (by simp), t1.list⟩)

include hB in
theorem get_value (hO : O.Ok) (hS : Sees B S [`ByteArray.getAsNat!]) (hS' : Sees B S [`ByteArray.mk])
    {bs : List UInt8} (hb : bs ≠ [] → Sees B S [`UInt8.ofNat]) (i : Nat) :
    Cv B S [] (Tree.get (bytesTree bs) (num i)) (num (bs.getD i 0).toNat) := by
  have ht := fun {l : List UInt8} (h : l ≠ [] → Sees B S [`UInt8.ofNat]) =>
    bytes_typed H hB hS' h
  have := duties_get H
  simp only [getDuties, List.forall_mem_cons] at this
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := this
  have hc := nums_of H hB (hS.uses h0)
  induction bs generalizing i with
  | nil =>
    refine Cv.trans ?_ hc.zero_num
    row [bytesTree, Tree.list] using (hS.cv h1).inst (Us := []) [num i]
      (by simpa [Tree.sub] using hc.num i)
  | cons b bs ih =>
    have t0 := ht hb
    have t1 := ht (l := bs) fun _ => hb (by simp)
    have hT : Sees B S [`ByteArray.getAsNat!, `UInt8.ofNat] := by
      rintro w hw _ ⟨c, hc, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hS w hw _ ⟨_, by simp, rfl⟩
      · exact hb (by simp) w hw _ ⟨_, by simp, rfl⟩
    cases i with
    | zero =>
      have e1 : Cv B S [] (Tree.get (mkBytes (cons u8 (byteOf (num b.toNat))
          (Tree.list u8 (bs.map Tree.byte)))) zero)
          (op₂ `Nat.mod (num b.toNat) (op₂ `Nat.pow (num 2) (num 8))) := by
        row [consBytes] using (hT.cv h3).inst (Us := [])
          [num b.toNat, Tree.list u8 (bs.map Tree.byte)]
          (by simpa [Tree.sub, at_] using ⟨hc.num _, t1.list⟩)
      have ops := (ops_value H hO hB).1
      have ep := (ops `Nat.pow (· ^ ·) (by simp [natOps]) 2 8).within ((hT.uses h2).home (by simp))
      have em := (ops `Nat.mod (· % ·) (by simp [natOps]) b.toNat (2 ^ 8)).within ((hT.uses h2).home (by simp))
      have e2 := (e1.rw (.app (.refl _) (.of ep))).trans em
      have e3 : b.toNat % 2 ^ 8 = b.toNat := Nat.mod_eq_of_lt b.toNat_lt
      dsimp only at e2
      rw [e3] at e2
      refine (e2.symm.rw (.app (.app (.refl _) (.app (.refl _) (.app (.refl _) (.app (.app (.refl _)
        (byte_num hc _)) (.refl _))))) (.of hc.zero_num))).symm
    | succ i =>
      have e1 : Cv B S [] (Tree.get (bytesTree (b :: bs)) (succ (num i)))
          (Tree.get (bytesTree bs) (num i)) := by
        row [bytesTree, Tree.list, consBytes] using (hT.cv h4).inst (Us := [])
          [Tree.byte b, Tree.list u8 (bs.map Tree.byte), num i]
          (by simpa [Tree.sub, at_] using ⟨t0.byte b (by simp), t1.list, hc.num i⟩)
      exact ((e1.symm.rw (.app (.refl _) (.of (hc.succ_num i)))).symm).trans
        (by simpa using ih (fun _ => hb (by simp)) i)

end

theorem char_row (c : Char) : ∃ r ∈ charRows,
    (∀ e ∈ r.eqs, e.op.val (e.a.eval fun _ => c.toNat) (e.b.eval fun _ => c.toNat) = e.val) ∧
    String.utf8EncodeChar c = r.bytes.map (fun t => UInt8.ofNat (t.eval fun _ => c.toNat)) ∧
    ∀ t ∈ r.bytes, (t.eval fun _ => c.toNat) < 256 := by
  have hv : c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 := c.isValidChar_val
  have e : String.utf8EncodeChar c = let v := c.toNat
      if v ≤ 127 then [UInt8.ofNat v]
      else if v ≤ 2047 then [UInt8.ofNat (v / 64 % 32 + 192), UInt8.ofNat (v % 64 + 128)]
      else if v ≤ 65535 then [UInt8.ofNat (v / 4096 % 16 + 224), UInt8.ofNat (v / 64 % 64 + 128),
        UInt8.ofNat (v % 64 + 128)]
      else [UInt8.ofNat (v / 262144 % 8 + 240), UInt8.ofNat (v / 4096 % 64 + 128),
        UInt8.ofNat (v / 64 % 64 + 128), UInt8.ofNat (v % 64 + 128)] := rfl
  rw [e]
  generalize c.toNat = n at hv ⊢
  dsimp only
  by_cases h1 : n ≤ 127
  · refine ⟨charRows[0], List.getElem_mem _, ?_, ?_, ?_⟩ <;>
      simp [charRows, RT.eval, Test.val, h1, Nat.ble_eq_decide] <;> omega
  by_cases h2 : n ≤ 2047
  · refine ⟨charRows[1], List.getElem_mem _, ?_, ?_, ?_⟩ <;>
      simp [charRows, RT.eval, Fn.val, Test.val, h1, h2, Nat.ble_eq_decide] <;> omega
  by_cases h3 : n ≤ 65535
  · rcases hv with hv | hv
    · refine ⟨charRows[2], List.getElem_mem _, ?_, ?_, ?_⟩ <;>
        simp [charRows, RT.eval, Fn.val, Test.val, h1, h2, h3, Nat.ble_eq_decide] <;> omega
    · refine ⟨charRows[3], List.getElem_mem _, ?_, ?_, ?_⟩ <;>
        simp [charRows, RT.eval, Fn.val, Test.val, h1, h2, h3, Nat.ble_eq_decide] <;>
        first | omega | exact ⟨by omega, decide_eq_true (by omega), by omega⟩
  · refine ⟨charRows[4], List.getElem_mem _, ?_, ?_, ?_⟩ <;>
      simp [charRows, RT.eval, Fn.val, Test.val, h1, h2, h3, Nat.ble_eq_decide] <;>
      first | omega | exact ⟨by omega, decide_eq_true (by omega), by omega⟩

theorem charRows_wf : ∀ r ∈ charRows,
    (∀ t ∈ r.bytes, t.wf [] = true ∧ ∀ j ∈ t.fns, j = .add ∨ j = .div ∨ j = .mod) ∧
      ∀ e ∈ r.eqs, e.op = .ble ∧ (e.a.wf [] = true ∧ e.a.plain = true) ∧
        e.b.wf [] = true ∧ e.b.plain = true := by decide

theorem char_value {once : Bool} {O : Holes} (H : ∀ d ∈ duties O once, d.Holds B) (hO : O.Ok) (hB : B.Laws)
    (hS : Sees B S [`Char.ofNat, `ByteArray.IsValidUTF8.intro])
    (c : Char) : NTy B S [] (charTree c) char ∧ Cv B S [] (charBytes (charTree c))
      (Tree.list u8 ((String.utf8EncodeChar c).map Tree.byte)) := by
  have := duties_char H
  simp only [charDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨⟨h0, h2, -⟩, h3⟩ := this
  have hR := hS.uses h0
  have hc := nums_of H hB (hR.mono (by simp))
  let as : List Tree := terms (fun _ => c.toNat) 0 fun _ => .sort .zero
  have ty : NTy B S [] (charOf (num c.toNat)) char := by
    row [] using (hS.ty h2).inst (Us := []) [num c.toNat]
      (by simpa [Tree.sub] using hc.num c.toNat)
  have en : Rw B S [] (charOf (num c.toNat)) (charTree c) :=
    .app (.refl _) (.of (hc.nat_tree _).symm)
  refine ⟨(ty.refl.rw en).symm.ty ty, ?_⟩
  obtain ⟨r, hr, heq, henc, hlt⟩ := char_row c
  have wf := charRows_wf r hr
  have valS (hn : ∃ w : World B, w.Declares S) {t : RT} (ht : t ∈ r.bytes) :
      Cv B S [] ((numTree O t).sub (at_ as)) (num (t.eval fun _ => c.toNat)) := by
    have hf : ∀ j ∈ t.fns, Runs B S j := fun j hj => ⟨hn, hR.mono (by
      rcases (wf.1 t ht).2 j hj with rfl | rfl | rfl <;> simp [Fn.start])⟩
    rw [numTree, RT.tree_sub]
    refine inst_value (hs := []) (ρ := fun _ => c.toNat) (f := fun _ => .sort .zero) hc
      (fun _ _ h => by simp at h) (fun _ h => by simp at h) (wf.1 t ht).1
      (fun j hj => (rows_of H hO hB).flat (hf j hj)) fun x hx hlt =>
        (rows_of H hO hB).good S _ _ _ _ (hf _ (RT.fn_mem _ hx)) hlt
  refine .of_some fun hne => ?_
  have h4 := h3 _ (List.mem_map.mpr ⟨r, hr, rfl⟩) S hS (fun _ => c.toNat) (fun _ => .sort .zero)
    (by simpa [terms, Tree.sub] using hc.num c.toNat) fun e he => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      obtain ⟨ho, ⟨wa, pa⟩, wb, pb⟩ := wf.2 q hq
      simp only [Tree.sub, numTree, RT.tree_sub]
      intro w hw
      have hC := cond_of H hB q.op _ _ ⟨w, hw.1⟩
      exact hC.value (RT.plain_value (hs := []) hC.nums pa wa) (RT.plain_value (hs := []) hC.nums pb wb)
        (heq q hq) (fun h => by rw [ho] at h; cases h) w hw
  have h5 : Cv B S [] (charBytes (charOf (num c.toNat)))
      (Tree.list u8 (r.bytes.map fun t => byteOf ((numTree O t).sub (at_ as)))) := by
    simpa [Tree.sub, at_, as, terms, List.map_map, Function.comp_def] using h4
  refine ((h5.symm.rw (.app (.refl _) en)).symm).rw ?_
  rw [henc, List.map_map]
  have : ∀ l : List RT, (∀ t ∈ l, t ∈ r.bytes) →
      Rw B S [] (Tree.list u8 (l.map fun t => byteOf ((numTree O t).sub (at_ as))))
        (Tree.list u8 (l.map (Tree.byte ∘ fun t => UInt8.ofNat (t.eval fun _ => c.toNat)))) := by
    intro l hl
    induction l with
    | nil => exact .refl _
    | cons t l ih =>
      rw [List.forall_mem_cons] at hl
      refine .app (.app (.refl _) (.app (.refl _) (.of ?_))) (ih hl.2)
      have e := (UInt8.toNat_ofNat_of_lt' (hlt t hl.1) :
        (UInt8.ofNat (t.eval fun _ => c.toNat)).toNat = _)
      rw [e]
      exact (valS hne hl.1).trans (hc.nat_tree _).symm
  exact this _ fun _ h => h

section
variable {once : Bool} {O : Holes} (H : ∀ d ∈ duties O once, d.Holds B) (hS : Sees B S strNames)
include H hS

theorem append_value {as bs : List UInt8} (ha : ∀ b ∈ as, NTy B S [] (Tree.byte b) u8)
    (hb : NTy B S [] (Tree.list u8 (bs.map Tree.byte)) (listOf u8))
    (hl : ListTy B S u8) : Cv B S []
      (append8 (Tree.list u8 (as.map Tree.byte)) (Tree.list u8 (bs.map Tree.byte)))
      (Tree.list u8 ((as ++ bs).map Tree.byte)) := by
  have := duties_str H
  simp only [strDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨-, -, -, r1, r2, -⟩ := this
  induction as with
  | nil =>
    row [Tree.list] using (hS.cv r1).inst (Us := []) [Tree.list u8 (bs.map Tree.byte)]
      (by simpa [Tree.sub, at_] using hb)
  | cons a as ih =>
    rw [List.forall_mem_cons] at ha
    refine Cv.rw ?_ (.app (.refl _) (.of (ih ha.2)))
    row [Tree.list] using (hS.cv r2).inst (Us := [])
      [Tree.byte a, Tree.list u8 (as.map Tree.byte), Tree.list u8 (bs.map Tree.byte)]
      (by simpa [Tree.sub, at_] using ⟨ha.1, hl.list (l := as.map Tree.byte) (by simpa using ha.2), hb⟩)

theorem array_value {l : Tree} {bs : List UInt8}
    (hl : NTy B S [] l (listOf char))
    (ht : ∀ as : List UInt8, (∀ b ∈ as, b ∈ bs) → BytesTy B S as)
    (he : Cv B S [] (flat8 l) (Tree.list u8 (bs.map Tree.byte))) :
    Cv B S [] (utf8 l) (bytesTree bs) := by
  have h := duties_array H
  cases once with
  | true =>
    simp only [arrayDuties, ite_true, List.forall_mem_cons] at h
    obtain ⟨r, -⟩ := h
    have e : Cv B S [] (utf8 l) (mkBytes (flat8 l)) := by
      row [] using (hS.cv r).inst (Us := []) [l] (by simpa [Tree.sub, at_] using hl)
    exact e.rw (.app (.refl _) (.app (.refl _) (.of he)))
  | false =>
  simp only [arrayDuties, Bool.false_eq_true, ite_false, List.forall_mem_cons] at h
  obtain ⟨r, r0, r1, c0, c1, -⟩ := h
  have concat : ∀ (as : List UInt8) (b : UInt8), (∀ x ∈ as, x ∈ bs) → b ∈ bs → Cv B S []
      (concat8 (Tree.list u8 (as.map Tree.byte)) (Tree.byte b))
      (Tree.list u8 ((as ++ [b]).map Tree.byte)) := by
    intro as b
    induction as with
    | nil =>
      intro _ hb
      row [Tree.list] using (hS.cv c0).inst (Us := []) [Tree.byte b]
        (by simpa [Tree.sub, at_] using (ht [b] (by simpa using hb)).byte b (by simp))
    | cons a as ih =>
      intro h hb
      have ha := ht (a :: as) h
      rw [List.forall_mem_cons] at h
      refine Cv.rw ?_ (.app (.refl _) (.of (ih h.2 hb)))
      row [Tree.list] using (hS.cv c1).inst (Us := [])
        [Tree.byte a, Tree.list u8 (as.map Tree.byte), Tree.byte b]
        (by simpa [Tree.sub, at_] using ⟨ha.byte a (by simp), (ht as h.2).list,
          (ht [b] (by simpa using hb)).byte b (by simp)⟩)
  have loop : ∀ xs as : List UInt8, (∀ x ∈ xs, x ∈ bs) → (∀ x ∈ as, x ∈ bs) → Cv B S []
      (loop8 (Tree.list u8 (xs.map Tree.byte)) (bytesTree as)) (bytesTree (as ++ xs)) := by
    intro xs
    induction xs with
    | nil =>
      intro as _ ha
      row [Tree.list] using (hS.cv r0).inst (Us := []) [bytesTree as]
        (by simpa [Tree.sub, at_] using (ht as ha).bytes)
    | cons x xs ih =>
      intro as h ha
      rw [List.forall_mem_cons] at h
      have e : Cv B S [] (loop8 (Tree.list u8 ((x :: xs).map Tree.byte)) (bytesTree as))
          (loop8 (Tree.list u8 (xs.map Tree.byte))
            (mkBytes (concat8 (Tree.list u8 (as.map Tree.byte)) (Tree.byte x)))) := by
        row [Tree.list, bytesTree] using (hS.cv r1).inst (Us := [])
          [Tree.byte x, Tree.list u8 (xs.map Tree.byte), Tree.list u8 (as.map Tree.byte)]
          (by simpa [Tree.sub, at_] using ⟨(ht [x] (by simpa using h.1)).byte x (by simp),
            (ht xs h.2).list, (ht as ha).list⟩)
      have e2 := (e.rw (.app (.refl _) (.app (.refl _) (.app (.refl _)
        (.of (concat as x ha h.1)))))).trans
        (ih (as ++ [x]) h.2 (by simpa [or_imp, forall_and] using ⟨ha, h.1⟩))
      simpa using e2
  have e : Cv B S [] (utf8 l) (loop8 (flat8 l) (mkBytes (nil u8))) := by
    row [] using (hS.cv r).inst (Us := []) [l] (by simpa [Tree.sub, at_] using hl)
  exact (e.rw (.app (.app (.refl _) (.of he)) (.refl _))).trans
    (loop bs [] (fun _ h => h) (by simp))

theorem encode_value {cs : List Char} (hu : ListTy B S u8)
    (ht : cs ≠ [] → ∀ as, BytesTy B S as)
    (hc : ∀ c ∈ cs, NTy B S [] (charTree c) char ∧ Cv B S [] (charBytes (charTree c))
      (Tree.list u8 ((String.utf8EncodeChar c).map Tree.byte))) :
    Cv B S [] (flat8 (Tree.list char (cs.map charTree)))
      (Tree.list u8 ((utf8Of cs).map Tree.byte)) := by
  have := duties_str H
  simp only [strDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨g1, r1, r2, -⟩ := this
  induction cs with
  | nil => exact hS.cv r1
  | cons c cs ih =>
    have ht := ht (by simp)
    rw [List.forall_mem_cons] at hc
    have hl := (list_ty rfl hS g1).list (l := cs.map charTree)
      (by simpa using fun c h => (hc.2 c h).1)
    have e : Cv B S [] (flat8 (Tree.list char ((c :: cs).map charTree)))
        (append8 (charBytes (charTree c)) (flat8 (Tree.list char (cs.map charTree)))) := by
      row [Tree.list] using (hS.cv r2).inst (Us := [])
        [charTree c, Tree.list char (cs.map charTree)]
        (by simpa [Tree.sub, at_] using ⟨hc.1.1, hl⟩)
    exact (e.rw (.app (.app (.refl _) (.of hc.1.2)) (.of (ih (fun _ => ht) hc.2)))).trans
      (append_value H hS (ht _).byte (ht _).list hu)

theorem str_value {cs : List Char} (hu : ListTy B S u8) (h0 : BytesTy B S (utf8Of cs))
    (ht : cs ≠ [] → ∀ as, BytesTy B S as) (hb : ∀ as : List UInt8, as = [] → BytesTy B S as)
    (hc : ∀ c ∈ cs, NTy B S [] (charTree c) char ∧ Cv B S [] (charBytes (charTree c))
      (Tree.list u8 ((String.utf8EncodeChar c).map Tree.byte))) :
    NTy B S [] (strTree cs) str ∧ Cv B S [] (.proj `String 0 (strTree cs)) (bytesTree (utf8Of cs)) := by
  have he := encode_value H hS hu ht hc
  have := duties_str H
  simp only [strDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨g1, -, -, -, -, g3, g4, g5, g6, -⟩ := this
  have hl := (list_ty rfl hS g1).list (l := cs.map charTree)
    (by simpa using fun c h => (hc c h).1)
  have e : Cv B S [] (utf8 (Tree.list char (cs.map charTree))) (bytesTree (utf8Of cs)) := by
    refine array_value H hS hl (fun as has => ?_) he
    rcases cs with _ | ⟨c, cs⟩
    · exact hb as (List.eq_nil_iff_forall_not_mem.mpr fun b hb => by simpa using has b hb)
    · exact ht (by simp) as
  have p1 : NTy B S [] (app₂ (.const `Eq.refl [.succ .zero]) bytes (bytesTree (utf8Of cs)))
      (eqBytes (bytesTree (utf8Of cs)) (bytesTree (utf8Of cs))) := by
    row [] using (hS.ty g3).inst (Us := []) [bytesTree (utf8Of cs)]
      (by simpa [Tree.sub, at_] using h0.bytes)
  have p2 := p1.rw (.app (.refl _) (.of e.symm))
  have p3 : NTy B S [] (app₃ (.const `ByteArray.IsValidUTF8.intro []) (bytesTree (utf8Of cs))
      (Tree.list char (cs.map charTree))
      (app₂ (.const `Eq.refl [.succ .zero]) bytes (bytesTree (utf8Of cs))))
      (valid (bytesTree (utf8Of cs))) := by
    row [] using (hS.ty g4).inst (Us := [])
      [bytesTree (utf8Of cs), Tree.list char (cs.map charTree),
        app₂ (.const `Eq.refl [.succ .zero]) bytes (bytesTree (utf8Of cs))]
      (by simpa [Tree.sub, at_] using ⟨h0.bytes, hl, p2⟩)
  constructor
  · row [strTree] using (hS.ty g5).inst (Us := []) [bytesTree (utf8Of cs),
      app₃ (.const `ByteArray.IsValidUTF8.intro []) (bytesTree (utf8Of cs))
        (Tree.list char (cs.map charTree))
        (app₂ (.const `Eq.refl [.succ .zero]) bytes (bytesTree (utf8Of cs)))]
      (by simpa [Tree.sub, at_] using ⟨h0.bytes, p3⟩)
  · row [strTree] using (hS.cv g6).inst (Us := []) [bytesTree (utf8Of cs),
      app₃ (.const `ByteArray.IsValidUTF8.intro []) (bytesTree (utf8Of cs))
        (Tree.list char (cs.map charTree))
        (app₂ (.const `Eq.refl [.succ .zero]) bytes (bytesTree (utf8Of cs)))]
      (by simpa [Tree.sub, at_] using ⟨h0.bytes, p3⟩)

end

theorem tr_const_length {w : World B} {c : Name} {ls ms : List RawLevel} {e e'}
    (h : w.tr (.const c ls) = some e) (h' : w.tr (.const c ms) = some e') : ls.length = ms.length := by
  simp only [World.tr, go, interp, trConst, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h h'
  obtain ⟨_, ⟨i, h1, x, h2, y, h3, h4⟩, -⟩ := h
  obtain ⟨_, ⟨i', h1', x', h2', y', h3', h4'⟩, -⟩ := h'
  cases h1.symm.trans h1'
  cases h2.symm.trans h2'
  cases h3.symm.trans h3'
  unfold atLevels at h4 h4'
  split at h4 <;> [skip; cases h4]
  split at h4' <;> [skip; cases h4']
  next h5 h6 => simpa using h5.trans h6.symm

theorem Certs.names (hB : B.Laws) (h : Certs B) : NameCerts B := by
  obtain ⟨O, once, hO, H⟩ := h
  obtain ⟨ops, prs⟩ := ops_value H hO hB
  have zero := zero_typed H
  have succ := succ_typed H
  have := duties_base H
  simp only [baseDuties, List.forall_mem_cons] at this
  obtain ⟨-, -, -, -, h3, -⟩ := this
  have one {S : Set Name} {c : Name} (h : Φ.home c ∈ S) : Sees B S [c] := .of_mem (by simpa using h)
  have mk (bs : List UInt8) : Φ.home `ByteArray.mk ∈ (Tree.lit (.bytes bs)).consts Φ := by
    rw [lit_consts Φ _ (Φ.plain_expand _).2.1]
    simp [Table.expand, bytesTree, Tree.consts]
  have byte (bs : List UInt8) (h : bs ≠ []) :
      Φ.home `UInt8.ofNat ∈ (Tree.lit (.bytes bs)).consts Φ := by
    rw [lit_consts Φ _ (Φ.plain_expand _).2.1]
    cases bs with
    | nil => cases h rfl
    | cons b bs => simp [Table.expand, bytesTree, Tree.consts, Tree.list]
  have strs (s : String) : Φ.home `String.ofByteArray ∈ (Tree.lit (.str s)).consts Φ ∧
      Φ.home `ByteArray.IsValidUTF8.intro ∈ (Tree.lit (.str s)).consts Φ ∧
      Φ.home `ByteArray.mk ∈ (Tree.lit (.str s)).consts Φ ∧
      (s.toList ≠ [] → Φ.home `Char.ofNat ∈ (Tree.lit (.str s)).consts Φ ∧
        Φ.home `UInt8.ofNat ∈ (Tree.lit (.str s)).consts Φ) := by
    rw [lit_consts Φ _ (Φ.plain_expand _).2.1]
    refine ⟨by simp [Table.expand, strTree, Tree.consts], by simp [Table.expand, strTree, Tree.consts],
      by simp [Table.expand, strTree, bytesTree, Tree.consts], fun h => ?_⟩
    rw [Table.expand]
    generalize s.toList = cs at h
    cases cs with
    | nil => cases h rfl
    | cons c cs =>
      have e : utf8Of (c :: cs) ≠ [] := by
        obtain ⟨r, hr, -, he, -⟩ := char_row c
        have : ∀ r ∈ charRows, (!r.bytes.isEmpty) = true := by decide
        have := this r hr
        intro e
        simp_all
      refine ⟨by simp [strTree, Tree.consts, Tree.list], ?_⟩
      obtain ⟨b, bs, e⟩ := List.exists_cons_of_ne_nil e
      simp only [strTree, e]
      simp [bytesTree, Tree.consts, Tree.list]
  have str (s : String) {S : Set Name} (hS : (Tree.lit (.str s)).consts Φ ⊆ S) :
      NTy B S [] (strTree s.toList) Tree.str ∧ Cv B S [] (.proj `String 0 (strTree s.toList)) (bytesTree (utf8Of s.toList)) := by
    obtain ⟨s1, s2, s3, s4⟩ := strs s
    have hT : Sees B S strNames := .of_mem (by simpa [strNames] using ⟨hS s1, hS s2⟩)
    have all (hc : s.toList ≠ []) (as : List UInt8) : BytesTy B S as :=
      bytes_typed H hB (one (hS s3)) fun _ => one (hS (s4 hc).2)
    have emp (as : List UInt8) (h : as = []) : BytesTy B S as :=
      bytes_typed H hB (one (hS s3)) fun h' => (h' h).elim
    refine str_value H hT (u8_list H (one (hS s3))) ?_ all emp fun c hc =>
      char_value H hO hB (.of_mem (by simpa using ⟨hS (s4 (List.ne_nil_of_mem hc)).1, hS s2⟩)) c
    by_cases hc : s.toList = []
    · exact emp _ (by rw [hc]; rfl)
    · exact all hc _
  refine ⟨zero, succ, fun l => ?_, ops, prs, fun bs => ?_,
    fun bs i => ?_, fun bs => ?_, fun s => (str s subset_rfl).2, fun w ls e he => ?_⟩
  · cases l with
    | nat n =>
      cases n with
      | zero =>
        refine .of_typed zero (fun x hx => by cases hx) fun w hw => ?_
        rw [lit_consts Φ _ (Φ.plain_expand _).2.1] at hw
        exact hw
      | succ n =>
        have hc : Nums B ((Tree.lit (.nat (n + 1))).consts Φ) := by
          refine ⟨hB.lawful, zero, succ, fun w hw => ?_⟩
          have h0 : ∀ n, Φ.home `Nat.zero ∈ (natTree n).consts Φ := fun n => by
            induction n <;> simp_all [natTree, Tree.consts]
          rw [lit_consts Φ _ (Φ.plain_expand _).2.1] at hw
          rintro _ (rfl | rfl)
          · exact hw _ (h0 (n + 1))
          · exact hw _ (by simp [Table.expand, natTree, Tree.consts])
        exact (hc.nat_tree (n + 1)).ty (hc.num (n + 1))
    | bytes bs => exact (bytes_typed H hB (one (mk bs)) fun h => one (byte bs h)).bytes
    | str s => exact (str s subset_rfl).1
  · have sub : (bytesLit bs).consts Φ ⊆ (sizeOfBytes (bytesLit bs)).consts Φ :=
      Set.subset_union_right
    exact size_value H hB (.of_mem (by simp [Tree.consts])) (one (sub (mk bs))) fun h => one (sub (byte bs h))
  · have sub : (bytesLit bs).consts Φ ⊆ (op₂ `ByteArray.getAsNat! (bytesLit bs) (num i)).consts Φ :=
      Set.subset_union_right.trans Set.subset_union_left
    exact get_value H hB hO (.of_mem (by simp [Tree.consts])) (one (sub (mk bs))) (fun h => one (sub (byte bs h))) i
  · have := duties_byte H
    simp only [byteDuties, List.forall_mem_append, List.forall_mem_cons] at this
    have hS := one (mk bs)
    row [bytesTree] using (hS.cv this.2.2.1).inst (Us := []) [Tree.list u8 (bs.map Tree.byte)]
      (by simpa [Tree.sub, at_] using (bytes_typed H hB hS fun h => one (byte bs h)).list)
  · have hd := w.declares_of_tr (t := .const `Bool.true ls) rfl he
    obtain ⟨e', _, h6, -⟩ := h3 w ⟨by rw [homes_one]; simpa [Tree.consts] using hd, by simp⟩
    exact List.eq_nil_of_length_eq_zero (tr_const_length he h6)

theorem native_steps (hB : B.Laws) (h : Certs B) :
    (∀ l, Typed B (.lit l) (litType l)) ∧ (∀ a r, NativeStep a r → Red B a r) ∧
      ∀ (w : World B) ls e, w.tr (.const `Bool.true ls) = some e → ls = [] :=
  let N := h.names hB
  ⟨N.lit_typed hB.lawful, fun _ _ => N.native_red hB.lawful, N.boolTrue⟩

end Soulgem
