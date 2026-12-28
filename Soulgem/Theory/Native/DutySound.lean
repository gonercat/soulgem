module

import all Init.Prelude
public import Soulgem.Theory.Native.Duty
public import Soulgem.Theory.Typing.NoFalse
public import Soulgem.Theory.Typing.Close
public import Soulgem.Theory.Typing.Facts
public import Soulgem.Theory.Typing.Literals
public import Soulgem.Theory.Gate.Fixed
public import Soulgem.Theory.Typing.Translate

set_option autoImplicit true

/-! What the list of duties proves: `NameCerts` for the file. -/

@[expose] public section

namespace Soulgem

open Tree

variable {Φ : Table} {B : Judge Φ} [B.Lawful] {S : Set Name}

def Sees (B : Judge Φ) (S : Set Name) (cs : List Name) : Prop :=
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
    (hd : ∀ x ∈ A.consts Φ, ∃ d ∈ ds, Φ.home d = x) : Always B (.const c []) A := by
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

/-- `K` holds the names of all duties that the values of `c` rest on. -/
def Rests (K : List Name → Prop) (c : Name) : Prop := ∀ a ∈ closure c, K [a]

theorem mem_fnList (j : Fn) : j ∈ fnList := by cases j <;> first | decide | (rename_i o; cases o <;> decide)

theorem closure_self : ∀ c ∈ [`Nat.ble, `Nat.beq] ++ fnList.map Fn.start, c ∈ closure c := by decide +kernel

theorem closure_uses : ∀ c ∈ [`Nat.ble, `Nat.beq] ++ fnList.map Fn.start, ∀ a ∈ usesOf c, ∀ b ∈ a :: closure a, b ∈ closure c := by
  decide +kernel

section
variable {K : List Name → Prop}

theorem Rests.own {j : Fn} (h : Rests K j.start) : K [j.start] :=
  h _ (closure_self _ (List.mem_append_right _ (List.mem_map_of_mem (mem_fnList j))))

theorem Rests.uses {j : Fn} (h : Rests K j.start) {a : Name} (ha : a ∈ j.needs) : K [a] ∧ Rests K a := by
  have u : a ∈ usesOf j.start := List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨j, List.mem_filter.mpr ⟨mem_fnList j, decide_eq_true rfl⟩, ha⟩)
  have := closure_uses _ (List.mem_append_right _ (List.mem_map_of_mem (mem_fnList j))) a u
  exact ⟨h _ (this _ (.head _)), fun b hb => h b (this b (.tail _ hb))⟩

theorem Rests.test {le : Bool} (h : Rests K (if le then `Nat.ble else `Nat.beq)) :
    K [if le then `Nat.ble else `Nat.beq] ∧ K [`Nat.zero] ∧ K [`Nat.succ] := by
  cases le
  · exact ⟨h _ (closure_self _ (.tail _ (.head _))), h _ (closure_uses `Nat.beq (.tail _ (.head _)) `Nat.zero (by decide) _ (.head _)),
      h _ (closure_uses `Nat.beq (.tail _ (.head _)) `Nat.succ (by decide) _ (.head _))⟩
  · exact ⟨h _ (closure_self _ (.head _)), h _ (closure_uses `Nat.ble (.head _) `Nat.zero (by decide) _ (.head _)),
      h _ (closure_uses `Nat.ble (.head _) `Nat.succ (by decide) _ (.head _))⟩

end

def Runs (B : Judge Φ) (K : List Name → Prop) (S : Set Name) (j : Fn) : Prop :=
  (∃ w : World B, w.Declares S) ∧ Sees B S [j.start] ∧ Rests K j.start

@[simp] theorem Tree.list_sub (A : Tree) (l : List Tree) (s : Nat × Tree → Tree) :
    (list A l).sub s = list (A.sub s) (l.map (·.sub s)) := by
  induction l <;> simp_all [Tree.list, Tree.sub]

theorem byte_num (hc : Nums B S) (n : Nat) :
    Rw B S [] (byteOf (num n)) (.app (.const `UInt8.ofNat []) (natTree n)) :=
  .app (.refl _) (.of (hc.nat_tree n).symm)

structure BytesTy (B : Judge Φ) (S : Set Name) (bs : List UInt8) : Prop where
  byte : ∀ b ∈ bs, NTy B S [] (Tree.byte b) u8
  list : NTy B S [] (Tree.list u8 (bs.map Tree.byte)) (listOf u8)
  bytes : NTy B S [] (bytesTree bs) bytes

section
variable {once : Bool} {O : Holes} {K : List Name → Prop} (H : ∀ d ∈ duties O once, K d.of → d.Holds B)
include H

theorem duties_row (j : Fn) (h : K [j.start]) : ∀ d ∈ rowDuties O j, d.Holds B := fun d hd => H d (by
  have := List.mem_flatMap.mpr ⟨j, mem_fnList j, hd⟩
  simp [duties, this]) (by
  rcases List.mem_cons.mp hd with rfl | hd
  · exact h
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hd; exact h)
theorem duties_test (le : Bool) (h : K [if le then `Nat.ble else `Nat.beq]) : ∀ d ∈ testDuties le, d.Holds B :=
  fun d hd => H d (by cases le <;> simp [duties, hd]) (by
    simp only [testDuties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact h)

theorem zero_typed (h : K [`Nat.zero]) : Always B zero nat :=
  typed_const rfl (H ⟨[`Nat.zero], [], .uses [`Nat]⟩ (by simp [duties, baseDuties]) h)
    (H ⟨[`Nat.zero], [], .ty zero nat⟩ (by simp [duties, baseDuties]) h) (by simp [Tree.consts])

theorem succ_typed (h : K [`Nat.succ]) : Always B (.const `Nat.succ []) (.pi nat nat) :=
  typed_const (by simp [Tree.atoms]) (H ⟨[`Nat.succ], [], .uses [`Nat]⟩ (by simp [duties, baseDuties]) h)
    (H ⟨[`Nat.succ], [], .ty (.const `Nat.succ []) (.pi nat nat)⟩ (by simp [duties, baseDuties]) h) (by simp [Tree.consts])

theorem nums_of (hB : B.Facts) (h0 : K [`Nat.zero]) (h1 : K [`Nat.succ]) (hS : Sees B S [`Nat.zero, `Nat.succ]) : Nums B S := by
  refine ⟨hB, zero_typed H h0, succ_typed H h1, fun w hw c hc => hS w hw c ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨_, by simp, rfl⟩
  · exact ⟨_, by simp, rfl⟩

theorem lt_of (hO : O.Ok) {c : Name} (hc : c ∈ loopNames) (h : K [c]) (hS : Sees B S [c]) : LtCert B S (O 0) (O 1) (O 2) := by
  have := fun d (hd : d ∈ orderDuties O c) => H d (by have := List.mem_flatMap.mpr ⟨c, hc, hd⟩; simp [duties, this])
  simp only [orderDuties, List.forall_mem_cons] at this
  exact ⟨⟨(hO 0 (by decide)).1, (hO 1 (by decide)).1, (hO 2 (by decide)).1⟩, hS.ty (this.1 h), hS.ty (this.2.1 h)⟩

theorem test_value (hB : B.Facts) {le : Bool} (hK : Rests K (if le then `Nat.ble else `Nat.beq))
    (hS : Sees B S [if le then `Nat.ble else `Nat.beq]) :
    Bool₂ B S (.const (if le then `Nat.ble else `Nat.beq) []) (Cmp.fn le) := by
  obtain ⟨k0, k1, k2⟩ := hK.test
  have := duties_test H le k0
  simp only [testDuties, List.forall_mem_cons] at this
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := this
  refine CmpCert.value (zz := true) (zs := le) (sz := false)
    ⟨rfl, hS.cv h1, hS.cv h2, hS.cv h3, hS.cv h4⟩ (nums_of H hB k1 k2 (hS.uses h0))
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
theorem term_flat (hO : O.Ok) (j : Fn) : (term O j).flat = true := by
  have wrap {i : Nat} (hi : i < 9) {as : List Tree} (h : ∀ a ∈ as, a.flat = true) : (idN ((O i).apps as)).flat = true := by
    simp only [idN, flat, Bool.and_eq_true]
    exact ⟨rfl, flat_apps _ _ (flat_of_closed (hO i hi).1) h⟩
  cases j with
  | divGo | modGo | gcdGo => exact wrap (by decide) (by simp [flat, atomFree])
  | bitGo o => exact wrap (by cases o <;> decide) (by simp [flat, atomFree])
  | _ => rfl

theorem test_nums (hB : B.Facts) (le : Bool) (hK : Rests K (if le then `Nat.ble else `Nat.beq))
    (h0 : Sees B S [if le then `Nat.ble else `Nat.beq]) : Nums B S := by
  obtain ⟨k0, k1, k2⟩ := hK.test
  have := duties_test H le k0
  simp only [testDuties, List.forall_mem_cons] at this
  exact nums_of H hB k1 k2 (h0.uses this.1)

theorem cond_of (hB : B.Facts) (o : Test) (a b : Tree) (hK : Rests K o.name)
    (hne : ∃ w : World B, w.Declares ((op₂ o.name a b).consts Φ)) :
    CondIn B (term O) (Runs B K) ((op₂ o.name a b).consts Φ) o := by
  have h0 : Sees B ((op₂ o.name a b).consts Φ) [o.name] := .of_mem (by simp [Tree.consts])
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases o with
    | ble => exact test_nums H hB true hK h0
    | beq => exact test_nums H hB false hK h0
    | mod =>
      have hK : Rests K (Fn.start .mod) := hK
      have h0 : Sees B _ [Fn.start .mod] := h0
      have k1 : K [`Nat.zero] := (hK.uses (by simp [Fn.needs])).1
      have k2 : K [`Nat.succ] := (hK.uses (by simp [Fn.needs])).1
      have := duties_row H .mod hK.own
      simp only [rowDuties, List.forall_mem_cons] at this
      exact nums_of H hB k1 k2 ((h0.uses this.1).mono (by simp [Fn.needs]))
  · rintro rfl; exact test_value H hB (le := true) hK h0
  · rintro rfl; exact test_value H hB (le := false) hK h0
  · rintro rfl; exact ⟨hne, h0, hK⟩

omit H in
theorem hyps_loop : ∀ j ∈ fnList, ∀ r ∈ j.rows, r.hs ≠ [] → j.start ∈ loopNames := by decide +kernel

theorem rows_of (hO : O.Ok) (hB : B.Facts) : Rows B (O 0) (O 1) (O 2) (term O) (Runs B K) := by
  have key {S} (j : Fn) (hj : Runs B K S j) : Sees B S j.needs := by
    have := duties_row H j hj.2.2.own
    simp only [rowDuties, List.forall_mem_cons] at this
    exact hj.2.1.uses this.1
  have mem (j : Fn) (r : NRow) (hr : r ∈ j.rows) (c : Name) (hc : c ∈ r.needs) : c ∈ j.needs :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hc⟩)
  exact {
    nums := fun {S j} hj => nums_of H hB (hj.2.2.uses (.head _)).1 (hj.2.2.uses (.tail _ (.head _))).1
      ((key _ hj).mono (by simp [Fn.needs]))
    flat := fun _ => term_flat hO _
    rows := fun {S j} hj r hr => by
      have := duties_row H j hj.2.2.own
      simp only [rowDuties, List.forall_mem_cons] at this
      exact this.2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩) S hj.2.1
    fns := fun {S j} hj r hr t ht x hx => by
      have m := mem j r hr x.start (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨x, hx, rfl⟩⟩))
      exact ⟨hj.1, (key j hj).mono (by simpa using m), (hj.2.2.uses m).2⟩
    order := fun {S j} hj r hr hs => lt_of H hO (hyps_loop j (mem_fnList j) r hr hs) hj.2.2.own hj.2.1
    conds := fun hj r hr e he a b hne => cond_of H hB e.op a b
      (hj.2.2.uses (mem _ r hr _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)))).2 hne
    lt := (hO 0 (by decide)).1
    modT := rfl }

theorem op_value (hO : O.Ok) (hB : B.Facts) {j : Fn} (hj : j.hyps = 0) (hs : term O j = op₂ j.start x y)
    (hK : Rests K j.start) (hS : Sees B S [j.start]) : Num₂ B S (.const j.start []) fun a b => j.val a b 0 := by
  refine fun a b => .of_some fun hne => ?_
  have := (rows_of H hO hB).good S j a b 0 ⟨hne, hS, hK⟩ (by simp [hj]) (.sort .zero) (.sort .zero)
    (by simp [hj]) (by simp [hj])
  rw [hs] at this
  simpa [Tree.sub, at_] using this

theorem ops_value (hO : O.Ok) (hB : B.Facts) {c : Name} (hK : Rests K c) :
    (∀ f, (c, f) ∈ natOps → Num₂ B {Φ.home c} (.const c []) f) ∧
      ∀ f, (c, f) ∈ natPreds → Bool₂ B {Φ.home c} (.const c []) f := by
  have see (c : Name) : Sees B {Φ.home c} [c] := .of_mem (by simp)
  constructor
  · intro f hc
    have bit (o : BitOp) (hK : Rests K o.name) (g : Nat → Nat → Nat) (h : ∀ a b, Nat.bitwise o.fn a b = g a b) :
        Num₂ B {Φ.home o.name} (.const o.name []) g := fun a b =>
      h a b ▸ op_value H hO hB (j := .bit o) rfl rfl hK (see _) a b
    simp only [natOps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact op_value H hO hB (j := .add) rfl rfl hK (see _)
    · exact op_value H hO hB (j := .sub) rfl rfl hK (see _)
    · exact op_value H hO hB (j := .mul) rfl rfl hK (see _)
    · exact op_value H hO hB (j := .pow) rfl rfl hK (see _)
    · exact op_value H hO hB (j := .gcd) rfl rfl hK (see _)
    · exact op_value H hO hB (j := .mod) rfl rfl hK (see _)
    · exact op_value H hO hB (j := .div) rfl rfl hK (see _)
    · exact bit .land hK _ fun a b => Nat.eq_of_testBit_eq fun i => by simp [BitOp.fn, Nat.testBit_bitwise]
    · exact bit .lor hK _ fun a b => Nat.eq_of_testBit_eq fun i => by simp [BitOp.fn, Nat.testBit_bitwise]
    · exact bit .xor hK _ fun a b => Nat.eq_of_testBit_eq fun i => by simp [BitOp.fn, Nat.testBit_bitwise]
    · exact op_value H hO hB (j := .shl) rfl rfl hK (see _)
    · exact op_value H hO hB (j := .shr) rfl rfl hK (see _)
  · intro f hc
    simp only [natPreds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact test_value H hB (le := false) hK (see _)
    · exact test_value H hB (le := true) hK (see _)

end

/-- `K` holds all that literals rest on. -/
def Texts (K : List Name → Prop) : Prop := ∀ ns ∈ textKeys, K ns

section
variable {K : List Name → Prop} (T : Texts K)
include T

theorem Texts.op {c : Name} (h : c ∈ [`Nat.add, `Nat.div, `Nat.mod, `Nat.pow]) : Rests K c := fun a ha =>
  T _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, mem_nameSet.mpr (List.mem_flatMap.mpr ⟨c, h, ha⟩), rfl⟩))

theorem Texts.ble : Rests K `Nat.ble := ((T.op (c := `Nat.mod) (by decide)).uses (j := .mod) (by decide)).2
theorem Texts.zero : K [`Nat.zero] := ((T.op (c := `Nat.mod) (by decide)).uses (j := .mod) (.head _)).1
theorem Texts.succ : K [`Nat.succ] := ((T.op (c := `Nat.mod) (by decide)).uses (j := .mod) (.tail _ (.head _))).1

end

section
variable {once : Bool} {O : Holes} {K : List Name → Prop} (H : ∀ d ∈ duties O once, K d.of → d.Holds B) (T : Texts K)
include H T

theorem duties_text (ds : List Duty) (h : ∀ d ∈ ds, d ∈ duties O once) (hk : (ds.all fun d => decide (d.of ∈ textKeys)) = true) :
    ∀ d ∈ ds, d.Holds B := fun d hd => H d (h d hd) (T _ (of_decide_eq_true (List.all_eq_true.mp hk d hd)))

theorem duties_byte : ∀ d ∈ byteDuties, d.Holds B := duties_text H T _ (fun d h => by simp [duties, h]) (by decide +kernel)
theorem duties_size : ∀ d ∈ sizeDuties, d.Holds B := duties_text H T _ (fun d h => by simp [duties, h]) (by decide +kernel)
theorem duties_get : ∀ d ∈ getDuties, d.Holds B := duties_text H T _ (fun d h => by simp [duties, h]) (by decide +kernel)
theorem duties_array : ∀ d ∈ arrayDuties once, d.Holds B :=
  duties_text H T _ (fun d h => by simp [duties, h]) (by cases once <;> decide +kernel)
theorem duties_str : ∀ d ∈ strDuties, d.Holds B := duties_text H T _ (fun d h => by simp [duties, h]) (by decide +kernel)
theorem duties_char : ∀ d ∈ charDuties O, d.Holds B := fun d h => H d (by simp [duties, h]) (T _ (by
  have : d.of = [`Char.ofNat, `String.ofList] := by
    simp only [charDuties, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at h
    rcases h with (rfl | rfl) | ⟨r, -, rfl⟩ <;> rfl
  rw [this]; simp [textKeys]))

end

theorem list_ty {cs : List Name} {A : Tree} (hA : A.atoms = ∅) (hS : Sees B S cs)
    (h : ∀ d ∈ listDuties cs A, d.Holds B) : ListTy B S A := by
  simp only [listDuties, List.forall_mem_cons] at h
  exact ⟨hA, hS.ty h.1, hS.ty h.2.1⟩

section
variable {once : Bool} {O : Holes} {K : List Name → Prop} (H : ∀ d ∈ duties O once, K d.of → d.Holds B) (T : Texts K) (hB : B.Facts)
include H T

include hB in
theorem byte_typed (hS : Sees B S [`UInt8.ofNat]) (b : UInt8) : NTy B S [] (Tree.byte b) u8 := by
  have := duties_byte H T
  simp only [byteDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨-, -, -, h0, h, -⟩ := this
  have hc := nums_of H hB T.zero T.succ (hS.uses h0)
  have h1 : NTy B S [] (byteOf (num b.toNat)) u8 := by
    row [] using (hS.ty h).inst (Us := []) [num b.toNat] (by simpa [Tree.sub] using hc.num b.toNat)
  exact (h1.refl.rw (byte_num hc _)).symm.ty h1

theorem u8_list (hS : Sees B S [`ByteArray.mk]) : ListTy B S u8 := by
  have := duties_byte H T
  simp only [byteDuties, List.forall_mem_append] at this
  exact list_ty rfl hS this.1

include hB in
theorem bytes_typed (hS : Sees B S [`ByteArray.mk]) {bs : List UInt8}
    (hb : bs ≠ [] → Sees B S [`UInt8.ofNat]) : BytesTy B S bs := by
  have h0 : ∀ b ∈ bs, NTy B S [] (Tree.byte b) u8 := fun b h =>
    byte_typed H T hB (hb (List.ne_nil_of_mem h)) b
  have := duties_byte H T
  simp only [byteDuties, List.forall_mem_append, List.forall_mem_cons] at this
  have h1 := (u8_list H T hS).list (l := bs.map Tree.byte) (by simpa using h0)
  refine ⟨h0, h1, ?_⟩
  row [bytesTree] using (hS.ty this.2.1).inst (Us := []) [Tree.list u8 (bs.map Tree.byte)]
    (by simpa [Tree.sub, at_] using h1)

include hB in
theorem size_value (hS : Sees B S [`ByteArray.size]) (hS' : Sees B S [`ByteArray.mk])
    {bs : List UInt8} (hb : bs ≠ [] → Sees B S [`UInt8.ofNat]) :
    Cv B S [] (Tree.size (bytesTree bs)) (num bs.length) := by
  have ht := fun {l : List UInt8} (h : l ≠ [] → Sees B S [`UInt8.ofNat]) =>
    bytes_typed H T hB hS' h
  have := duties_size H T
  simp only [sizeDuties, List.forall_mem_cons] at this
  obtain ⟨h0, h1, h2, -⟩ := this
  have hc := nums_of H hB T.zero T.succ (hS.uses h0)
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
    bytes_typed H T hB hS' h
  have := duties_get H T
  simp only [getDuties, List.forall_mem_cons] at this
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := this
  have hc := nums_of H hB T.zero T.succ (hS.uses h0)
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
      have ep := ((ops_value H hO hB (T.op (by decide))).1 (· ^ ·) (by simp [natOps] : (`Nat.pow, (· ^ ·)) ∈ natOps) 2 8).within ((hT.uses h2).home (by simp))
      have em := ((ops_value H hO hB (T.op (by decide))).1 (· % ·) (by simp [natOps] : (`Nat.mod, (· % ·)) ∈ natOps) b.toNat (2 ^ 8)).within ((hT.uses h2).home (by simp))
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

theorem char_value {once : Bool} {O : Holes} {K : List Name → Prop} (H : ∀ d ∈ duties O once, K d.of → d.Holds B) (T : Texts K) (hO : O.Ok) (hB : B.Facts)
    (hS : Sees B S [`Char.ofNat, `String.ofList])
    (c : Char) : NTy B S [] (charTree c) char ∧ Cv B S [] (charBytes (charTree c))
      (Tree.list u8 ((String.utf8EncodeChar c).map Tree.byte)) := by
  have := duties_char H T
  simp only [charDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨⟨h0, h2, -⟩, h3⟩ := this
  have hR := hS.uses h0
  have hc := nums_of H hB T.zero T.succ (hR.mono (by simp))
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
    have hf : ∀ j ∈ t.fns, Runs B K S j := fun j hj => ⟨hn, hR.mono (by
      rcases (wf.1 t ht).2 j hj with rfl | rfl | rfl <;> simp [Fn.start]), T.op (by
      rcases (wf.1 t ht).2 j hj with rfl | rfl | rfl <;> decide)⟩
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
      have hC := cond_of H hB q.op _ _ (ho ▸ T.ble) ⟨w, hw.1⟩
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
variable {once : Bool} {O : Holes} {K : List Name → Prop} (H : ∀ d ∈ duties O once, K d.of → d.Holds B) (T : Texts K) (hS : Sees B S strNames)
include H T hS

theorem append_value {as bs : List UInt8} (ha : ∀ b ∈ as, NTy B S [] (Tree.byte b) u8)
    (hb : NTy B S [] (Tree.list u8 (bs.map Tree.byte)) (listOf u8))
    (hl : ListTy B S u8) : Cv B S []
      (append8 (Tree.list u8 (as.map Tree.byte)) (Tree.list u8 (bs.map Tree.byte)))
      (Tree.list u8 ((as ++ bs).map Tree.byte)) := by
  have := duties_str H T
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
    (ht : ∀ as, BytesTy B S as)
    (he : Cv B S [] (flat8 l) (Tree.list u8 (bs.map Tree.byte))) :
    Cv B S [] (utf8 l) (bytesTree bs) := by
  have h := duties_array H T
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
  have concat : ∀ (as : List UInt8) (b : UInt8), Cv B S []
      (concat8 (Tree.list u8 (as.map Tree.byte)) (Tree.byte b))
      (Tree.list u8 ((as ++ [b]).map Tree.byte)) := by
    intro as b
    have hb := (ht [b]).byte b (by simp)
    induction as with
    | nil => row [Tree.list] using (hS.cv c0).inst (Us := []) [Tree.byte b] (by simpa [Tree.sub, at_] using hb)
    | cons a as ih =>
      refine Cv.rw ?_ (.app (.refl _) (.of ih))
      row [Tree.list] using (hS.cv c1).inst (Us := [])
        [Tree.byte a, Tree.list u8 (as.map Tree.byte), Tree.byte b]
        (by simpa [Tree.sub, at_] using ⟨(ht [a]).byte a (by simp), (ht as).list, hb⟩)
  have loop : ∀ xs as : List UInt8, Cv B S []
      (loop8 (Tree.list u8 (xs.map Tree.byte)) (bytesTree as)) (bytesTree (as ++ xs)) := by
    intro xs
    induction xs with
    | nil =>
      intro as
      row [Tree.list] using (hS.cv r0).inst (Us := []) [bytesTree as]
        (by simpa [Tree.sub, at_] using (ht as).bytes)
    | cons x xs ih =>
      intro as
      have e : Cv B S [] (loop8 (Tree.list u8 ((x :: xs).map Tree.byte)) (bytesTree as))
          (loop8 (Tree.list u8 (xs.map Tree.byte))
            (mkBytes (concat8 (Tree.list u8 (as.map Tree.byte)) (Tree.byte x)))) := by
        row [Tree.list, bytesTree] using (hS.cv r1).inst (Us := [])
          [Tree.byte x, Tree.list u8 (xs.map Tree.byte), Tree.list u8 (as.map Tree.byte)]
          (by simpa [Tree.sub, at_] using ⟨(ht [x]).byte x (by simp), (ht xs).list, (ht as).list⟩)
      have e2 := (e.rw (.app (.refl _) (.app (.refl _) (.app (.refl _) (.of (concat as x)))))).trans (ih (as ++ [x]))
      simpa using e2
  have e : Cv B S [] (utf8 l) (loop8 (flat8 l) (mkBytes (nil u8))) := by
    row [] using (hS.cv r).inst (Us := []) [l] (by simpa [Tree.sub, at_] using hl)
  exact (e.rw (.app (.app (.refl _) (.of he)) (.refl _))).trans
    (loop bs [])

theorem encode_value {cs : List Char} (hu : ListTy B S u8)
    (ht : ∀ as, BytesTy B S as)
    (hc : ∀ c ∈ cs, NTy B S [] (charTree c) char ∧ Cv B S [] (charBytes (charTree c))
      (Tree.list u8 ((String.utf8EncodeChar c).map Tree.byte))) :
    Cv B S [] (flat8 (Tree.list char (cs.map charTree)))
      (Tree.list u8 ((utf8Of cs).map Tree.byte)) := by
  have := duties_str H T
  simp only [strDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨g1, r1, r2, -⟩ := this
  induction cs with
  | nil => exact hS.cv r1
  | cons c cs ih =>
    rw [List.forall_mem_cons] at hc
    have hl := (list_ty rfl hS g1).list (l := cs.map charTree)
      (by simpa using fun c h => (hc.2 c h).1)
    have e : Cv B S [] (flat8 (Tree.list char ((c :: cs).map charTree)))
        (append8 (charBytes (charTree c)) (flat8 (Tree.list char (cs.map charTree)))) := by
      row [Tree.list] using (hS.cv r2).inst (Us := [])
        [charTree c, Tree.list char (cs.map charTree)]
        (by simpa [Tree.sub, at_] using ⟨hc.1.1, hl⟩)
    exact (e.rw (.app (.app (.refl _) (.of hc.1.2)) (.of (ih hc.2)))).trans
      (append_value H T hS (ht _).byte (ht _).list hu)

theorem str_value {cs : List Char} (hu : ListTy B S u8) (ht : ∀ as, BytesTy B S as)
    (hc : ∀ c ∈ cs, NTy B S [] (charTree c) char ∧ Cv B S [] (charBytes (charTree c))
      (Tree.list u8 ((String.utf8EncodeChar c).map Tree.byte))) :
    NTy B S [] (strTree cs) str ∧ Cv B S [] (.proj `String 0 (strTree cs)) (bytesTree (utf8Of cs)) := by
  have he := encode_value H T hS hu ht hc
  have := duties_str H T
  simp only [strDuties, List.forall_mem_append, List.forall_mem_cons] at this
  obtain ⟨g1, -, -, -, -, g2, g3, -⟩ := this
  have hl := (list_ty rfl hS g1).list (l := cs.map charTree)
    (by simpa using fun c h => (hc c h).1)
  have e : Cv B S [] (.proj `String 0 (strTree cs)) (utf8 (Tree.list char (cs.map charTree))) := by
    row [strTree] using (hS.cv g3).inst (Us := []) [Tree.list char (cs.map charTree)] (by simpa [Tree.sub, at_] using hl)
  refine ⟨?_, e.trans (array_value H T hS hl ht he)⟩
  row [strTree] using (hS.ty g2).inst (Us := []) [Tree.list char (cs.map charTree)] (by simpa [Tree.sub, at_] using hl)

end

theorem Certs.ops {K : List Name → Prop} (hB : B.Facts) (h : Certs B K) {c : Name} (hK : Rests K c) :
    (∀ f, (c, f) ∈ natOps → Num₂ B {Φ.home c} (.const c []) f) ∧
      ∀ f, (c, f) ∈ natPreds → Bool₂ B {Φ.home c} (.const c []) f :=
  let ⟨_, _, hO, H⟩ := h
  ops_value H hO hB hK

theorem Certs.names {K : List Name → Prop} (hB : B.Facts) (h : Certs B K) (T : Texts K) : NameCerts B := by
  obtain ⟨O, once, hO, H⟩ := h
  have zero := zero_typed H T.zero
  have succ := succ_typed H T.succ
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
  have str (s : String) : NTy B ((Tree.lit (.str s)).consts Φ) [] (strTree s.toList) Tree.str ∧
      Cv B ((Tree.lit (.str s)).consts Φ) [] (.proj `String 0 (strTree s.toList)) (bytesTree (utf8Of s.toList)) := by
    have hs : Φ.home `String.ofList ∈ (Tree.lit (.str s)).consts Φ := by
      rw [lit_consts Φ _ (Φ.plain_expand _).2.1]; simp [Table.expand, strTree, Tree.consts]
    have hT : Sees B ((Tree.lit (.str s)).consts Φ) strNames := one hs
    have := duties_str H T
    simp only [strDuties, List.forall_mem_append, List.forall_mem_cons] at this
    have hb := hT.uses this.2.2.2.2.2.2.2.1
    have h1 : Sees B ((Tree.lit (.str s)).consts Φ) [`ByteArray.mk] := hb.mono (by simp)
    refine str_value H T hT (u8_list H T h1) (fun as => bytes_typed H T hB h1 fun _ => hb.mono (by simp)) fun c hc => char_value H T hO hB (.of_mem ?_) c
    have : Φ.home `Char.ofNat ∈ (Tree.lit (.str s)).consts Φ := by
      rw [lit_consts Φ _ (Φ.plain_expand _).2.1, Table.expand]
      generalize s.toList = cs at hc
      cases cs with
      | nil => cases hc
      | cons c cs => simp [strTree, Tree.consts, Tree.list]
    simpa using ⟨this, hs⟩
  refine ⟨fun l => ?_, fun bs => ?_,
    fun bs i => ?_, fun bs => ?_, fun s => (str s).2⟩
  · cases l with
    | nat n =>
      cases n with
      | zero =>
        refine .of_always zero (fun x hx => by cases hx) fun w hw => ?_
        rw [lit_consts Φ _ (Φ.plain_expand _).2.1] at hw
        exact hw
      | succ n =>
        have hc : Nums B ((Tree.lit (.nat (n + 1))).consts Φ) := by
          refine ⟨hB, zero, succ, fun w hw => ?_⟩
          have h0 : ∀ n, Φ.home `Nat.zero ∈ (natTree n).consts Φ := fun n => by
            induction n <;> simp_all [natTree, Tree.consts]
          rw [lit_consts Φ _ (Φ.plain_expand _).2.1] at hw
          rintro _ (rfl | rfl)
          · exact hw _ (h0 (n + 1))
          · exact hw _ (by simp [Table.expand, natTree, Tree.consts])
        exact (hc.nat_tree (n + 1)).ty (hc.num (n + 1))
    | bytes bs => exact (bytes_typed H T hB (one (mk bs)) fun h => one (byte bs h)).bytes
    | str s => exact (str s).1
  · have sub : (bytesLit bs).consts Φ ⊆ (sizeOfBytes (bytesLit bs)).consts Φ :=
      Set.subset_union_right
    exact size_value H T hB (.of_mem (by simp [Tree.consts])) (one (sub (mk bs))) fun h => one (sub (byte bs h))
  · have sub : (bytesLit bs).consts Φ ⊆ (op₂ `ByteArray.getAsNat! (bytesLit bs) (num i)).consts Φ :=
      Set.subset_union_right.trans Set.subset_union_left
    exact get_value H T hB hO (.of_mem (by simp [Tree.consts])) (one (sub (mk bs))) (fun h => one (sub (byte bs h))) i
  · have := duties_byte H T
    simp only [byteDuties, List.forall_mem_append, List.forall_mem_cons] at this
    have hS := one (mk bs)
    row [bytesTree] using (hS.cv this.2.2.1).inst (Us := []) [Tree.list u8 (bs.map Tree.byte)]
      (by simpa [Tree.sub, at_] using (bytes_typed H T hB hS fun h => one (byte bs h)).list)

end Soulgem
