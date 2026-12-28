module

public import Soulgem.Checker.Gate.Place

@[expose] public section

namespace Soulgem.GateR

open R
open GateW (namesAt LevelAt LevelsAt TermAt ConstAt ConstsAt StatedAt DeclAt TypeAt CtorAt RuleAt RecAt Each kind
  rawKind bits quotCode)

abbrev V (M : Mem) : RO.Scr := RO.arrays arrays M
abbrev C (M : Mem) : RO.Mem := RO.cols cols M

variable {M : Mem} {w : Nat → Tree} {ds : List Decl}

theorem word_eq {w : RO.Word} {k : Nat} (hk : k < 2 ^ 32) (h : w.toNat = k) : w = .ofNat 32 k :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk])

theorem rd_congr (c : Col) {i j : Nat} (h : i % 2 ^ 32 = j % 2 ^ 32) : rd M c i = rd M c j := by
  simp only [rd, h]

theorem V_toNat (a : Nat) (j : RO.Word) :
    (V M a j).toNat = (arrays a).eval M (fun _ => j.toNat) % 2 ^ 32 := by
  simp only [V, RO.arrays, BitVec.toNat_ofNat]

theorem C_toNat (c : RO.Col) (e : RO.Word) :
    (C M c e).toNat = (cols c).eval M (fun _ => e.toNat) % 2 ^ 32 := by
  simp only [C, RO.cols, BitVec.toNat_ofNat]

theorem cell_eval (c : Col) {s k : Nat} (hs : s ≤ 4) (hk : k < 16) (j : RO.Word) :
    (cell c s k).eval M (fun _ => j.toNat) = rd M c (2 ^ s * j.toNat + k) := by
  have h1 : 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hs
  have h2 := j.isLt
  have h3 : j.toNat * 2 ^ s ≤ 2 ^ 32 * 2 ^ 4 := Nat.mul_le_mul (Nat.le_of_lt h2) h1
  simp only [cell, Exp.eval, i, n]
  rw [Nat.mod_eq_of_lt (a := j.toNat * 2 ^ s) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

theorem gc_eval {k : Nat} (hk : k < 16) (j : RO.Word) :
    (cell .gc 4 k).eval M (fun _ => j.toNat) = gcAt M j.toNat k := cell_eval _ (by decide) hk j
theorem gd_eval {k : Nat} (hk : k < 16) (j : RO.Word) :
    (cell .gd 3 k).eval M (fun _ => j.toNat) = gdAt M j.toNat k := cell_eval _ (by decide) hk j
theorem gr_eval {k : Nat} (hk : k < 16) (j : RO.Word) :
    (cell .gr 2 k).eval M (fun _ => j.toNat) = grAt M j.toNat k := cell_eval _ (by decide) hk j

theorem gc_lt (j k : Nat) : gcAt M j k < 2 ^ 32 := rd_lt M .gc _
theorem gd_lt (j k : Nat) : gdAt M j k < 2 ^ 32 := rd_lt M .gd _
theorem gr_lt (j k : Nat) : grAt M j k < 2 ^ 32 := rd_lt M .gr _
theorem dw_lt (o : Nat) : rd M .dw o < 2 ^ 32 := rd_lt M .dw _
theorem nm_lt (o : Nat) : rd M .nm o < 2 ^ 32 := rd_lt M .nm _
theorem nd_lt (e : Nat) : rd M .nd e < 2 ^ 64 := rd_lt M .nd _

section
variable (j : RO.Word)

theorem V_gc {a k : Nat} (h : arrays a = cell .gc 4 k) (hk : k < 16) : (V M a j).toNat = gcAt M j.toNat k := by
  rw [V_toNat, h, gc_eval hk, Nat.mod_eq_of_lt (gc_lt ..)]

theorem V_gd {a k : Nat} (h : arrays a = cell .gd 3 k) (hk : k < 16) : (V M a j).toNat = gdAt M j.toNat k := by
  rw [V_toNat, h, gd_eval hk, Nat.mod_eq_of_lt (gd_lt ..)]

theorem V_gr {a k : Nat} (h : arrays a = cell .gr 2 k) (hk : k < 16) : (V M a j).toNat = grAt M j.toNat k := by
  rw [V_toNat, h, gr_eval hk, Nat.mod_eq_of_lt (gr_lt ..)]

theorem V_start {a k : Nat} (h : arrays a = .add (cell .gc 4 k) (n 1)) (hk : k < 16) :
    (V M a j).toNat = (gcAt M j.toNat k + 1) % 2 ^ 32 := by
  have := gc_lt (M := M) j.toNat k
  rw [V_toNat, h, Exp.eval, gc_eval hk, n, Exp.eval]
  omega

theorem V_count {a k : Nat} (h : arrays a = item (cell .gc 4 k)) (hk : k < 16) :
    (V M a j).toNat = rd M .dw (gcAt M j.toNat k) := by
  rw [V_toNat, h, item, Exp.eval, gc_eval hk, Nat.mod_eq_of_lt (dw_lt _)]

theorem V70 : (V M 70 j).toNat = if flag M j.toNat 0 then 0 else gcAt M j.toNat 1 := by
  have h1 := gc_lt (M := M) j.toNat 1
  have h2 := gc_lt (M := M) j.toNat 10
  rw [V_toNat, show arrays 70 = .mul (cell .gc 4 1) (.low 1 (.add (cell .gc 4 10) (n 1))) from rfl]
  simp only [Exp.eval, gc_eval (show 1 < 16 by decide), gc_eval (show 10 < 16 by decide), n, flag, Nat.testBit_zero,
    decide_eq_true_eq]
  split
  · rw [show (gcAt M j.toNat 10 + 1) % 2 ^ 64 % 2 ^ 1 = 0 by omega]; rfl
  · rw [show (gcAt M j.toNat 10 + 1) % 2 ^ 64 % 2 ^ 1 = 1 by omega]; omega

theorem V73 (hl : lastName M < 2 ^ 30) :
    (V M 73 j).toNat = if rd M .dw j.toNat ≤ lastName M then rd M .dw j.toNat else 0 := by
  have h1 := dw_lt (M := M) j.toNat
  rw [V_toNat, show arrays 73 = name (item i) from rfl]
  simp only [name, item, i, n, Exp.eval, lastName] at hl ⊢
  split
  · rw [show (rd M .dw j.toNat + 2 ^ 64 - (rd M .gl 144 + 1) % 2 ^ 64) % 2 ^ 64 / 2 ^ 63 = 1 by omega]; omega
  · rw [show (rd M .dw j.toNat + 2 ^ 64 - (rd M .gl 144 + 1) % 2 ^ 64) % 2 ^ 64 / 2 ^ 63 = 0 by omega]; rfl

theorem V80 : (V M 80 j).toNat = if j.toNat = 0 then 0 else rd M .rl j.toNat / 2 ^ 62 + 1 := by
  have h1 : rd M .rl j.toNat < 2 ^ 64 := rd_lt M .rl _
  have h2 := j.isLt
  rw [V_toNat, show arrays 80 = .mul positive (.add (.shr 62 (.load .rl i)) (n 1)) from rfl]
  simp only [positive, i, n, Exp.eval]
  split
  · rw [show (j.toNat + (2 ^ 63 - 1)) % 2 ^ 64 / 2 ^ 63 = 0 by omega]; simp
  · rw [show (j.toNat + (2 ^ 63 - 1)) % 2 ^ 64 / 2 ^ 63 = 1 by omega]; omega

theorem V81 : (V M 81 j).toNat = left (rd M .rl j.toNat) := by
  rw [V_toNat, show arrays 81 = .low 31 (.shr 31 (.load .rl i)) from rfl]
  simp only [i, Exp.eval, left]; omega

theorem V82 : (V M 82 j).toNat = right (rd M .rl j.toNat) := by
  rw [V_toNat, show arrays 82 = .low 31 (.load .rl i) from rfl]
  simp only [i, Exp.eval, right]; omega

theorem V83 : (V M 83 j).toNat = (j.toNat + 1) % 2 ^ 32 := by
  have := j.isLt
  rw [V_toNat, show arrays 83 = .add i (n 1) from rfl]
  simp only [i, n, Exp.eval]; omega

theorem V84 : (V M 84 j).toNat = rd M .dw j.toNat := by
  rw [V_toNat, show arrays 84 = item i from rfl]
  simp only [item, i, Exp.eval, Nat.mod_eq_of_lt (dw_lt _)]

theorem V85 : (V M 85 j).toNat = rd M .dw j.toNat := by
  rw [V_toNat, show arrays 85 = item i from rfl]
  simp only [item, i, Exp.eval, Nat.mod_eq_of_lt (dw_lt _)]

theorem V106 (h : gdAt M j.toNat 1 ≤ gdAt M (j.toNat + 1) 1) :
    (V M 106 j).toNat = gdAt M (j.toNat + 1) 1 - gdAt M j.toNat 1 := by
  have h1 := gd_lt (M := M) (j.toNat + 1) 1
  have e : gdAt M j.toNat 9 = gdAt M (j.toNat + 1) 1 := by simp only [gdAt]; congr 1
  rw [V_toNat, show arrays 106 = .sub (cell .gd 3 9) (cell .gd 3 1) from rfl, Exp.eval, gd_eval (by decide),
    gd_eval (by decide), e]
  omega

theorem V119 : (V M 119 j).toNat = rd M .gl (j.toNat + 144) % 2 ^ 32 := by
  have := j.isLt
  rw [V_toNat, show arrays 119 = .load .gl (.add i (n 144)) from rfl]
  simp only [i, n, Exp.eval, Nat.mod_eq_of_lt (show j.toNat + 144 < 2 ^ 64 by omega)]

theorem C_top : (C M .top j).toNat = rd M .nd j.toNat / 2 ^ 62 := by
  have := nd_lt (M := M) j.toNat
  rw [C_toNat]; simp only [cols, i, Exp.eval]; omega
theorem C_tag : (C M .tag j).toNat = rd M .nd j.toNat / 2 ^ 58 := by
  have := nd_lt (M := M) j.toNat
  rw [C_toNat]; simp only [cols, i, Exp.eval]; omega
theorem C_left : (C M .left j).toNat = left (rd M .nd j.toNat) := by
  rw [C_toNat]; simp only [cols, i, Exp.eval, left]; omega
theorem C_right : (C M .right j).toNat = right (rd M .nd j.toNat) := by
  rw [C_toNat]; simp only [cols, i, Exp.eval, right]; omega
theorem C_row : (C M .row j).toNat = row (rd M .nd j.toNat) := by
  rw [C_toNat]; simp only [cols, i, Exp.eval, row]; omega
theorem C_list : (C M .list j).toNat = rd M .nd j.toNat % 2 ^ 27 := by
  rw [C_toNat]; simp only [cols, i, Exp.eval]; omega

end

def spell (s : String) : List Nat := s.toByteArray.data.toList.map (·.toNat)

theorem spelling : GateW.Spelling spell where
  injective s t h := by
    have h := (List.map_inj_right fun _ _ => UInt8.toNat_inj.mp).mp h
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))
  plain s h := by
    have small (c : Char) (hc : c.isAlphanum ∨ c = '_') :
        String.utf8EncodeChar c = [c.toUInt8] ∧ c.toUInt8.toNat = c.toNat := by
      have : c.toNat < 128 := by
        rcases hc with hc | rfl
        · simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at hc
          simp at hc
          omega
        · decide
      have hv : c.val.toNat ≤ 127 := by simp only [Char.toNat] at this; omega
      have e : c.toUInt8.toNat = c.toNat := by
        simp only [Char.toUInt8, UInt32.toNat_toUInt8, Char.toNat]; omega
      refine ⟨?_, e⟩
      simp only [String.utf8EncodeChar, hv, ite_true, List.cons.injEq, and_true]
      refine UInt8.toNat_inj.mp ?_
      rw [e]; simp only [UInt8.toNat_ofNat', Char.toNat]; omega
    have e : s.toByteArray = s.toList.utf8Encode := String.utf8Encode_toList.symm
    unfold spell
    rw [e, List.utf8Encode_eq_toByteArray]
    generalize s.toList = l at h
    simp only [List.data_toByteArray, List.toList_toArray]
    induction l with
    | nil => rfl
    | cons c l ih =>
      have ⟨h1, h2⟩ := small c (h c (.head _))
      simp only [List.flatMap_cons, h1, ih fun d hd => h d (.tail _ hd), List.map_cons, h2, List.cons_append,
        List.nil_append]

theorem bits_range : ∀ k v, v < 2 ^ k → bits ((List.range k).map v.testBit) = v := by
  intro k
  induction k with
  | zero => intro v hv; simp at hv; simp [hv, bits]
  | succ k ih =>
    intro v hv
    have := ih (v / 2) (by omega)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, bits,
      show (v.testBit ∘ Nat.succ) = (v / 2).testBit from funext fun i => by simp [Nat.testBit_succ], this,
      Nat.testBit_zero]
    by_cases h : v % 2 = 1 <;> simp [h] <;> omega

theorem type_bits {j : Nat} (w : TypeWf M j) : bits (typeOf M j).bools = gcAt M j 10 := by
  obtain ⟨h1, h2⟩ := w.bools
  rw [← bits_range 8 _ h1]
  cases h3 : flag M j 2 with
  | true =>
    simp only [IndType.bools, typeOf, flag] at h3 ⊢
    simp [h3, List.range_succ]
  | false =>
    have h2 := h2 h3
    have z : ∀ i, 4 ≤ i → (gcAt M j 10).testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hi))
    simp only [IndType.bools, typeOf, flag] at h3 ⊢
    simp [h3, List.range_succ, z]

theorem constsAt {m : RO.Mem} {z : RO.Scr} {n : Nat} {N : Nat → Name} : ∀ {l : List Const} {j : RO.Word},
    Each (ConstAt m z n N) j l → ConstsAt m z n N j l
  | [], _, _ => .nil
  | c :: l, j, hl => 
      .cons (by have := hl 0 (by simp); rwa [show j + BitVec.ofNat 32 0 = j by simp] at this) (constsAt fun r hr => by
      have := hl (r + 1) (by simpa using hr)
      rwa [show j + BitVec.ofNat 32 (r + 1) = j + 1 + .ofNat 32 r by bv_omega] at this)

theorem infos_length (i : Nat) : (declOf M w i).infos.length = size M i := by
  unfold declOf size
  dsimp only
  split
  · next h => simp [Decl.infos, h]
  split
  · next h => simp [Decl.infos, h]
  split
  · next h => simp [Decl.infos, Nat.add_assoc]
  split
  · next h => simp [Decl.infos]
  split <;> simp [Decl.infos]

def infoAt (M : Mem) (w : Nat → Tree) (j : Nat) : Bool × Info :=
  (((List.range (declCount M)).flatMap fun i => (declOf M w i).infos)[j]?).getD (true, .quot (constOf M j) .type)

structure Entry (M : Mem) (j : Nat) (x : Bool × Info) : Prop where
  mark : x.1 = !flag M j 0
  kind : (rawKind x.2).toNat = gcAt M j 1
  name : x.2.name = nameOf M (gcAt M j 0) ∧ gcAt M j 0 ≤ lastName M
  type : ∀ t, x.2 = .type t → t = typeOf M j ∧ TypeWf M j
  ctor : ∀ t, x.2 = .ctor t → t = ctorOf M j ∧ CtorWf M j
  recr : ∀ t, x.2 = .recursor t → t = recOf M j ∧ RecWf M j

variable (h : Stores M w ds)
include h

theorem named : GateW.Named spell (V M) (lastName M) (nameOf M) where
  spelling := spelling
  below a := by rw [V73 a h.small.1]; split <;> omega
  names := by
    refine ⟨h.anonymous, fun i h0 hi => ?_⟩
    have h0 : 0 < i.toNat := by bv_omega
    obtain ⟨h1, h2⟩ := h.names _ h0 hi
    have c0 {k : Nat} (hk : k < 16) : (cell .nm 2 k).eval M (fun _ => i.toNat) = rd M .nm (4 * i.toNat + k) :=
      cell_eval _ (by decide) hk i
    have e60 : (V M 60 i).toNat = rd M .nm (4 * i.toNat + 1) := by
      rw [V_toNat, show arrays 60 = cell .nm 2 1 from rfl, c0 (by decide), Nat.mod_eq_of_lt (nm_lt _)]
    have e62 : (V M 62 i).toNat = rd M .nm (4 * i.toNat + 2) := by
      rw [V_toNat, show arrays 62 = cell .nm 2 2 from rfl, c0 (by decide), Nat.mod_eq_of_lt (nm_lt _)]
    have e61 : (V M 61 i).toNat = (rd M .nm (4 * i.toNat) + 2 ^ 64 - 1) % 2 ^ 64 % 2 ^ 32 := by
      rw [V_toNat, show arrays 61 = .sub (cell .nm 2 0) (n 1) from rfl, Exp.eval, c0 (by decide)]; rfl
    have e63 : rd M .nm (4 * i.toNat) ≤ 4 →
        (V M 63 i).toNat = rd M .nm (4 * i.toNat + (4 - rd M .nm (4 * i.toNat))) := by
      intro hk
      have := i.isLt
      rw [V_toNat, show arrays 63 = .load .nm (.add (.shl 2 GateR.i) (.sub (n 4) (cell .nm 2 0))) from rfl]
      simp only [Exp.eval, c0 (show 0 < 16 by decide), n, GateR.i, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (nm_lt _)]
      exact rd_congr _ (by omega)
    refine ⟨by rw [BitVec.lt_def, e60]; exact h1, ?_⟩
    rcases h2 with h2 | ⟨h2, h3⟩
    · refine .inr ⟨word_eq (k := 1) (by decide) (by omega), ?_⟩
      rw [e63 (by omega), nameOf, h2, e60]
      simp [h1]
    · refine .inl ⟨textOf M (rd M .nm (4 * i.toNat + 2)) (rd M .nm (4 * i.toNat + 3)),
        word_eq (k := 0) (by decide) (by omega), ?_, ?_⟩
      · rw [e63 (by omega), h2]
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
        have e : s.toByteArray =
            ⟨(bytesOf M (rd M .nm (4 * i.toNat + 2)) (rd M .nm (4 * i.toNat + 3))).toArray⟩ := by
          unfold String.fromUTF8? at hs
          split at hs
          · cases hs; rfl
          · cases hs
        rw [textOf, hs, Option.getD_some, spell, e]
        simp only [GateW.run, bytesOf, List.map_map]
        refine List.map_congr_left fun k _ => ?_
        have hb : rd M .nb (rd M .nm (4 * i.toNat + 2) + k) < 256 := rd_lt M .nb _
        rw [V_toNat, show arrays 64 = .load .nb GateR.i from rfl]
        simp only [Exp.eval, GateR.i, BitVec.toNat_add, e62, BitVec.toNat_ofNat, Function.comp_apply,
          UInt8.toNat_ofNat']
        rw [rd_congr (j := rd M .nm (4 * i.toNat + 2) + k) _ (by omega)]
        omega
      · rw [nameOf, h2, e60]
        simp only [h1, ite_true]

theorem namesAt_eq {a c : RO.Word} {o : Nat} (ha : a.toNat = (o + 1) % 2 ^ 32) (hc : c.toNat = rd M .dw o)
    (ho : NamesWf M o) : namesAt (V M) (nameOf M) a c = namesOf M o := by
  simp only [namesAt, namesOf, items, List.map_map, hc]
  refine List.map_congr_left fun k hk => ?_
  have e : rd M .dw (a + .ofNat 32 k).toNat = rd M .dw (o + 1 + k) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, ha]; exact rd_congr _ (by omega)
  have := ho _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
  rw [Function.comp_apply, V73 _ h.small.1, e, ite_eq_left this]

theorem levelAt : ∀ e : RO.Word, e.toNat < levelCount M →
    LevelAt (V M) (lastName M) (nameOf M) e (levelOf M e.toNat) := by
  intro e
  generalize hk : e.toNat = k
  induction k using Nat.strongRecOn generalizing e with
  | _ k ih =>
    subst hk
    intro he
    have h80 := V80 (M := M) e
    rw [levelOf]
    by_cases h0 : e.toNat = 0
    · simp only [h0, ite_true]
      exact .zero (word_eq (k := 0) (by decide) (by rw [h80, ite_eq_left h0]))
    · rw [ite_eq_right h0] at h80
      have wf := h.levels _ (Nat.pos_of_ne_zero h0) he
      have hw : rd M .rl e.toNat < 2 ^ 64 := rd_lt M .rl _
      have hl := V81 (M := M) e
      have hr := V82 (M := M) e
      simp only [LevelWf] at wf
      simp only [ite_eq_right h0]
      by_cases h1 : rd M .rl e.toNat / 2 ^ 62 = 1
      · rw [ite_eq_left h1] at wf
        rw [ite_eq_right (by omega), ite_eq_left h1]
        have := LevelAt.param (z := V M) (n := lastName M) (N := nameOf M) (w := e)
          (word_eq (k := 2) (by decide) (by rw [h80, h1])) (by rw [hl]; exact wf)
        rwa [hl] at this
      · rw [ite_eq_right h1] at wf
        have a := ih _ (hl ▸ wf.1) (V M 81 e) rfl (by rw [hl]; omega)
        rw [hl] at a
        by_cases h2 : rd M .rl e.toNat / 2 ^ 62 = 0
        · rw [ite_eq_left h2, ite_eq_left wf.1]
          exact .succ (word_eq (k := 1) (by decide) (by rw [h80, h2])) a
        · have b := ih _ (hr ▸ wf.2 h2) (V M 82 e) rfl (by rw [hr]; have := wf.2 h2; omega)
          rw [hr] at b
          rw [ite_eq_right h2, ite_eq_right h1, ite_eq_left wf.1, ite_eq_left (wf.2 h2)]
          split
          · next h3 => exact .max (word_eq (k := 3) (by decide) (by rw [h80, h3])) a b
          · next h3 => exact .imax (word_eq (k := 4) (by decide) (by rw [h80]; omega)) a b

theorem levelsAt {a : RO.Word} {s k : Nat} (ha : a.toNat = s % 2 ^ 32)
    (hl : ∀ i < k, rd M .dw (s + i) < levelCount M) :
    LevelsAt (V M) (lastName M) (nameOf M) a k ((List.range k).map fun i => levelOf M (rd M .dw (s + i))) := by
  induction k generalizing a s with
  | zero => exact .nil
  | succ k ih =>
    have e : (V M 85 a).toNat = rd M .dw s := by rw [V85]; exact rd_congr _ (by omega)
    have h1 := levelAt h (V M 85 a) (by rw [e]; exact hl 0 (by omega))
    rw [e] at h1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine .cons h1 ?_
    have := ih (a := a + 1) (s := s + 1) (by rw [BitVec.toNat_add, ha]; simp)
      fun i hi => by rw [show s + 1 + i = s + (i + 1) by omega]; exact hl _ (by omega)
    simpa only [Function.comp_def, Nat.succ_eq_add_one, show ∀ i, s + 1 + i = s + (i + 1) from fun i => by omega]
      using this

theorem termAt {t : Nat} (w : Wf M t) : ∀ e : RO.Word, e.toNat = t →
    TermAt (C M) (V M) (lastName M) (nameOf M) e (treeOf M t) := by
  induction w with
  | @pair t _ h1 h2 h3 _ _ i1 i2 =>
    rintro e rfl
    have ht := C_top (M := M) e
    have hg : C M .tag e < 48 := by rw [BitVec.lt_def, C_tag]; simp; omega
    have a := i1 _ (C_left (M := M) e)
    have b := i2 _ (C_right (M := M) e)
    by_cases k0 : rd M .nd e.toNat / 2 ^ 62 = 0
    · rw [tree_app k0 h2 h3]; exact .app (word_eq (k := 0) (by decide) (ht.trans k0)) hg a b
    by_cases k1 : rd M .nd e.toNat / 2 ^ 62 = 1
    · rw [tree_lam k1 h2 h3]; exact .lam (word_eq (k := 1) (by decide) (ht.trans k1)) hg a b
    have k2 : rd M .nd e.toNat / 2 ^ 62 = 2 := by omega
    rw [tree_pi k2 h2 h3]; exact .pi (word_eq (k := 2) (by decide) (ht.trans k2)) hg a b
  | @letE t _ h1 h2 _ _ =>
    rintro e rfl
    rw [tree_let h1 (h2 0 (by decide)) (h2 1 (by decide)) (h2 2 (by decide))]
    refine .letE (word_eq (k := 3) (by decide) ?_) ?_
    · rw [C_top]; omega
    · rw [BitVec.lt_def, C_tag, h1]; decide
  | @proj t _ h1 _ h2 _ _ =>
    rintro e rfl
    rw [tree_proj h1 h2]
    refine .proj (word_eq (k := 3) (by decide) ?_) ?_
    · rw [C_top]; omega
    · rw [BitVec.lt_def, C_tag, h1]; decide
  | @leaf t _ h1 h2 h3 h4 =>
    rintro e rfl
    have ht : C M .top e = 3 := word_eq (k := 3) (by decide) (by rw [C_top]; exact h1)
    have hg := C_tag (M := M) e
    have hr := C_row (M := M) e
    have hs := C_list (M := M) e
    rw [tree_leaf h1 h2 h3, leafOf]
    by_cases k0 : rd M .nd e.toNat / 2 ^ 58 = 48
    · rw [ite_eq_left k0, ← hr]; exact .bvar ht (word_eq (k := 48) (by decide) (hg.trans k0))
    rw [ite_eq_right k0]
    by_cases k1 : rd M .nd e.toNat / 2 ^ 58 = 49
    · have := levelAt h _ (by rw [hr]; exact (h4.2.1 k1).1)
      rw [hr] at this
      rw [ite_eq_left k1]; exact .sort ht (word_eq (k := 49) (by decide) (hg.trans k1)) this
    rw [ite_eq_right k1]
    by_cases k2 : rd M .nd e.toNat / 2 ^ 58 = 50
    · obtain ⟨h5, h6⟩ := h4.2.2.1 k2
      rw [ite_eq_left k2, ← hr]
      refine .const ht (word_eq (k := 50) (by decide) (hg.trans k2)) (by rw [hr]; exact h5) ?_
      have e84 : (V M 84 (C M .list e)).toNat = rd M .dw (rd M .nd e.toNat % 2 ^ 27) := by rw [V84, hs]
      rw [e84, items, List.map_map]
      exact levelsAt h (s := rd M .nd e.toNat % 2 ^ 27 + 1) (by rw [V83, hs]) fun i hi =>
        (h6 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).1
    rw [ite_eq_right k2]
    have : 50 < C M .tag e := by rw [BitVec.lt_def, hg]; simp; omega
    split
    · exact .lit ht this
    split <;> exact .lit ht this

theorem constAt {k : Nat} {j : RO.Word} (w : ConstWf M j.toNat k) :
    ConstAt (C M) (V M) (lastName M) (nameOf M) j (constOf M j.toNat) where
  name := by rw [V_gc j rfl (by decide)]; exact ⟨w.name, rfl⟩
  params := (namesAt_eq h (V_start j rfl (by decide)) (V_count j rfl (by decide)) w.params).symm
  type := termAt h w.type.2 _ (V_gc j rfl (by decide))

theorem typeAt {j : RO.Word} (w : TypeWf M j.toNat) :
    TypeAt (C M) (V M) (lastName M) (nameOf M) j (typeOf M j.toNat) where
  const := constAt h w.toConstWf
  nparams := V_gc j rfl (by decide)
  nindices := V_gc j rfl (by decide)
  bools := (V_gc j rfl (by decide)).trans (type_bits w).symm
  nnested := V_gc j rfl (by decide)
  all := (namesAt_eq h (V_start j rfl (by decide)) (V_count j rfl (by decide)) w.all).symm
  ctors := (namesAt_eq h (V_start j rfl (by decide)) (V_count j rfl (by decide)) w.ctors).symm

theorem ctorAt {j : RO.Word} (w : CtorWf M j.toNat) :
    CtorAt (C M) (V M) (lastName M) (nameOf M) j (ctorOf M j.toNat) where
  const := constAt h w.toConstWf
  induct := by rw [V_gc j rfl (by decide)]; exact ⟨w.induct, rfl⟩
  cidx := V_gc j rfl (by decide)
  nparams := V_gc j rfl (by decide)
  nfields := V_gc j rfl (by decide)
  bools := (V_gc j rfl (by decide)).trans (bits_range 1 _ w.bools).symm

theorem recAt {j : RO.Word} (w : RecWf M j.toNat) :
    RecAt (C M) (V M) (lastName M) (nameOf M) j (recOf M j.toNat) where
  const := constAt h w.toConstWf
  nparams := V_gc j rfl (by decide)
  nindices := V_gc j rfl (by decide)
  nmotives := V_gc j rfl (by decide)
  nminors := V_gc j rfl (by decide)
  bools := (V_gc j rfl (by decide)).trans (bits_range 2 _ w.bools).symm
  all := (namesAt_eq h (V_start j rfl (by decide)) (V_count j rfl (by decide)) w.all).symm
  rules := by
    refine ⟨by rw [V_gc j rfl (by decide)]; simp [recOf], fun i hi => ?_⟩
    have hi' : i < gcAt M j.toNat 7 := by simpa [recOf] using hi
    obtain ⟨h1, -, h2⟩ := w.rules i hi'
    have e (k : Nat) : grAt M (V M 100 j + .ofNat 32 i).toNat k = grAt M (gcAt M j.toNat 4 + i) k := by
      rw [BitVec.toNat_add, V_gc j rfl (by decide), BitVec.toNat_ofNat]
      exact rd_congr _ (by omega)
    simp only [recOf, List.getElem_map, List.getElem_range]
    refine ⟨?_, ?_, ?_⟩
    · rw [V_gr _ rfl (by decide), e]; exact ⟨h1, rfl⟩
    · rw [V_gr _ rfl (by decide), e]; rfl
    · exact termAt h h2 _ (by rw [V_gr _ rfl (by decide), e])

theorem entry {i : Nat} (hi : i < declCount M) {r : Nat} {x : Bool × Info}
    (hx : (declOf M w i).infos[r]? = some x) : Entry M (gdAt M i 1 + r) x := by
  have w := h.wf i hi
  have one {b : Bool} {f : Info} (hx : [(b, f)][r]? = some x) : r = 0 ∧ x = (b, f) := by
    cases r with
    | zero => exact ⟨rfl, by simpa using hx.symm⟩
    | succ r => simp at hx
  by_cases k2 : gdAt M i 0 = 2
  · simp only [declOf, k2, Nat.reduceEqDiff, ite_true, ite_false, Decl.infos, List.map_map,
      List.getElem?_append, List.getElem?_map, List.length_append, List.length_map, List.length_range] at hx
    split at hx
    · split at hx
      · next h1 =>
        simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        subst hx
        have w := w.types k2 r h1
        exact ⟨rfl, w.kind.symm, ⟨rfl, w.name⟩, fun t ht => by cases ht; exact ⟨rfl, w⟩, nofun, nofun⟩
      · next h1 h2 =>
        have h1 : r - gdAt M i 2 < gdAt M i 3 := by omega
        simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        subst hx
        have w := w.ctors k2 _ h1
        have e : gdAt M i 1 + gdAt M i 2 + (r - gdAt M i 2) = gdAt M i 1 + r := by omega
        rw [e] at w
        refine ⟨?_, ?_, ?_, nofun, fun t ht => ⟨(Info.ctor.inj ht).symm.trans (congrArg _ e), w⟩, nofun⟩ <;> simp only [Function.comp_apply, e]
        · rfl
        · exact w.kind.symm
        · exact ⟨rfl, w.name⟩
    · next h2 =>
      by_cases h1 : r - (gdAt M i 2 + gdAt M i 3) < gdAt M i 4
      · simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        subst hx
        have w := w.recs k2 _ h1
        have e : gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + (r - (gdAt M i 2 + gdAt M i 3)) = gdAt M i 1 + r := by omega
        rw [e] at w
        refine ⟨?_, ?_, ?_, nofun, nofun, fun t ht => ⟨(Info.recursor.inj ht).symm.trans (congrArg _ e), w⟩⟩ <;> simp only [Function.comp_apply, e]
        · rfl
        · exact w.kind.symm
        · exact ⟨rfl, w.name⟩
      · rw [List.getElem?_eq_none (by simpa using h1)] at hx; cases hx
  have wc := w.plain k2
  by_cases k0 : gdAt M i 0 = 0
  · simp only [declOf, k0, ite_true, Decl.infos] at hx
    obtain ⟨rfl, rfl⟩ := one hx
    exact ⟨rfl, by rw [Nat.add_zero, wc.kind, k0]; rfl, ⟨rfl, wc.name⟩, nofun, nofun, nofun⟩
  by_cases k1 : gdAt M i 0 = 1
  · simp only [declOf, k1, ite_true, ite_false, Nat.one_ne_zero, Decl.infos] at hx
    obtain ⟨rfl, rfl⟩ := one hx
    exact ⟨by rw [Nat.add_zero, w.checked (.inl k1)]; rfl, by rw [Nat.add_zero, wc.kind, k1]; rfl, ⟨rfl, wc.name⟩,
      nofun, nofun, nofun⟩
  have k : gcAt M (gdAt M i 1) 1 = 1 := by rw [wc.kind, ite_eq_right k1]
  by_cases k3 : gdAt M i 0 = 3
  · simp only [declOf, k3, ite_true, ite_false, Nat.reduceEqDiff, Decl.infos] at hx
    obtain ⟨rfl, rfl⟩ := one hx
    exact ⟨rfl, k.symm, ⟨rfl, wc.name⟩, nofun, nofun, nofun⟩
  by_cases k4 : gdAt M i 0 = 4
  · simp only [declOf, k4, ite_true, ite_false, Nat.reduceEqDiff, Decl.infos] at hx
    obtain ⟨rfl, rfl⟩ := one hx
    exact ⟨by rw [Nat.add_zero, w.checked (.inr k4)]; rfl, k.symm, ⟨rfl, wc.name⟩, nofun, nofun, nofun⟩
  · simp only [declOf, k0, k1, k2, k3, k4, ite_false, Decl.infos] at hx
    obtain ⟨rfl, rfl⟩ := one hx
    refine ⟨?_, k.symm, ⟨rfl, wc.name⟩, nofun, nofun, nofun⟩
    have := w.partial (by omega)
    simp only [safetyOf, Nat.add_zero]
    cases h1 : flag M (gdAt M i 1) 1 <;> cases h0 : flag M (gdAt M i 1) 0 <;> simp_all

theorem flat_length {k : Nat} (hk : k ≤ declCount M) :
    ((List.range k).flatMap fun i => (declOf M w i).infos).length = gdAt M k 1 := by
  induction k with
  | zero => simp [h.first]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega), (h.wf k (by omega)).next]
    simp [infos_length]

theorem flat_get {i : Nat} (hi : i < declCount M) {r : Nat} (hr : r < size M i) :
    ((List.range (declCount M)).flatMap fun i => (declOf M w i).infos)[gdAt M i 1 + r]? =
      (declOf M w i).infos[r]? := by
  obtain ⟨d, hd⟩ : ∃ d, declCount M = i + (1 + d) := ⟨declCount M - i - 1, by omega⟩
  have e : List.range (declCount M) = List.range i ++ i :: (List.range d).map (i + 1 + ·) := by
    rw [hd, List.range_add, List.range_add]
    simp [Function.comp_def, Nat.add_assoc]
  rw [e, List.flatMap_append, List.flatMap_cons, List.getElem?_append_right (by rw [flat_length h (k := i) (by omega)]; omega),
    flat_length h (k := i) (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [infos_length]; exact hr)]

theorem first_le {i : Nat} (hi : i ≤ declCount M) : gdAt M i 1 ≤ constCount M := by
  obtain ⟨d, hd⟩ : ∃ d, i + d = declCount M := ⟨declCount M - i, by omega⟩
  induction d generalizing i with
  | zero => rw [show i = declCount M by omega, h.last]
  | succ d ih =>
    have h1 := ih (i := i + 1) (by omega) (by omega)
    rw [(h.wf i (by omega)).next] at h1
    omega

theorem owner {k : Nat} (hk : k ≤ declCount M) {j : Nat} (hj : j < gdAt M k 1) :
    ∃ i < k, ∃ r < size M i, j = gdAt M i 1 + r := by
  induction k with
  | zero => rw [h.first] at hj; omega
  | succ k ih =>
    rw [(h.wf k (by omega)).next] at hj
    by_cases hj' : j < gdAt M k 1
    · obtain ⟨i, hi, r⟩ := ih (by omega) hj'
      exact ⟨i, by omega, r⟩
    · exact ⟨k, by omega, j - gdAt M k 1, by omega, by omega⟩

theorem infoAt_get {i : Nat} (hi : i < declCount M) {r : Nat} (hr : r < (declOf M w i).infos.length) :
    infoAt M w (gdAt M i 1 + r) = (declOf M w i).infos[r] := by
  rw [infoAt, flat_get h hi (by rwa [← infos_length]), List.getElem?_eq_getElem hr, Option.getD_some]

theorem entry_at {j : Nat} (hj : j < constCount M) : Entry M j (infoAt M w j) := by
  obtain ⟨i, hi, r, hr, rfl⟩ := owner h (Nat.le_refl _) (by rwa [h.last])
  have hr' : r < (declOf M w i).infos.length := by rwa [infos_length]
  rw [infoAt_get h hi hr']
  exact entry h hi (List.getElem?_eq_getElem hr')

theorem consts : GateW.Consts (V M) (lastName M) (constCount M) (nameOf M) (infoAt M w) where
  const j hj := by
    have e := entry_at h hj
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · refine BitVec.eq_of_toNat_eq ?_
      rw [V70, ← e.kind]
      have := e.mark
      generalize infoAt M w j.toNat = x at this
      obtain ⟨b, f⟩ := x
      simp only at this
      cases hf : flag M j.toNat 0 <;> simp only [hf, Bool.not_true, Bool.not_false] at this <;> subst this <;> rfl
    · rw [V_gc j rfl (by decide)]; exact e.name.1
    · obtain ⟨rfl, wt⟩ := e.type t ht
      have a := typeAt h wt
      refine ⟨a.all, a.ctors, a.nnested.symm, fun i _ => (named h).below _, fun i _ => (named h).below _⟩
  raw j hj := BitVec.eq_of_toNat_eq ((V_gc j rfl (by decide)).trans (entry_at h hj).kind.symm)

theorem each {α : Type} {R : RO.Word → α → Prop} {j : RO.Word} {s k : Nat} {g : Nat → α} (hj : j.toNat = s)
    (hs : s + k ≤ constCount M) (hg : ∀ r < k, ∀ w : RO.Word, w.toNat = s + r → R w (g (s + r))) :
    Each R j ((List.range k).map fun r => g (s + r)) := by
  intro r hr
  have hr' : r < k := by simpa using hr
  have := h.small
  simp only [List.getElem_map, List.getElem_range]
  exact hg r hr' _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem declAt {i : RO.Word} (hi : i.toNat < declCount M) :
    StatedAt (C M) (V M) (lastName M) (nameOf M) i (declOf M w i.toNat) ∧
      DeclAt (C M) (V M) (lastName M) (nameOf M) i (declOf M w i.toNat) := by
  have w := h.wf _ hi
  have e0 := V_gd (M := M) (a := 93) i rfl (by decide)
  have e1 := V_gd (M := M) (a := 94) i rfl (by decide)
  have e2 := V_gd (M := M) (a := 95) i rfl (by decide)
  have e3 := V_gd (M := M) (a := 96) i rfl (by decide)
  have e4 := V_gd (M := M) (a := 97) i rfl (by decide)
  have e5 := V_gd (M := M) (a := 107) i rfl (by decide)
  have small := h.small
  have le := first_le h (i := i.toNat + 1) hi
  rw [w.next] at le
  by_cases k2 : gdAt M i.toNat 0 = 2
  · simp only [size, k2, ite_true] at le
    have z0 : V M 93 i = 2 := word_eq (k := 2) (by decide) (e0.trans k2)
    have t (r) (hr : r < gdAt M i.toNat 2) (a : RO.Word) (ha : a.toNat = gdAt M i.toNat 1 + r) :
        TypeAt (C M) (V M) (lastName M) (nameOf M) a (typeOf M (gdAt M i.toNat 1 + r)) :=
      ha ▸ typeAt h (ha ▸ w.types k2 r hr)
    have c (r) (hr : r < gdAt M i.toNat 3) (a : RO.Word) (ha : a.toNat = gdAt M i.toNat 1 + gdAt M i.toNat 2 + r) :
        CtorAt (C M) (V M) (lastName M) (nameOf M) a (ctorOf M (gdAt M i.toNat 1 + gdAt M i.toNat 2 + r)) :=
      ha ▸ ctorAt h (ha ▸ w.ctors k2 r hr)
    have r (r) (hr : r < gdAt M i.toNat 4) (a : RO.Word)
        (ha : a.toNat = gdAt M i.toNat 1 + gdAt M i.toNat 2 + gdAt M i.toNat 3 + r) :
        RecAt (C M) (V M) (lastName M) (nameOf M) a
          (recOf M (gdAt M i.toNat 1 + gdAt M i.toNat 2 + gdAt M i.toNat 3 + r)) :=
      ha ▸ recAt h (ha ▸ w.recs k2 r hr)
    simp only [declOf, k2, Nat.reduceEqDiff, ite_true, ite_false, StatedAt, DeclAt, List.length_map,
      List.length_range]
    refine ⟨⟨z0, e2, e3, by omega, ?_⟩, z0, e2, e3, e4, each h (g := typeOf M) e1 (by omega) t,
      each h (g := ctorOf M) (by rw [BitVec.toNat_add, e1, e2]; omega) (by omega) c,
      each h (g := recOf M) (by rw [BitVec.toNat_add, BitVec.toNat_add, e1, e2, e3]; omega) (by omega) r⟩
    refine constsAt fun r hr => ?_
    simp only [List.length_append, List.length_map, List.length_range] at hr
    rw [List.getElem_append]
    split
    · next hr' =>
      simp only [List.length_map, List.length_range] at hr'
      simp only [List.getElem_map, List.getElem_range]
      exact (t r hr' _ (by rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega)).const
    · next hr' =>
      simp only [List.length_map, List.length_range] at hr'
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      exact (c (r - gdAt M i.toNat 2) (by omega) _ (by rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega)).const
  have wc := w.plain k2
  have hc (lo : gdAt M i.toNat 0 < 2) : ConstAt (C M) (V M) (lastName M) (nameOf M) (V M 94 i) (constOf M (gdAt M i.toNat 1)) := by
    have hc := constAt h (j := V M 94 i) (by rw [e1]; exact w.const lo)
    rwa [e1] at hc
  by_cases k0 : gdAt M i.toNat 0 = 0
  · have z0 : V M 93 i = 0 := word_eq (k := 0) (by decide) (e0.trans k0)
    have hc := hc (by omega)
    simp only [declOf, k0, ite_true, StatedAt, DeclAt]
    refine ⟨⟨z0, hc⟩, z0, hc, ?_⟩
    have e : (V M 70 (V M 94 i)).toNat = _ := V70 _
    rw [e1] at e
    have k := wc.kind
    rw [k0] at k
    rw [← BitVec.toNat_inj, e, k]
    cases flag M (gdAt M i.toNat 1) 0 <;> simp
  by_cases k1 : gdAt M i.toNat 0 = 1
  · have z0 : V M 93 i = 1 := word_eq (k := 1) (by decide) (e0.trans k1)
    have hc := hc (by omega)
    simp only [declOf, k1, ite_true, ite_false, Nat.one_ne_zero, StatedAt, DeclAt]
    refine ⟨⟨z0, hc⟩, z0, hc, e5.trans ?_⟩
    have := w.quot k1
    unfold quotKindOf
    split
    · next h => rw [h]; rfl
    split
    · next h => rw [h]; rfl
    split
    · next h => rw [h]; rfl
    · simp only [quotCode]; omega
  have z0 : 2 < V M 93 i := by rw [BitVec.lt_def, e0]; simp; omega
  unfold declOf
  simp only [k0, k1, k2, ite_false]
  split
  · exact ⟨z0, z0⟩
  split <;> exact ⟨z0, z0⟩

theorem decls : GateW.Decls (V M) (declCount M) (constCount M) (infoAt M w) ds := by
  obtain rfl := h.decls
  refine ⟨by simp, fun i hi => ?_, fun i hi ts cs rs e => ?_⟩
  · have hi : i.toNat < declCount M := by simpa using hi
    have w := (h.wf _ hi).next
    have e1 := V_gd (M := M) (a := 94) i rfl (by decide)
    have e6 : (V M 106 i).toNat = size M i.toNat := by rw [V106 i (by omega), w]; omega
    have le := first_le h (i := i.toNat + 1) hi
    simp only [List.getElem_map, List.getElem_range]
    exact ⟨e6.trans (infos_length _).symm, by omega, fun k hk => by rw [e1]; exact infoAt_get h hi hk⟩
  · have := (declAt h (i := i) (by simpa using hi)).2
    simp only [List.getElem_map, List.getElem_range] at e
    rw [e] at this
    exact ⟨this.2.1, this.2.2.2.1⟩

theorem read {f : File} (hf : f.decls = ds) :
    GateW.Read (C M) (V M) (lastName M) (constCount M) (declCount M) (nameOf M) (infoAt M w) f where
  consts := consts h
  decls := hf ▸ decls h
  infos := by
    refine List.ext_getElem? fun j => ?_
    have e : f.infos = (List.range (declCount M)).flatMap fun i => (declOf M w i).infos := by
      rw [File.infos, hf, h.decls, List.flatMap_map]
    have l := flat_length h (Nat.le_refl _)
    rw [h.last] at l
    rw [e, List.getElem?_map]
    by_cases hj : j < constCount M
    · rw [List.getElem?_range hj, Option.map_some, infoAt, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hj)]; rfl
  at' i hi := by
    subst hf
    have hd := h.decls
    have hi' : i.toNat < declCount M := by rw [hd] at hi; simpa using hi
    have e : f.decls[i.toNat] = declOf M w i.toNat := by simp [hd]
    rw [e]; exact declAt h hi'
  type j hj t ht := by
    obtain ⟨rfl, w⟩ := (entry_at h hj).type t ht
    exact typeAt h w
  ctor j hj t ht := by
    obtain ⟨rfl, w⟩ := (entry_at h hj).ctor t ht
    exact ctorAt h w
  recr j hj t ht := by
    obtain ⟨rfl, w⟩ := (entry_at h hj).recr t ht
    exact recAt h w

theorem program_ok {f : File} (hf : f.decls = ds) {v : Version} (hv : f.version = some v)
    (hc : rd M .gl 147 = GateW.code v) {P : Fn → Stmt} {k : Nat} {L : Loc} (hL : ∀ x, L x = 0) :
    wp P (· = M) k program (fun M' _ => M' = M ∧ (∃ Φ, Φ.version = v ∧ Passed f Φ) ∧
      GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M) ∧
      GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f) M L := by
  have ⟨s0, s1, s2⟩ := h.small
  have e (j : RO.Word) := V119 (M := M) j
  have e0 : (V M 119 0).toNat = lastName M := (e 0).trans (Nat.mod_eq_of_lt (Nat.lt_trans s0 (by decide)))
  have e1 : (V M 119 1).toNat = constCount M := (e 1).trans (Nat.mod_eq_of_lt (Nat.lt_trans s1 (by decide)))
  have e2 : (V M 119 2).toNat = declCount M := (e 2).trans (Nat.mod_eq_of_lt (Nat.lt_trans s2 (by decide)))
  have e3 : (V M 119 3).toNat = GateW.code v :=
    (e 3).trans (by rw [show (3 : RO.Word).toNat + 144 = 147 from rfl, hc]; cases v <;> rfl)
  have rel : RO.Rel (fun _ => 0) L := fun x => hL _
  refine wp_mono (RO.Stmt.tr_wp rel (GateW.table_ok (N := nameOf M) (I := infoAt M w) (spell := spell)
    (by rw [e0]; exact named h) hv e3 (by rw [e0, e1, e2]; exact read h hf)
    (by rw [e0]; exact Nat.lt_trans s0 (by decide)))) ?_
  exact fun M' L' ⟨h1, _, _, h2⟩ => ⟨h1, h2⟩

end Soulgem.GateR
