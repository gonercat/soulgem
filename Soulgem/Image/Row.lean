import Soulgem.Image.Work

/-! The memory of the workers and of the first process behind them: columns, the shell's page, and the row of results. -/

namespace Soulgem.C

open X86 X86.Ops
open R (Stmt Fn Mem Loc Col rd)
open Crew (AREA SameIn SameOut)

variable {M : Im} {m m' : Mem} {u u' : DataMem}

theorem has_moved {a b : Addr} {w v : Nat} (h : Has u a w v) (e : ∀ k < w, u'[b.plus k]? = u[a.plus k]?) : Has u' b w v := by
  refine (?_ : Mem.loadInt u' b w = Mem.loadInt u a w).trans h
  have : u'.loadBytes b w = u.loadBytes a w := by
    show ((List.range w).map fun i => u'.get? (b.plus i)).everySome = ((List.range w).map fun i => u.get? (a.plus i)).everySome
    congr 1
    refine List.map_congr_left fun i hi => ?_
    simp only [Std.ExtHashMap.get?_eq_getElem?]
    exact e i (List.mem_range.mp hi)
  simp only [Mem.loadInt, this]

theorem has_bytes {a : Addr} {w v : Nat} (h : Has u a w v) : ∃ bs : Bytes, bs.length = w ∧ (∀ k < w, u[a.plus k]? = bs[k]?) ∧ Int.ofBytes bs = v := by
  simp only [Has, Mem.loadInt, Option.map_eq_some_iff] at h
  obtain ⟨bs, h1, h2⟩ := h
  have h1 := List.everySome_eq_map_some h1
  have hl := congrArg List.length h1
  simp only [List.length_map, List.length_range] at hl
  refine ⟨bs, hl.symm, fun k hk => ?_, h2⟩
  have := congrArg (·[k]?) h1
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some] at this
  rw [List.getElem?_eq_getElem (hl ▸ hk)] at this ⊢
  exact Option.some.inj this

theorem has_known {a : Addr} {w v : Nat} (h : Has u a w v) : Known u a w := fun k hk => by
  obtain ⟨bs, h1, h2, -⟩ := has_bytes h
  rw [h2 k hk, List.getElem?_eq_getElem (h1 ▸ hk)]; rfl

theorem has_exists {a : Addr} {w : Width} (h : Known u a w.bytes) : ∃ v < 2 ^ w.bits, Has u a w.bytes v := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (loadInt_isSome h)
  have hb := hi
  simp only [Mem.loadInt, Option.map_eq_some_iff] at hb
  obtain ⟨bs, h1, h2⟩ := hb
  have hl := congrArg List.length (List.everySome_eq_map_some h1)
  simp only [List.length_map, List.length_range] at hl
  have g0 := Int.ofBytes_ge_zero bs
  have g1 := Int.ofBytes_lt bs
  rw [h2, ← hl] at g1
  rw [h2] at g0
  refine ⟨i.toNat, ?_, ?_⟩
  · have : (256 : Int) ^ w.bytes = 2 ^ w.bits := by cases w <;> rfl
    rw [this] at g1
    exact (Int.toNat_lt g0).mpr (by exact_mod_cast g1)
  · show Mem.loadInt u a w.bytes = some (i.toNat : Int)
    rw [hi, Int.toNat_of_nonneg g0]

theorem _root_.Soulgem.X86.Crew.plus_zero (a : Addr) : a.plus 0 = a := by simp [BitVec.plus]

theorem out_low (hM : M.Ok) {a : Addr} (h : a.toNat < 2 ^ 46) : Crew.Out a := by
  have := Crew.low_out (x := a.toNat) (i := 0) h
  rwa [Crew.plus_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem col_nat (hM : M.Ok) {c : Col} {i k : Nat} (hi : i < cells c) (hk : k < (wd c).bytes) :
    ((BitVec.ofNat 64 (M.L.pl c i)).plus k).toNat = M.L.pl c i + k ∧ M.L.lo ≤ M.L.pl c i + k ∧ M.L.pl c i + k < M.L.hi := by
  have h1 := hM.L.bound c i hi; have h2 := hM.high
  have hn : (BitVec.ofNat 64 (M.L.pl c i)).toNat = M.L.pl c i := num (by omega)
  exact ⟨by rw [toNat_plus (by omega), hn], by omega, by omega⟩

theorem Holds.page (hM : M.Ok) (h : Holds M.L m u) (hs : SameOut u u') : Holds M.L m u' := fun c i hi =>
  (h c i hi).congr fun k hk => by
    have h1 := col_nat hM hi hk; have h2 := hM.high
    exact hs _ (out_low hM (by omega))

end Soulgem.C
