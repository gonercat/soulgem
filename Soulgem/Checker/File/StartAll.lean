module

public import Soulgem.Checker.File.StartInv
public import Soulgem.Checker.StoreTabs

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {C : Fixed Φ} {m : Mem} {nm pn : Nat → Name} {o : Origin C}

structure FileTabs (nm : Nat → Name) (C : Fixed Φ) (m : Mem) (G : Ghost) : Prop where
  home : ∀ a c, G.name a = some c → rd m .ci a ≠ 0 → Φ.home c ∈ Φ.safe ∧ C.rank (Φ.home c) ≤ rd m .ci a ∧
    (C.out (Φ.home c) = true ↔ rd m .co (rd m .ci a) ≠ 0)
  type : ∀ a c, G.name a = some c → rd m .ci a ≠ 0 → ∃ A,
    Φ.typeOf c = some (namesAt nm m (rd m .cl (rd m .ci a)), A) ∧ G.term (rd m .ct (rd m .ci a)) = some A
  known : ∀ r ≤ rowsEnd m, rd m .ck r ≠ 0 → rd m .ck r ≠ 8 → (C.record (r % 2 ^ 32)).isSome
  row : ∀ r c, C.record r = some c → r < 2 ^ 32 ∧ C.rank c = r ∧ (C.out c = true ↔ rd m .co r ≠ 0) ∧
    (rd m .ci (rowName m r) = r → RowIs nm C m G r c)
  uses : ∀ t tt, G.term t = some tt → tt.Uses C.use C.sort
  quot : ∀ q, Φ.decl q = some .quot → C.Ok q none
  lits : ∀ l : Literal, litRow m l.kind % 2 ^ 31 ≠ 0 → ∀ a ∈ (Φ.expand l).names, Φ.home a ∈ Φ.safe ∧
    C.rank (Φ.home a) < litRow m l.kind % 2 ^ 31 ∧ (C.out (Φ.home a) = true → 2 ^ 31 ≤ litRow m l.kind)
  litTyped : ∀ l : Literal, litRow m l.kind % 2 ^ 31 ≠ 0 → LitTyped C.B l
  reds : (∀ v, 1 < v → Is m v → FormOk C.B m G v) → RedRows m G C.B
  native : Native C.B m G
  litNames : ∀ i < 9, rd m .gl (70 + i) ≠ 0 → LitLaw C.B ∧ rd m .gl (70 + i) < 2 ^ 32 ∧ rd m .gl 79 < 2 ^ 32 ∧
    G.con (rd m .gl (70 + i)) (if litLevel i then rd m .gl 79 else 0) = some (litName i, if litLevel i then [.zero] else [])
  types : TypeTab Φ m G

def Used (m : Mem) : Prop := ∀ t < 2 ^ 31, (t < 2 ^ 30 → t < rd m .gl 36) → (2 ^ 30 ≤ t → t < rd m .gl 37) →
  rd m .nd t ≠ 0 → Wf m t

theorem start_inv (R : Rest C m) (hn : Numbered m o.nm) (hw : LevelsWf m) (hz : ZeroSucc m o.nm) (hu : Used m)
    (h0 : rd m .gl 160 = 0 ∧ rd m .gl 161 = 0) (F : FileTabs o.nm C m (startGhost o.nm pn m))
    (T : FileTab o.M m (startGhost o.nm pn m)) : @Inv Φ m (startGhost o.nm pn m) C.B (full o pn) := by
  have hc : Core m (startGhost o.nm pn m) C.B := start_core R hn hw hz
  have hR : @Rows Φ m (startGhost o.nm pn m) C.B (seenStat C) := @start_rows Φ C C.B _ m o.nm pn R (seenStat C)
  refine @Inv.mk Φ m _ C.B (full o pn) hc ⟨R.marks, ?_, hR, start_holds R, start_eq R, F.reds (start_forms R), F.native, ?_, F.types, T, ⟨by omega, fun p hp => by omega, fun e he => by omega⟩⟩
  · exact {
      home := F.home, type := F.type, known := F.known, row := F.row, quot := F.quot, lits := F.lits, litTyped := F.litTyped
      atoms := fun t tt h => term_atoms h, uses := F.uses
      used := fun t h1 h2 h3 h4 => Option.isSome_iff_exists.mpr ⟨_, term_some.mpr ⟨h1, hu t h1 h2 h3 h4, rfl⟩⟩
      sort := fun t tt h k => term_sort hn hw h k
      binder := fun t A b h => term_binder h
      letE := fun t A v b h => term_let h
      stamp := by have := R.old.2.2; have := R.ser.2.1; show rd m .gl 99 ≤ _; omega
      opened := fun c _ h _ => absurd h (Nat.ne_of_lt R.old.2.2) }
  · exact ⟨fun a n => rfl, fun a n => rfl, F.litNames⟩

end Soulgem.R
