module

public import Soulgem.Checker.StoreTabs
public import Soulgem.Checker.Recursors.RowsOk

@[expose] public section

namespace Soulgem.GateR.Red

open R

variable {M m : Mem} {w : Nat → Tree} {ds : List Decl} {f : File} {Φ : Table} {nm : Nat → Name} {G : Ghost}

theorem type_tab (h : Stores M w ds) (hf : f.decls = ds) (hP : Passed f Φ)
    (F : GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M))
    (K : GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f) (Rd : Reads M nm G) (Fl : Filled M m) (Pt : Points M (rd m .ci)) (B : Brought M w (rd m .ci) G) (L : Lits M)
    {C : Fixed Φ} (hpf : C.pf = f.proof)
    (hG : rd M .dw 0 = 0 → ∀ a ≤ lastName M, G.con a 0 = some (nameOf M a, [])) : TypeTab Φ m G where
  lit k hk h0 := by
    rw [Fl.same .gl (by decide) (by decide) (by decide)] at h0 ⊢
    exact lit_rows h hf hP F K L hG k hk h0
  struct a S hn h0 h1 := by
    obtain ⟨k, e, lt, r⟩ := struct_row h hf hP F K Rd Fl Pt hn h0 h1
    exact ⟨k, e, Nat.lt_of_le_of_lt lt (Nat.lt_trans h.small.1 (by decide)), r⟩
  defn a c hn h0 h1 := by
    rw [Fl.same .ck (by decide) (by decide) (by decide)] at h0
    rw [Fl.same .cp (by decide) (by decide) (by decide)] at h1 ⊢
    have ha : a ≤ lastName M := by rw [Rd.name] at hn; split at hn <;> [assumption; cases hn]
    have hc0 : rd m .ci a ≠ 0 := fun e => by
      have r0 := congrArg BitVec.toNat K.row0
      rw [col (c := .ck) rfl rfl] at r0
      rw [e] at h0; exact absurd (h0.symm.trans r0) (by decide)
    obtain ⟨j, hj, e, -, ea⟩ := Pt.lead a ha hc0
    rw [name_of h hf hP F K Rd ha, ea] at hn
    cases hn
    rw [e] at h0 h1 ⊢
    have r := row_at h hf hP F K Rd B (C := C) hpf hj (by omega) (by omega) (ea ▸ e)
    unfold RowIs at r
    split at r
    · omega
    · next ps A v hd => exact ⟨ps, A, v, hd, r.2.2.2 h1⟩
    all_goals first | omega | exact r.elim

end Soulgem.GateR.Red
