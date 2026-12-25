module

public import Soulgem.Checker.Report.Covered
public import Soulgem.Checker.Report.Printer
public import Soulgem.Whole.Whole

@[expose] public section

namespace Soulgem

open R (Mem Loc rd)
open Layout (Base T view Names Owns Spelled Named ownNames program program_ok written)

variable {Φ : Table} {f : File}

structure Arrays (record : Nat → Option Name) (out : Name → Bool) (m : Mem) (f : File) (b : Bytes) (bs : Base)
    (E : Nat → Name) (S : Nat → Tree) : Prop where
  own : Owns bs m f.Usual
  outside : ∀ r c, record r = some c → (rd m .co r ≠ 0 ↔ out c = true)
  stated : ∀ r ≤ view m 88 8, rd m .ck r = 1 → Layout.Kept m r → ∃ c v l, .thm c v l ∈ f.decls ∧ record r = some c.name ∧
    S r = c.type ∧ T bs m (rd m .ct r) (S r)
  entry : ∀ i < view m 88 8, Layout.Named m i → Spelled m (view m 86 i) (E i)
  cover : ∀ d ∈ f.decls, ∀ a ∈ d.names, ∃ i < view m 88 8, E i = a
  decl : ∀ i < view m 88 8, ∃ d ∈ f.decls, E i ∈ d.names ∧
    if d.isSafe then ∃ x ∈ d.consts, record (i + 1) = some (Φ.home x.name) else rd m .co (i + 1) ≠ 0
  length : view m 88 0 = b.length

structure Reports (f : File) (ls : List Line) : Prop where
  unproved : ∀ a, f.Unproved a ↔ .unproved a ∈ ls
  line : ∀ l ∈ ls, match l with
    | .unproved _ => True
    | .true φ => ∃ d ∈ f.decls, ∃ t, d.Proves t φ.tree ∧ (∀ c ∈ φ.tree.uses, f.Usual c) ∧ ¬ f.Unproved t
    | .note t => printable t
    | .accept .. => False

variable {m : Mem} {b : Bytes} {bs : Base} {E : Nat → Name} {S : Nat → Tree} {record : Nat → Option Name} {rank : Name → Nat}
  {out : Name → Bool} {B : Blocks Φ}

theorem report_ok (hP : Passed f Φ) (hm : ∀ c ∈ Φ.safe, Mark B rank out c (f.proof c))
    (A : Arrays (Φ := Φ) record out m f b bs E S) (P : R.Fn → R.Stmt) (k : Nat) (l : Loc) :
    Layout.wp P k program (fun m' l' => ∃ ls, Reports f ls ∧
      written m' (l' 2) = (Output.accept b.length ls).text) m l := by
  have N : Names m bs f.Usual E S := { A.own with
    entry := A.entry, stated := fun r h0 h k => let ⟨_, _, _, _, _, _, h⟩ := A.stated r h0 h k; h }
  refine R.wp_mono (program_ok N) ?_
  rintro m' l' ⟨ls, L, hw⟩
  refine ⟨ls, ?_, by rw [hw, A.length]⟩
  have named {i : Nat} (hi : i < view m 88 8) : f.Unproved (E i) ↔ Named m i := by
    obtain ⟨d, hd, ha, h⟩ := A.decl i hi
    split at h
    · next hs =>
      obtain ⟨x, hx, hr⟩ := h
      rw [hP.unproved_iff hm hd hs hx ha, ← A.outside _ _ hr]; rfl
    · next hs => exact ⟨fun _ => h, fun _ => .inl ⟨d, hd, ha, Bool.eq_false_iff.mpr hs⟩⟩
  constructor
  · refine fun a => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨d, hd, ha⟩ : ∃ d ∈ f.decls, a ∈ d.names := by
        rcases h with ⟨d, hd, ha, -⟩ | ⟨x, hn, ⟨c, u, hc, rfl⟩, -⟩
        · exact ⟨d, hd, ha⟩
        · have : ∀ {y}, f.Needs a y → y = a ∨ ∃ d ∈ f.decls, a ∈ d.names := fun h => by
            induction h with
            | self => exact .inl rfl
            | step _ hd hb _ ih => exact .inr (ih.elim (fun e => ⟨_, hd, e ▸ hb⟩) id)
          rcases this hn with e | h
          · exact ⟨_, hc, e ▸ .head _⟩
          · exact h
      obtain ⟨i, hi, rfl⟩ := A.cover d hd a ha
      exact L.all i hi ((named hi).mp h)
    · rcases L.only _ h with ⟨i, hi, h1, h2⟩ | ⟨r, φ, -, -, -, -, -, -, h2⟩
      · cases h2; exact (named hi).mpr h1
      · cases h2
  · intro l hl
    rcases L.only _ hl with ⟨i, hi, h1, rfl⟩ | ⟨r, φ, h0, h1, h2, hk, h3, h4, rfl⟩
    · trivial
    · obtain ⟨c, v, all, hd, hn, ht, -⟩ := A.stated r h0 h1 hk
      refine ⟨_, hd, c.name, ⟨rfl, ht.symm.trans h3⟩, h4, fun h => ?_⟩
      have h6 := (hP.unproved_iff hm hd rfl (.head _) (.head _)).mp h
      have h7 := hP.statement (Passed.mem_infos hd (.head _))
      rw [Φ.home_eq h7.2.1 h7.2.2, ← A.outside _ _ hn] at h6
      exact h6 h2

theorem reportOk {S : Store} {P : Program S} {p : R.Fn → R.Stmt}
    (h : ∀ F b f Φ (C : S.Ctx Φ) t, P.Tied F b f → Passed f Φ → P.For C F f → P.report F t →
      ∃ record m k l m' l' bs E T, Arrays (Φ := Φ) record (S.out C) m f b bs E T ∧
        program.exec p k m l = .go m' l' ∧ written m' (l' 2) = t) :
    P.ReportOk := by
  intro F b f Φ C hT hg hC hm t hr
  obtain ⟨record, m, k, l, m', l', bs, E, T, hA, h1, h2⟩ := h F b f Φ C t hT hg hC hr
  rw [hC.proofs] at hm
  have := report_ok hg hm hA p k l
  simp only [R.wp, h1] at this
  obtain ⟨ls, R, h3⟩ := this
  exact ⟨ls, h2.symm.trans h3, R.unproved, R.line⟩

end Soulgem
