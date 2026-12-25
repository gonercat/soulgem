module

public import Soulgem.Checker.Records.Rec
public import Soulgem.Checker.Marks.MarksOk

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

theorem ConstOnly.of {B : Blocks Φ} (h : R.ConstLaw B) : ConstOnly B := by
  intro c ps A ls hc w hs ⟨e, _, he, _⟩
  obtain ⟨e', _, he', _⟩ := (h c ps A (ps.map .param) hc (by simp)).2 w hs
  have key : ∀ {us : List RawLevel} {e}, w.tr (.const c us) = some e → ∀ {vs : List RawLevel} {e'},
      w.tr (.const c vs) = some e' → us.length = vs.length := by
    intro us e h1 vs e' h2
    simp only [World.tr, go, interp, trConst, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h1 h2
    obtain ⟨_, ⟨i, hi, x, hx, y, hy, h3⟩, _⟩ := h1
    obtain ⟨_, ⟨i', hi', x', hx', y', hy', h4⟩, _⟩ := h2
    cases hi.symm.trans hi'; cases hx.symm.trans hx'; cases hy.symm.trans hy'
    unfold atLevels at h3 h4
    split at h3
    · next a =>
      split at h4
      · next b => simpa using a.trans b.symm
      · cases h4
    · cases h3
  exact (h c ps A ls hc (by simpa using key he he')).2 w hs

namespace R

variable {nm pn : Nat → Name} {C : Fixed Φ} {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost}

theorem types_of {B : Blocks Φ} [Tabs B] (h : Stated nm C m G) (hl : Levels.Holds nm pn m G) (c : Core m G B) : Types Φ nm m G where
  type := h.type
  list o us ho := (hl.list o us ho).2
  sort t tt ht hk := (h.sort t tt ht hk).2
  dom t D b ht := by
    refine ⟨?_, h.binder t D b (.inr ht)⟩
    cases (c.terms t _ ht).node with
    | pi h1 _ => exact h1

theorem marks_spec [Tabs C.B] (H : RecHost nm C) (L : Levels.Fits nm pn C.B)
    (hP : P .marks = marksP) : MarksSpec C.B P n :=
  marks_ok (nm := nm) (.of C.typed) (fun _ _ hI => types_of (H.get hI.tabs).toStated (L.has hI.tabs) hI.toCore) hP

end R

end Soulgem
