module

public import Soulgem.Checker.Records.Rec
public import Soulgem.Checker.Marks.MarksOk

@[expose] public section

namespace Soulgem

variable {Φ : Table}

namespace R

variable {nm pn : Nat → Name} {C : Fixed Φ} {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost}

theorem types_of {B : Judge Φ} [Tabs B] (h : Stated nm C m G) (hl : Levels.Holds nm pn m G) (c : Core m G B) : Types Φ nm m G where
  type := h.type
  list o us ho := (hl.list o us ho).2
  sort t tt ht hk := (h.sort t tt ht hk).2
  dom t D b ht := by
    refine ⟨?_, h.binder t D b (.inr ht)⟩
    cases (c.terms t _ ht).node with
    | pi h1 _ => exact h1

theorem marks_spec [Tabs C.B] (H : RecHost nm C) (L : Levels.Fits nm pn C.B)
    (hP : P .marks = marksP) : MarksSpec C.B P n :=
  marks_ok (nm := nm) C.const (fun _ _ hI => types_of (H.get hI.tabs).toStated (L.has hI.tabs) hI.toCore) hP

end R

end Soulgem
