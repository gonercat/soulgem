module

public import Soulgem.Statement.Format
public import Soulgem.Statement.Grammar

/-! What `Denotes` guarantees: one meaning per file. Then the lines of a text, for a forward reader. -/

@[expose] public section

namespace Soulgem

theorem denotes_unique {b : Bytes} {f g : File} (hf : Denotes b f) (hg : Denotes b g) : f = g :=
  Option.some.inj (hf.symm.trans hg)

theorem denotes_iff {b : Bytes} {f : File} :
    Denotes b f ↔ ∃ s : String, s.toByteArray.data.toList = b ∧ File.read s.toList = some f := by
  simp only [Denotes, readSpec, Option.bind_eq_some_iff, String.fromUTF8?]
  constructor
  · rintro ⟨s, h, hf⟩
    split at h
    · cases h; exact ⟨_, by simp [String.fromUTF8], hf⟩
    · cases h
  · rintro ⟨s, rfl, hf⟩
    exact ⟨s, by simp [String.fromUTF8, s.isValidUTF8], hf⟩

theorem mapM_some_iff {α β : Type} {f : α → Option β} {l : List α} {m : List β} :
    l.mapM f = some m ↔ l.map f = m.map some := by
  induction l generalizing m with
  | nil => cases m <;> simp
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, List.map_cons]
    cases m with
    | nil => simp
    | cons b m => simp [ih]

theorem lines_line {l : List Char} (h : '\n' ∉ l) (t : List Char) :
    lines (l ++ '\n' :: t) = l :: lines t := by
  induction l with
  | nil => simp [lines]
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [lines, ih h.2, Ne.symm h.1]

end Soulgem
