module

public import Soulgem.Statement.Run

/-! The input of a run and the file that it reads. -/

@[expose] public section

namespace Soulgem

theorem mapM_range_eq {f : Nat → Option UInt8} {b : Bytes}
    (h : ∀ i, i < b.length → f i = b[i]?) : (List.range b.length).mapM f = some b := by
  suffices H : ∀ n, n ≤ b.length → (List.range n).mapM f = some (b.take n) by
    simpa using H b.length (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.mapM_append, ih (by omega)]
    have hx : f n = some (b[n]'(by omega)) := by
      rw [h n (by omega), List.getElem?_eq_getElem]
    rw [List.take_add_one, List.getElem?_eq_getElem (show n < b.length by omega)]
    simp [hx]

/-- The last phase's reads agree with `b` and cover it; only its end was answered with nothing. -/
structure Tiles (b : Bytes) (rs : List ReadEv) : Prop where
  agree : ∀ r ∈ rs, ∀ i x, r.at i = some x → b[i]? = some x
  cover : ∀ i, i < b.length → ∃ r ∈ rs, (r.at i).isSome
  ends : ∀ r ∈ rs, r.isEnd = true → r.off = b.length
  seen : ∃ r ∈ rs, r.isEnd = true

theorem input_of_tiles {b : Bytes} {before last : List ReadEv} (h : Tiles b last) :
    inputOf (before ++ last) = some b := by
  have hend : inputEnd (before ++ last) = some b.length := by
    unfold inputEnd
    rw [List.reverse_append, List.find?_append]
    cases hf : last.reverse.find? ReadEv.isEnd <;> grind [Tiles.seen, Tiles.ends]
  unfold inputOf
  rw [hend, Option.bind_some]
  apply mapM_range_eq
  intro i hi
  unfold lastAt
  rw [List.reverse_append, List.findSome?_append]
  cases hf : last.reverse.findSome? (·.at i) with
  | none =>
    obtain ⟨r, hr, hs⟩ := h.cover i hi
    have := List.findSome?_eq_none_iff.mp hf r (by simpa using hr)
    simp [this] at hs
  | some x =>
    obtain ⟨r, hr, hx⟩ := List.exists_of_findSome?_eq_some hf
    simp [h.agree r (by simpa using hr) i x hx]

/-! ### For a reader of the statement: what `Run.input` has to do with a file -/

/-- The answer `r` is one that `file` gives: its bytes stand there, and an end of file is not before the end. -/
structure Agrees (file : Bytes) (r : ReadEv) : Prop where
  bytes : ∀ i b, r.at i = some b → file[i]? = some b
  eof : r.isEnd = true → file.length ≤ r.off

theorem mapM_row {α β : Type} {f : α → Option β} : ∀ {l : List α} {b : List β}, l.mapM f = some b → l.map f = b.map some
  | [], _, h => by cases h; rfl
  | a :: l, b, h => by
    rw [List.mapM_cons] at h
    cases h1 : f a <;> cases h2 : l.mapM f <;> simp [h1, h2] at h
    subst h; simp [h1, mapM_row h2]

/-- **If all reads of a run agree with one file, its input is that file.** `Run.input` is `inputOf` of the run's reads, of standard input as of a file that the command names. -/
theorem input_eq_file {rs : List ReadEv} {b file : Bytes} (h : inputOf rs = some b) (hf : ∀ r ∈ rs, Agrees file r) : b = file := by
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 (show (inputEnd rs).bind _ = some b from h)
  have h := mapM_row h
  obtain rfl : e = b.length := by simpa using congrArg List.length h
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 he
  have hn := (hf r (by simpa using List.mem_of_find?_eq_some hr)).eof (List.find?_some hr)
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < b.length
  · have h1 := congrArg (·[i]?) h
    simp [hi] at h1
    obtain ⟨r, hr, h2⟩ := List.exists_of_findSome?_eq_some h1
    rw [(hf r (by simpa using hr)).bytes i _ h2]; simp [hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A file that was cut short while it was read: the input ends where the run saw the end. -/
def cutRun : List ReadEv := [⟨0, 2, [1, 2]⟩, ⟨2, 2, []⟩]

theorem cutRun_input : inputOf cutRun = some [1, 2] := by decide

theorem cutRun_not_file : ¬ ∀ r ∈ cutRun, Agrees [1, 2, 3] r := fun h => absurd ((h ⟨2, 2, []⟩ (by decide)).eof (by decide)) (by decide)

/-- A file that changed between two readings: the input is what was read last. -/
def changedRun : List ReadEv := [⟨0, 4, [7, 7]⟩, ⟨2, 4, []⟩, ⟨0, 4, [7, 8]⟩, ⟨2, 4, []⟩]

theorem changedRun_input : inputOf changedRun = some [7, 8] := by decide

/-- A byte that was never read: the run has no input. -/
def holeRun : List ReadEv := [⟨0, 1, [7]⟩, ⟨2, 4, []⟩]

theorem holeRun_input : inputOf holeRun = none := by decide

end Soulgem
