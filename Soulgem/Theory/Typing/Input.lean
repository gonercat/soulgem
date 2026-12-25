module

public import Soulgem.Statement.Run

/-! When the input of a run is a given text. -/

@[expose] public section

namespace Soulgem

structure Agrees (file : Bytes) (r : ReadEv) : Prop where
  bytes : ∀ i b, r.at i = some b → file[i]? = some b
  eof : r.isEnd = true → file.length ≤ r.off

theorem mapM_range_some {f : Nat → Option UInt8} {n : Nat} {b : Bytes}
    (h : (List.range n).mapM f = some b) :
    b.length = n ∧ ∀ i, i < n → f i = b[i]? := by
  induction n generalizing b with
  | zero => simp at h; subst h; simp
  | succ n ih =>
    rw [List.range_succ, List.mapM_append] at h
    cases h1 : (List.range n).mapM f with
    | none => simp [h1] at h
    | some b' =>
      cases h2 : f n with
      | none => simp [h1, h2] at h
      | some x =>
        simp [h1, h2] at h
        subst h
        obtain ⟨hl, hf⟩ := ih h1
        refine ⟨by simp [hl], fun i hi => ?_⟩
        by_cases hin : i < n
        · rw [hf i hin, List.getElem?_append_left (by omega)]
        · have : i = n := by omega
          subst this
          rw [h2, List.getElem?_append_right (by omega)]
          simp [hl]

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

theorem input_eq_file {rs : List ReadEv} {b file : Bytes} (h : inputOf rs = some b)
    (hf : ∀ r ∈ rs, Agrees file r) : b = file := by
  unfold inputOf at h
  cases he : inputEnd rs with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.bind_some] at h
    obtain ⟨hl, hb⟩ := mapM_range_some h
    have hbyte : ∀ i, i < e → file[i]? = b[i]? := by
      intro i hi
      have h1 := hb i hi
      have h2 : b[i]? = some (b[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [h2] at h1
      obtain ⟨r, hr, hri⟩ := List.exists_of_findSome?_eq_some h1
      rw [h2]
      exact (hf r (by simpa using hr)).bytes i _ hri
    have hend : file.length ≤ e := by
      simp only [inputEnd, Option.map_eq_some_iff] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact (hf r (by simpa using List.mem_of_find?_eq_some hr)).eof (List.find?_some hr)
    apply List.ext_getElem?
    intro i
    by_cases hi : i < e
    · exact (hbyte i hi).symm
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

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
    cases hf : last.reverse.find? ReadEv.isEnd with
    | none =>
      obtain ⟨r, hr, hre⟩ := h.seen
      have := List.find?_eq_none.mp hf r (by simpa using hr)
      simp [hre] at this
    | some r =>
      simp [h.ends r (by simpa using List.mem_of_find?_eq_some hf) (List.find?_some hf)]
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

def cutRun : List ReadEv := [⟨0, 2, [1, 2]⟩, ⟨2, 2, []⟩]

theorem cutRun_input : inputOf cutRun = some [1, 2] := by decide

theorem cutRun_not_file : ¬ ∀ r ∈ cutRun, Agrees [1, 2, 3] r := by
  intro h
  have := (h ⟨2, 2, []⟩ (by decide)).eof (by decide)
  simp at this

def changedRun : List ReadEv := [⟨0, 4, [7, 7]⟩, ⟨2, 4, []⟩, ⟨0, 4, [7, 8]⟩, ⟨2, 4, []⟩]

theorem changedRun_input : inputOf changedRun = some [7, 8] := by decide

def holeRun : List ReadEv := [⟨0, 1, [7]⟩, ⟨2, 4, []⟩]

theorem holeRun_input : inputOf holeRun = none := by decide

end Soulgem
