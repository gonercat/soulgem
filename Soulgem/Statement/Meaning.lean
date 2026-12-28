module

public import Soulgem.Statement.Spells
public import Soulgem.Checker.Report.Output
public import Soulgem.Theory.Gate.Link

/-! No line of a file and no member of an object goes unread, no printed line is the beginning of a longer one, and no record needs itself. -/

@[expose] public section

namespace Soulgem

def State.size (σ : State) : Nat :=
  σ.names.size + σ.levels.size + σ.terms.size + σ.decls.size

theorem State.line_size {σ τ : State} {j : Json} (h : Short.readLine σ j = some τ) : τ.size = σ.size + 1 := by
  rcases Short.readLine_some h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, h1, rfl⟩ | ⟨_, _, h1, rfl⟩ | ⟨_, _, _, _, h1, _, rfl⟩
  · simp only [State.size, Array.size_push]; omega
  all_goals simp only [State.size, Std.HashMap.size_insert, h1, ite_false]; omega

theorem lines_size {τ : State} : ∀ {ls : List (List Char)} {σ : State}, Short.Reads σ ls τ → τ.size = σ.size + ls.length
  | [], _, rfl => rfl
  | _ :: _, _, ⟨_, _, _, h1, h2⟩ => by rw [lines_size h2, State.line_size h1, List.length_cons]; omega

theorem lines_join (s : List Char) :
    (lines s).flatMap (· ++ ['\n']) = s ∨ (lines s).flatMap (· ++ ['\n']) = s ++ ['\n'] := by
  induction s with
  | nil => simp [lines]
  | cons c s ih =>
    unfold lines
    split
    · next h => subst h; simpa using ih
    · split
      · next h => rw [h] at ih; cases s <;> simp_all
      · next h => rw [h] at ih; simpa using ih

/-- The lines of `s` are `s`, up to a missing last newline; the first is the header, and the others are as many as the table entries and
declarations that they define. Two entries are there from the start. -/
theorem denotes_accounts {b : Bytes} {f : File} (h : Short.Denotes b f) :
    ∃ (s : String) (l : List Char) (ls : List (List Char)) (σ : State),
      s.toByteArray.data.toList = b ∧
      ((l :: ls).flatMap (· ++ ['\n']) = s.toList ∨
        (l :: ls).flatMap (· ++ ['\n']) = s.toList ++ ['\n']) ∧
      Short.Spells (.obj [("meta", .obj f.header)]) l ∧
      Short.Reads {} ls σ ∧ σ.decls.toList = f.decls ∧
      ls.length + 2 = σ.names.size + σ.levels.size + σ.terms.size + f.decls.length := by
  obtain ⟨s, l, ls, σ, hs, hl, h1, h2, h3⟩ := Short.denotes_iff.mp h
  refine ⟨s, l, ls, σ, hs, hl ▸ lines_join s.toList, h1, h2, h3, ?_⟩
  have h4 := lines_size h2
  have h0 : State.size {} = 2 := by simp [State.size, Std.HashMap.size_insert]
  rw [h0] at h4
  have h5 : f.decls.length = σ.decls.size := h3 ▸ Array.length_toList
  simp only [State.size] at h4
  omega

/-- A record with as many members as wanted keys, each of them found, has these keys and no other, each once. -/
theorem record_keys {keys : List String} (hk : keys.Nodup) {kvs : List (String × Json)} (hn : kvs.length = keys.length)
    (h : ∀ k ∈ keys, (kvs.lookup k).isSome) : (kvs.map (·.1)).Perm keys :=
  (hk.perm_of_subset (fun k hm => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h k hm)
    obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp hv
    simp) (by simp [hn])).symm

theorem name_head : ∀ {a : Name} {b : UInt8} {r : Bytes}, shownName a = b :: r → b = 46 ∨ b = 35
  | .anonymous, _, _, h => by cases h
  | .str p s, b, r, h | .num p s, b, r, h => by
    cases e : shownName p with
    | nil => simp only [shownName, e, List.nil_append, List.cons.injEq] at h; simp [← h.1]
    | cons c t =>
      simp only [shownName, e, List.cons_append, List.cons.injEq] at h
      exact h.1 ▸ name_head e

theorem spaced_prefix {l m : List Word} {t : Word} (hl : ∀ w ∈ l, ' ' ∉ w) (hm : ∀ w ∈ m, ' ' ∉ w)
    (h : spaced l ++ t = spaced m) : ∃ m', m = l ++ m' := by
  induction l generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons a l ih =>
    cases m with
    | nil => simp [spaced] at h
    | cons b m =>
      simp only [spaced, List.flatMap_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨rfl, h⟩ := space_split a b _ _ (hl a (.head _)) (hm b (.head _)) h
      obtain ⟨m', rfl⟩ := ih (fun w hw => hl w (.tail _ hw)) (fun w hw => hm w (.tail _ hw)) (by simpa [spaced] using h)
      exact ⟨m', rfl⟩

theorem digits_head (n : Nat) : ∃ d r, digits n = d :: r ∧ 48 ≤ d.toNat ∧ d.toNat < 58 := by
  cases h : digits n with
  | nil =>
    have : n.repr.toList = [] := List.map_eq_nil_iff.mp h
    rw [Nat.toList_repr] at this
    exact absurd this Nat.toDigits_ne_nil
  | cons d r => exact ⟨d, r, rfl, digits_range (n := n) (by simp [h])⟩

/-- What ends in ` ;` is not the beginning of a longer `TRUE` or `UNPROVED` line. -/
theorem Line.whole {l : Line} (hl : (∃ a, l = .unproved a) ∨ ∃ φ, l = .true φ) {p t : Bytes}
    (h : p ++ 32 :: 59 :: t = l.text) : t = [] := by
  rcases hl with ⟨a, rfl⟩ | ⟨φ, rfl⟩
  · have h : p ++ 32 :: 59 :: t = (word "UNPROVED").map byte ++ 32 :: (shownName a ++ 32 :: [59]) := by
      simpa [text, word, byte] using h
    have hU : (32 : UInt8) ∉ (word "UNPROVED").map byte := by decide
    have first {r : Bytes} (h : 59 :: r = shownName a ++ 32 :: [59]) : False := by
      cases e : shownName a with
      | nil => simp [e] at h
      | cons b s =>
        rw [e] at h
        have := name_head e
        rw [← (List.cons.inj h).1] at this
        revert this; decide
    by_cases hp : (32 : UInt8) ∈ p
    · obtain ⟨p, q, rfl, hp1⟩ := List.eq_append_cons_of_mem hp
      rw [List.append_assoc] at h
      have h := (byte_split hp1 hU h).2
      by_cases hq : (32 : UInt8) ∈ q
      · obtain ⟨q, r, rfl, hq1⟩ := List.eq_append_cons_of_mem hq
        have h := (byte_split hq1 (name_space a) (by simpa using h)).2
        have := congrArg List.length h
        simp at this; omega
      · simpa using (byte_split hq (name_space a) h).2
    · exact (first (byte_split hp hU h).2).elim
  · obtain ⟨u, v, h1, h2, h3⟩ := List.append_eq_map_iff.mp h
    obtain ⟨c, v, rfl, -, h3⟩ := List.map_eq_cons_iff.mp h3
    obtain ⟨d, v, rfl, h4, rfl⟩ := List.map_eq_cons_iff.mp h3
    have hd := trueText_ascii φ d (h1 ▸ by simp)
    obtain rfl : d = ';' := by
      have h4 := congrArg UInt8.toNat h4
      simp only [byte, UInt8.toNat_ofNat'] at h4
      rw [Nat.mod_eq_of_lt (by omega)] at h4
      exact Char.ext (UInt32.toNat_inj.mp h4)
    rw [trueText_whole (φ := φ) (p := u ++ [c]) (t := v) (by simpa using h1.symm)]
    rfl

theorem name_alone (a : Name) {l : Bytes} (h : (32 : UInt8) ∈ l) : ¬ l <:+: shownName a :=
  fun h' => name_space a (h'.subset h)

namespace Output

variable {Typed : File → Prop} {input : Option Bytes} {r : Output}

theorem lines_cut : ∀ (ls : List Line) (out : Bytes), (∀ l ∈ ls, lineEnd ∉ l.text) →
    out <+: printLines (ls.map Line.text) → ∃ k, completeLines out = (ls.take k).map Line.text
  | [], out, _, h => ⟨0, by rw [List.prefix_nil.mp h]; rfl⟩
  | l :: ls, out, he, ⟨t, h⟩ => by
    have hl := he l (.head _)
    simp only [printLines, List.map_cons, List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
    · by_cases hw : w = []
      · subst hw
        refine ⟨1, ?_⟩
        have := completeLines_printLines [l.text] (by simpa using hl) .nil (by simp)
        simp [printLines] at this
        simp at h1; rw [← h1]; simpa using this
      · refine ⟨0, completeLines_tail _ _ fun hn => ?_⟩
        obtain ⟨w', c, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
        rw [List.concat_eq_append, ← List.append_assoc] at h1
        exact hl ((List.append_inj' h1 rfl).1 ▸ List.mem_append_left _ hn)
    · obtain ⟨k, hk⟩ := lines_cut ls w (fun l h => he l (.tail _ h)) ⟨t, h2.symm⟩
      refine ⟨k + 1, ?_⟩
      have := completeLines_go l.text .nil w hl
      rw [h1, completeLines, List.append_assoc, List.singleton_append, this, hk]
      rfl

theorem Holds.accept_whole (hr : r.Holds Typed input) {out : Bytes} (h : out <+: r.text) {n k : Nat}
    (hl : (Line.accept n k).text ∈ completeLines out) :
    ∃ ls, r = accept n ls ∧ k = ls.length ∧ completeLines out = r.lines.map Line.text := by
  obtain ⟨j, hj⟩ := lines_cut r.lines out hr.ends h
  rw [hj] at hl
  obtain ⟨m, hm, h2⟩ := List.mem_map.mp hl
  cases Line.text_inj h2
  cases r with
  | accept n' ls =>
    have no : ∀ i, Line.accept n k ∉ ls.take i := fun i h => by
      obtain ⟨_, _, _, _, _, _, h2, _⟩ := hr
      exact h2 _ (List.mem_of_mem_take h)
    have h1 := List.mem_of_mem_take hm
    simp only [lines, List.mem_append, List.mem_singleton, Line.accept.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1.resolve_left (by simpa using no ls.length)
    refine ⟨ls, rfl, rfl, ?_⟩
    rw [hj]
    by_cases hlen : (accept n ls).lines.length ≤ j
    · rw [List.take_of_length_le hlen]
    · simp only [lines, List.length_append, List.length_singleton] at hlen
      unfold lines at hm
      rw [List.take_append_of_le_length (by omega)] at hm
      exact absurd hm (no j)
  | other c ts => simpa [lines] using List.mem_of_mem_take hm

end Output

variable {Φ : Table}

theorem Tree.lit_consts {t : Tree} {l : Literal} (hl : l ∈ t.lits) {n : Name}
    (hn : n ∈ (Φ.expand l).names) : Φ.home n ∈ t.consts Φ := by
  induction t with
  | lit l' => cases hl; exact ⟨n, hn, rfl⟩
  | _ => simp_all [Tree.lits, Tree.consts] <;> grind

variable {f : File}

end Soulgem
