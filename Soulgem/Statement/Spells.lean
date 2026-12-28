module

public import Soulgem.Statement.DenotesDef

/-! Texts of numbers, lists and objects built from their parts, and the lines of a file read one after another. -/

@[expose] public section

namespace Soulgem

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

namespace Short

@[simp] theorem record_obj {α : Type} {n : Nat} {r : Option α} {kvs : List (String × Json)} : record n r (.obj kvs) = if kvs.length = n then r else none := rfl
@[simp] theorem get_obj {α : Type} {kvs : List (String × Json)} {k : String} {item : Json → Option α} : get (.obj kvs) k item = (kvs.lookup k).bind item := rfl

theorem record_some {α : Type} {n : Nat} {r : Option α} {v : Json} {a : α} (h : record n r v = some a) : r = some a := by
  cases v <;> simp only [record, reduceCtorEq] at h
  split at h <;> first | exact h | cases h

theorem get_some {α : Type} {v : Json} {k : String} {item : Json → Option α} {a : α} (h : get v k item = some a) : ∃ j, item j = some a := by
  cases v <;> simp only [get, reduceCtorEq] at h
  obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h; exact ⟨j, h⟩

theorem blank_nil : Blank [] := nofun

theorem Spells.lead {j w s} (h : Blank w) (hs : Spells j s) : Spells j (w ++ s) := by
  simpa using Spells.pad h hs blank_nil

theorem Spells.trail {j w s} (hs : Spells j s) (h : Blank w) : Spells j (s ++ w) := by
  simpa using Spells.pad blank_nil hs h

def Elements (t : List Char) (vs : List Json) : Prop :=
  ∃ (x : Json × List Char) (xs : List (Json × List Char)), (∀ y ∈ x :: xs, Spells y.1 y.2) ∧ vs = (x :: xs).map (·.1) ∧ t = [','].intercalate ((x :: xs).map (·.2)) ++ [']']

def Members (t : List Char) (vs : List (String × Json)) : Prop :=
  ∃ (x : (String × List Char) × (Json × List Char)) (xs : List ((String × List Char) × (Json × List Char))), (∀ y ∈ x :: xs, Spells (.str y.1.1) y.1.2 ∧ Spells y.2.1 y.2.2) ∧
    vs = (x :: xs).map (fun x => (x.1.1, x.2.1)) ∧ t = [','].intercalate ((x :: xs).map (fun x => x.1.2 ++ ':' :: x.2.2)) ++ ['}']

theorem lead_first (w s : List Char) (ts : List (List Char)) :
    [','].intercalate ((w ++ s) :: ts) = w ++ [','].intercalate (s :: ts) := by
  cases ts <;> simp

theorem Elements.last {s x w} (h : Spells x s) (hw : Blank w) : Elements (s ++ w ++ [']']) [x] :=
  ⟨(x, s ++ w), [], by simpa using h.trail hw, rfl, by simp⟩

theorem Elements.more {s x w w' t xs} (h : Spells x s) (hw : Blank w) (hw' : Blank w') :
    Elements t xs → Elements (s ++ w ++ ',' :: w' ++ t) (x :: xs)
  | ⟨y, ys, a, e, e'⟩ => e ▸ e' ▸ ⟨(x, s ++ w), (y.1, w' ++ y.2) :: ys, by
      simp only [List.forall_mem_cons] at a ⊢; exact ⟨h.trail hw, a.1.lead hw', a.2⟩, rfl, by simp [lead_first]⟩

theorem spells_key {k cs w} (h : Chars k cs) (hw : Blank w) : Spells (.str (.ofList cs)) ('"' :: k ++ '"' :: w) := by
  simpa using (Spells.str h).trail hw

theorem Members.last {k cs w w' s v w''} (hk : Chars k cs) (hw : Blank w) (hw' : Blank w') (h : Spells v s) (hw'' : Blank w'') :
    Members ('"' :: k ++ '"' :: w ++ ':' :: w' ++ s ++ w'' ++ ['}']) [(.ofList cs, v)] :=
  ⟨((.ofList cs, '"' :: k ++ '"' :: w), (v, w' ++ s ++ w'')), [], by simpa using ⟨spells_key hk hw, by simpa using Spells.pad hw' h hw''⟩,
    rfl, by simp⟩

theorem Members.more {k cs w w' s v w'' w₃ t kvs} (hk : Chars k cs) (hw : Blank w) (hw' : Blank w') (h : Spells v s) (hw'' : Blank w'')
    (h₃ : Blank w₃) : Members t kvs → Members ('"' :: k ++ '"' :: w ++ ':' :: w' ++ s ++ w'' ++ ',' :: w₃ ++ t) ((.ofList cs, v) :: kvs)
  | ⟨y, ys, a, e, e'⟩ => e ▸ e' ▸ ⟨((.ofList cs, '"' :: k ++ '"' :: w), (v, w' ++ s ++ w'')), ((y.1.1, w₃ ++ y.1.2), y.2) :: ys, by
      simp only [List.forall_mem_cons] at a ⊢
      exact ⟨⟨spells_key hk hw, .pad hw' h hw''⟩, ⟨a.1.1.lead h₃, a.1.2⟩, a.2⟩, rfl, by simp [lead_first]⟩

theorem Elements.arr {w s xs} (hw : Blank w) : Elements s xs → Spells (.arr xs) ('[' :: w ++ s)
  | ⟨_, _, a, e, e'⟩ => by rw [e, e']; simpa only [List.append_assoc] using Spells.arr a hw

theorem Members.obj {w s kvs} (hw : Blank w) : Members s kvs → Spells (.obj kvs) ('{' :: w ++ s)
  | ⟨_, _, a, e, e'⟩ => by rw [e, e']; simpa only [List.append_assoc] using Spells.obj (fun x h => (a x h).1) (fun x h => (a x h).2) hw

theorem digitChar_sub {c : Char} (h : c.isDigit) : c.toNat - '0'.toNat < 10 ∧ (c.toNat - '0'.toNat).digitChar = c := by
  have h1 := Char.isDigit_iff_toNat.mp h
  have h2 : '0'.toNat = 48 := rfl
  have h3 : '9'.toNat = 57 := rfl
  rw [h2, h3] at h1
  rw [h2]
  refine ⟨by omega, ?_⟩
  have h4 := Nat.toNat_digitChar_sub_48_of_lt_ten (n := c.toNat - 48) (by omega)
  have h5 := Char.isDigit_iff_toNat.mp
    (show (c.toNat - 48).digitChar.isDigit by rw [Nat.isDigit_digitChar]; exact decide_eq_true (by omega))
  rw [h2, h3] at h5
  rw [← Char.ofNat_toNat (c.toNat - 48).digitChar, ← Char.ofNat_toNat c]
  congr 1
  simp only [Char.ofNat_toNat]
  omega

/-- Digits that do not start with `0` are the numeral of their value. -/
theorem repr_digits {c : Char} (h0 : c ≠ '0') {ds : List Char} (h : ∀ d ∈ c :: ds, d.isDigit) :
    (Nat.ofDigitChars 10 (c :: ds) 0).repr.toList = c :: ds := by
  suffices H : ∀ q : List Char, (∀ d ∈ q, d.isDigit) → 0 < Nat.ofDigitChars 10 (c :: q.reverse) 0 ∧
      Nat.toDigits 10 (Nat.ofDigitChars 10 (c :: q.reverse) 0) = c :: q.reverse by
    simpa [Nat.toList_repr] using (H ds.reverse fun d hd => h d (by simp at hd; simp [hd])).2
  obtain ⟨hc, hd⟩ := digitChar_sub (h c (by simp))
  intro q
  induction q with
  | nil =>
    intro _
    simp only [List.reverse_nil, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil, Nat.mul_zero, Nat.zero_add]
    exact ⟨Nat.pos_of_ne_zero fun e => h0 (by rw [← hd, e]; exact Nat.digitChar_eq_zero.mpr rfl), by rw [Nat.toDigits_of_lt_base hc, hd]⟩
  | cons d q ih =>
    intro hq
    obtain ⟨h1, h2⟩ := ih fun x hx => hq x (by simp [hx])
    obtain ⟨h3, h4⟩ := digitChar_sub (hq d (by simp))
    rw [List.reverse_cons, ← List.cons_append, Nat.ofDigitChars_append, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
    exact ⟨by omega, by rw [← Nat.toDigits_append_toDigits (by decide) h1 h3, h2, Nat.toDigits_of_lt_base h3, h4]⟩

theorem readLine_some {σ τ : State} {j : Json} (h : readLine σ j = some τ) : (∃ k v d, readDecl σ k v = some d ∧ τ = { σ with decls := σ.decls.push d }) ∨
    (∃ i x, i ∉ σ.names ∧ τ = { σ with names := σ.names.insert i x }) ∨ (∃ i x, i ∉ σ.levels ∧ τ = { σ with levels := σ.levels.insert i x }) ∨
      ∃ i k v t, i ∉ σ.terms ∧ readTerm σ k v = some t ∧ τ = { σ with terms := σ.terms.insert i t } := by
  have ins : ∀ {α : Type} {t t' : Std.HashMap Nat α} {i : Nat} {v : Option α}, define t i v = some t' → i ∉ t ∧ ∃ x, v = some x ∧ t' = t.insert i x := by
    intro α t t' i v h
    unfold define at h
    split at h
    · cases h
    · next hi => obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h; exact ⟨hi, x, h1, rfl⟩
  unfold readLine at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨d, h1, rfl⟩ := h
    exact .inl ⟨_, _, d, h1, rfl⟩
  · next a b =>
    dsimp only at h
    generalize (if a.1 ∈ ["in", "il", "ie"] then (a, b) else (b, a)) = q at h
    obtain ⟨⟨table, i⟩, kind, v⟩ := q
    dsimp only at h
    split at h <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq] at h
    all_goals obtain ⟨n, -, t, h1, rfl⟩ := h; obtain ⟨h2, x, h3, rfl⟩ := ins h1
    · exact .inr (.inl ⟨n, x, h2, rfl⟩)
    · exact .inr (.inr (.inl ⟨n, x, h2, rfl⟩))
    · exact .inr (.inr (.inr ⟨n, _, _, x, h2, h3, rfl⟩))
  · cases h

/-- The lines `ls`, read from `σ` on, lead to `τ`. -/
def Reads : State → List (List Char) → State → Prop
  | σ, [], τ => σ = τ
  | σ, l :: ls, τ => ∃ j υ, Spells j l ∧ readLine σ j = some υ ∧ Reads υ ls τ

theorem Reads.append {τ υ : State} {b : List (List Char)} (h' : Reads υ b τ) : ∀ {a : List (List Char)} {σ : State}, Reads σ a υ → Reads σ (a ++ b) τ
  | [], _, rfl => h'
  | _ :: _, _, ⟨j, ρ, h1, h2, h3⟩ => ⟨j, ρ, h1, h2, Reads.append h' h3⟩

theorem Reads.keep {P : State → Prop} (hP : ∀ {σ j τ}, readLine σ j = some τ → P σ → P τ) {τ : State} :
    ∀ {ls : List (List Char)} {σ : State}, Reads σ ls τ → P σ → P τ
  | [], _, rfl, h => h
  | _ :: _, _, ⟨_, _, _, h2, h3⟩, h => Reads.keep hP h3 (hP h2 h)

theorem reads_iff {τ : State} : ∀ {ls : List (List Char)} {σ : State}, Reads σ ls τ ↔
    ∃ xs : List (Json × List Char), ls = xs.map (·.2) ∧ (∀ x ∈ xs, Spells x.1 x.2) ∧ (xs.map (·.1)).foldlM readLine σ = some τ
  | [], σ => ⟨fun h => ⟨[], rfl, nofun, congrArg some h⟩, fun ⟨xs, h1, _, h3⟩ => by
      cases xs with
      | nil => exact Option.some.inj h3
      | cons => cases h1⟩
  | l :: ls, σ => by
    constructor
    · rintro ⟨j, υ, h1, h2, h3⟩
      obtain ⟨xs, rfl, h4, h5⟩ := reads_iff.mp h3
      exact ⟨(j, l) :: xs, rfl, by simpa using ⟨h1, fun a b => h4 (a, b)⟩, by simpa [h2] using h5⟩
    · rintro ⟨xs, h1, h2, h3⟩
      cases xs with
      | nil => cases h1
      | cons x xs =>
        cases h1
        simp only [List.map_cons, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h3
        obtain ⟨υ, h4, h5⟩ := h3
        exact ⟨_, υ, h2 x (.head _), h4, reads_iff.mpr ⟨xs, rfl, fun y hy => h2 y (.tail _ hy), h5⟩⟩

theorem denotes_iff {b : Bytes} {f : File} : Denotes b f ↔ ∃ (s : String) (l : List Char) (ls : List (List Char)) (σ : State),
    s.toByteArray.data.toList = b ∧ lines s.toList = l :: ls ∧ Spells (.obj [("meta", .obj f.header)]) l ∧ Reads {} ls σ ∧
      σ.decls.toList = f.decls := by
  constructor
  · rintro ⟨s, xs, h1, h2, h3, h4⟩
    unfold readFile at h4
    split at h4
    · next header js e =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h4
      obtain ⟨σ, h4, rfl⟩ := h4
      cases xs with
      | nil => cases e
      | cons x xs =>
        obtain ⟨e1, rfl⟩ := List.cons.inj e
        exact ⟨s, x.2, _, σ, h1, h2, e1 ▸ h3 x (.head _), reads_iff.mpr ⟨xs, rfl, fun y hy => h3 y (.tail _ hy), h4⟩, rfl⟩
    · cases h4
  · rintro ⟨s, l, ls, σ, h1, h2, h3, h4, h5⟩
    obtain ⟨xs, rfl, h6, h7⟩ := reads_iff.mp h4
    exact ⟨s, (_, l) :: xs, h1, h2, by simpa using ⟨h3, fun a b => h6 (a, b)⟩, by
      simp only [readFile, List.map_cons, h7]; exact congrArg (fun d => some (⟨f.header, d⟩ : File)) h5⟩

end Short

end Soulgem
