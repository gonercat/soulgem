module

public import Soulgem.Statement.DenotesDef
public import Soulgem.Statement.Grammar

/-! `Short.Spells` is what `Json.parse` reads. -/

@[expose] public section

namespace Soulgem.Short

open Soulgem.Json (Text Elements Members Ws)

theorem decimal_eq (ds : List Char) : Json.decimal ds = Nat.ofDigitChars 10 ds 0 :=
  Nat.ofDigitChars_eq_foldl.symm

theorem toDigits_ne_zero (n : Nat) (hn : 0 < n) (t : List Char) : Nat.toDigits 10 n ≠ '0' :: t := by
  induction n using Nat.strongRecOn generalizing t with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · next h =>
      intro e
      have : n.digitChar = '0' := by injection e
      have := Nat.digitChar_eq_zero.mp this
      omega
    · next h =>
      have h1 := ih (n / 10) (by omega) (by omega)
      intro e
      cases h2 : Nat.toDigits 10 (n / 10) with
      | nil => exact Nat.toDigits_ne_nil h2
      | cons c u =>
        rw [h2, List.cons_append] at e
        injection e with e1
        exact h1 u (by rw [h2, e1])

theorem digitChar_sub {c : Char} (h : c.isDigit) :
    c.toNat - '0'.toNat < 10 ∧ (c.toNat - '0'.toNat).digitChar = c := by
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

theorem ofDigits_pos (p : List Char) : p ≠ [] → (∀ c ∈ p, c.isDigit) → (∀ t, p ≠ '0' :: t) →
    0 < Nat.ofDigitChars 10 p 0 ∧ Nat.toDigits 10 (Nat.ofDigitChars 10 p 0) = p := by
  suffices H : ∀ q : List Char, q ≠ [] → (∀ c ∈ q, c.isDigit) → (∀ t, q.reverse ≠ '0' :: t) →
      0 < Nat.ofDigitChars 10 q.reverse 0 ∧
        Nat.toDigits 10 (Nat.ofDigitChars 10 q.reverse 0) = q.reverse by
    intro h1 h2 h3
    have := H p.reverse (by simpa using h1) (by simpa using h2) (by simpa using h3)
    simpa using this
  intro q
  induction q with
  | nil => intro h; exact absurd rfl h
  | cons c q ih =>
    intro _ h2 h3
    obtain ⟨hc, hd⟩ := digitChar_sub (h2 c (by simp))
    have e : Nat.ofDigitChars 10 (c :: q).reverse 0 =
        10 * Nat.ofDigitChars 10 q.reverse 0 + (c.toNat - '0'.toNat) := by
      rw [List.reverse_cons, Nat.ofDigitChars_append, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
    rw [e]
    cases q with
    | nil =>
      simp only [List.reverse_nil, Nat.ofDigitChars_nil, Nat.mul_zero, Nat.zero_add, List.reverse_cons,
        List.nil_append] at h3 ⊢
      refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, by rw [Nat.toDigits_of_lt_base hc, hd]⟩
      rw [h0] at hd
      exact h3 [] (by rw [← hd, Nat.digitChar_eq_zero.mpr rfl])
    | cons d q =>
      obtain ⟨h4, h5⟩ := ih (by simp) (fun x hx => h2 x (by simp [hx])) fun t ht =>
        h3 (t ++ [c]) (by rw [List.reverse_cons, ht]; rfl)
      refine ⟨by omega, ?_⟩
      rw [← Nat.toDigits_append_toDigits (by decide) h4 hc, h5, Nat.toDigits_of_lt_base hc, hd]
      simp

theorem natural_iff_repr (p : List Char) (n : Nat) :
    Json.natural p = some (n, []) ↔ p = n.repr.toList := by
  rw [Json.natural_iff, Nat.toList_repr]
  constructor
  · rintro (⟨t, rfl, rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩)
    · exact (Nat.toDigits_zero 10).symm
    · have h5 := List.takeWhile_append_dropWhile (p := Char.isDigit) (l := p)
      rw [← h4, List.append_nil] at h5
      rw [h5] at h2 h3
      rw [h3, decimal_eq, (ofDigits_pos p h2 (h5 ▸ Json.digits_takeWhile p) h1).2]
  · rintro rfl
    by_cases hn : n = 0
    · subst hn; exact .inl ⟨[], Nat.toDigits_zero 10, rfl, rfl⟩
    · have h : ∀ c ∈ Nat.toDigits 10 n, c.isDigit := fun c hc =>
        Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
      have h1 := List.takeWhile_append_of_pos (l₂ := []) h
      have h2 := List.dropWhile_append_of_pos (l₂ := []) h
      simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at h1 h2
      refine .inr ⟨toDigits_ne_zero n (by omega), ?_, ?_, h2.symm⟩
      · rw [h1]; exact Nat.toDigits_ne_nil
      · rw [h1, decimal_eq, Nat.ofDigitChars_ten_toDigits]

theorem repr_ne_minus (n : Nat) (t : List Char) : n.repr.toList ≠ '-' :: t := by
  intro e
  have : '-' ∈ Nat.toDigits 10 n := by rw [← Nat.toList_repr, e]; simp
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) this) (by decide)

theorem number_iff (p : List Char) (n : Int) :
    Json.number p = some (n, []) ↔ p = n.repr.toList ∨ p = "-0".toList ∧ n = 0 := by
  have hz : (0 : Nat).repr.toList = ['0'] := by rw [Nat.toList_repr]; exact Nat.toDigits_zero 10
  unfold Json.number
  split
  · next s =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨m, _, h1, rfl, rfl⟩
      rw [natural_iff_repr] at h1
      subst h1
      cases m with
      | zero => exact .inr ⟨by rw [hz]; rfl, rfl⟩
      | succ m => exact .inl (by
          show _ = (Int.negSucc m).repr.toList
          rw [Int.repr_eq_ite, ite_eq_right (by omega), String.toList_append]
          show _ = '-' :: (m + 1).repr.toList
          rfl)
    · rintro (h | ⟨h, rfl⟩)
      · rw [Int.repr_eq_ite] at h
        split at h
        · exact absurd h.symm (repr_ne_minus _ _)
        · next hn =>
          rw [String.toList_append] at h
          have h : '-' :: s = '-' :: (-n).toNat.repr.toList := h
          injection h with _ h
          exact ⟨(-n).toNat, [], (natural_iff_repr _ _).mpr h, by omega, rfl⟩
      · have h : '-' :: s = ['-', '0'] := h
        injection h with _ h
        exact ⟨0, [], (natural_iff_repr _ _).mpr (h.trans hz.symm), rfl, rfl⟩
  · next h0 =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨m, _, h1, rfl, rfl⟩
      refine .inl (((natural_iff_repr _ _).mp h1).trans ?_)
      rw [Int.repr_eq_ite, ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast]
    · rintro (h | ⟨h, rfl⟩)
      · rw [Int.repr_eq_ite] at h
        split at h
        · exact ⟨n.toNat, [], (natural_iff_repr _ _).mpr h, by omega, rfl⟩
        · rw [String.toList_append] at h
          exact absurd h (h0 _)
      · exact absurd h (h0 _)

theorem chars_iff (s cs : List Char) : Chars s cs ↔ Json.Chars s cs := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | plain h1 h2 _ ih =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
      exact .plain h1 h2.1 h2.2 ih
    | short h _ ih => exact .short h ih
    | hex h1 h2 _ ih => exact .hex h1 h2 ih
    | @pair _ _ _ _ _ _ _ _ h l _ _ h1 h2 h3 h4 _ ih =>
      have := Json.Chars.pair h1 h3 (by omega) (by omega) (by omega) (by omega) ih
      rwa [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
  · intro h
    induction h with
    | nil => exact .nil
    | plain h1 h2 h3 _ ih => exact .plain h1 (by simp [h2, h3]) ih
    | short h _ ih => exact .short h ih
    | hex h1 h2 _ ih => exact .hex h1 h2 ih
    | @pair _ _ _ _ _ _ _ _ n m _ _ h1 h2 h3 h4 h5 h6 _ ih =>
      exact .pair (h := n - 0xD800) (l := m - 0xDC00) (h1.trans (congrArg some (by omega))) (by omega)
        (h2.trans (congrArg some (by omega))) (by omega) ih

def Padded (j : Json) (s : List Char) : Prop := ∃ w p w', s = w ++ p ++ w' ∧ Ws w ∧ Text p j ∧ Ws w'

theorem ws_two {w w' : List Char} (h : Ws w) (h' : Ws w') : Ws (w ++ w') := fun c hc =>
  (List.mem_append.mp hc).elim (h c) (h' c)

theorem ws_nil : Ws [] := by simp [Ws]

theorem text_bare {j p} (h : Text p j) : Padded j p := ⟨[], p, [], by simp, ws_nil, h, ws_nil⟩

theorem elements_of (x : Json × List Char) (xs : List (Json × List Char)) :
    (∀ y ∈ x :: xs, Padded y.1 y.2) → ∃ w t,
      [','].intercalate ((x :: xs).map (·.2)) ++ [']'] = w ++ t ∧ Ws w ∧
        Elements t ((x :: xs).map (·.1)) := by
  induction xs generalizing x with
  | nil =>
    intro h
    obtain ⟨w, p, w', e, h1, h2, h3⟩ := h x (by simp)
    exact ⟨w, p ++ w' ++ [']'], by simp [e], h1, .last h2 h3⟩
  | cons y ys ih =>
    intro h
    obtain ⟨w, p, w', e, h1, h2, h3⟩ := h x (by simp)
    obtain ⟨u, t, e', h4, h5⟩ := ih y fun z hz => h z (by simp only [List.mem_cons] at hz ⊢; exact .inr hz)
    refine ⟨w, p ++ w' ++ ',' :: u ++ t, ?_, h1, .more h2 h3 h4 h5⟩
    simp only [List.map_cons, List.intercalate_cons_cons, List.append_assoc] at e' ⊢
    rw [e', e]; simp

theorem key_of {k : String} {s : List Char} (h : Padded (.str k) s) :
    ∃ w p w', s = w ++ '"' :: p ++ '"' :: w' ∧ Ws w ∧ Json.Chars p k.toList ∧ Ws w' := by
  obtain ⟨w, p, w', rfl, h1, h2, h3⟩ := h
  generalize hj : Json.str k = j at h2
  cases h2 with
  | @str s cs h => cases hj; exact ⟨w, s, w', by simp, h1, by simpa using h, h3⟩
  | _ => cases hj

theorem members_of (x : (String × List Char) × (Json × List Char)) (xs) :
    (∀ y ∈ x :: xs, Padded (.str y.1.1) y.1.2 ∧ Padded y.2.1 y.2.2) → ∃ w t,
      [','].intercalate ((x :: xs).map fun x => x.1.2 ++ ':' :: x.2.2) ++ ['}'] = w ++ t ∧ Ws w ∧
        Members t ((x :: xs).map fun x => (x.1.1, x.2.1)) := by
  induction xs generalizing x with
  | nil =>
    intro h
    obtain ⟨hk, w₁, p, w₂, e, h1, h2, h3⟩ := h x (by simp)
    obtain ⟨w, k, w', e', h4, h5, h6⟩ := key_of hk
    have := Members.last h5 h6 h1 h2 h3
    rw [String.ofList_toList] at this
    exact ⟨w, _, by simp [e, e'], h4, this⟩
  | cons y ys ih =>
    intro h
    obtain ⟨hk, w₁, p, w₂, e, h1, h2, h3⟩ := h x (by simp)
    obtain ⟨w, k, w', e', h4, h5, h6⟩ := key_of hk
    obtain ⟨u, t, e'', h7, h8⟩ :=
      ih y fun z hz => h z (by simp only [List.mem_cons] at hz ⊢; exact .inr hz)
    have := Members.more h5 h6 h1 h2 h3 h7 h8
    rw [String.ofList_toList] at this
    refine ⟨w, _, ?_, h4, this⟩
    simp only [List.map_cons, List.intercalate_cons_cons, List.append_assoc] at e'' ⊢
    rw [e'', e, e']; simp

theorem padded_of {j : Json} {s : List Char} (h : Spells j s) : Padded j s := by
  induction h with
  | null => exact text_bare .null
  | true => exact text_bare .true
  | false => exact text_bare .false
  | num n => exact text_bare (.num ((number_iff _ _).mpr (.inl rfl)))
  | negZero => exact text_bare (.num ((number_iff _ _).mpr (.inr ⟨rfl, rfl⟩)))
  | str h => exact text_bare (.str ((chars_iff _ _).mp h))
  | @arr xs w _ hw ih =>
    cases xs with
    | nil => exact text_bare (by simpa using Text.arr₀ hw)
    | cons x xs =>
      obtain ⟨u, t, e, h1, h2⟩ := elements_of x xs ih
      have := Text.arr (ws_two hw h1) h2
      refine text_bare ?_
      rw [List.append_assoc, e]
      simpa using this
  | @obj xs w _ _ hw ih1 ih2 =>
    cases xs with
    | nil => exact text_bare (by simpa using Text.obj₀ hw)
    | cons x xs =>
      obtain ⟨u, t, e, h1, h2⟩ := members_of x xs fun y hy => ⟨ih1 y hy, ih2 y hy⟩
      have := Text.obj (ws_two hw h1) h2
      refine text_bare ?_
      rw [List.append_assoc, e]
      simpa using this
  | pad h1 _ h2 ih =>
    obtain ⟨w, p, w', rfl, h3, h4, h5⟩ := ih
    exact ⟨_, p, _, by simp only [List.append_assoc], ws_two h1 h3, h4, ws_two h5 h2⟩

theorem Spells.lead {j w s} (h : Ws w) (hs : Spells j s) : Spells j (w ++ s) := by
  simpa using Spells.pad h hs ws_nil

theorem Spells.trail {j w s} (hs : Spells j s) (h : Ws w) : Spells j (s ++ w) := by
  simpa using Spells.pad ws_nil hs h

theorem spells_key {k cs w} (h : Json.Chars k cs) (hw : Ws w) :
    Spells (.str (.ofList cs)) ('"' :: k ++ '"' :: w) := by
  have := (Spells.str ((chars_iff _ _).mpr h)).trail hw
  simpa using this

theorem elements_ne {t vs} (h : Elements t vs) : vs ≠ [] := by cases h <;> simp

theorem members_ne {t vs} (h : Members t vs) : vs ≠ [] := by cases h <;> simp

theorem lead_first (w s : List Char) (ts : List (List Char)) :
    [','].intercalate ((w ++ s) :: ts) = w ++ [','].intercalate (s :: ts) := by
  cases ts <;> simp

mutual

theorem spells_text {p j} (h : Text p j) : Spells j p := by
  cases h with
  | null => exact .null
  | true => exact .true
  | false => exact .false
  | num h =>
    rcases (number_iff _ _).mp h with rfl | ⟨rfl, rfl⟩
    · exact .num _
    · exact .negZero
  | str h => exact .str ((chars_iff _ _).mpr h)
  | arr₀ h => simpa using Spells.arr (xs := []) (by simp) h
  | obj₀ h => simpa using Spells.obj (xs := []) (by simp) (by simp) h
  | arr h1 h2 =>
    obtain ⟨xs, h3, rfl, rfl⟩ := spells_elements h2
    simpa using Spells.arr h3 h1
  | obj h1 h2 =>
    obtain ⟨xs, h3, h4, rfl, rfl⟩ := spells_members h2
    simpa using Spells.obj h3 h4 h1

theorem spells_elements {t vs} (h : Elements t vs) : ∃ xs : List (Json × List Char),
    (∀ x ∈ xs, Spells x.1 x.2) ∧ vs = xs.map (·.1) ∧
      t = [','].intercalate (xs.map (·.2)) ++ [']'] := by
  cases h with
  | @last s v w h1 h2 =>
    exact ⟨[(v, s ++ w)], by simpa using (spells_text h1).trail h2, rfl, by simp⟩
  | @more s v w w' t vs h1 h2 h3 h4 =>
    obtain ⟨xs, h5, rfl, rfl⟩ := spells_elements h4
    cases xs with
    | nil => exact absurd rfl (elements_ne h4)
    | cons x xs =>
      refine ⟨(v, s ++ w) :: (x.1, w' ++ x.2) :: xs, ?_, rfl, by simp [lead_first]⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (spells_text h1).trail h2
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact (h5 x (by simp)).lead h3
        · exact h5 y (by simp [hy])

theorem spells_members {t vs} (h : Members t vs) :
    ∃ xs : List ((String × List Char) × (Json × List Char)),
      (∀ x ∈ xs, Spells (.str x.1.1) x.1.2) ∧ (∀ x ∈ xs, Spells x.2.1 x.2.2) ∧
        vs = xs.map (fun x => (x.1.1, x.2.1)) ∧
          t = [','].intercalate (xs.map fun x => x.1.2 ++ ':' :: x.2.2) ++ ['}'] := by
  cases h with
  | @last k cs w w' s v w'' h1 h2 h3 h4 h5 =>
    exact ⟨[((.ofList cs, '"' :: k ++ '"' :: w), (v, w' ++ s ++ w''))],
      by simpa using spells_key h1 h2, by simpa using Spells.pad h3 (spells_text h4) h5, rfl, by simp⟩
  | @more k cs w w' s v w'' w₃ t vs h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨xs, h8, h9, rfl, rfl⟩ := spells_members h7
    cases xs with
    | nil => exact absurd rfl (members_ne h7)
    | cons x xs =>
      refine ⟨((.ofList cs, '"' :: k ++ '"' :: w), (v, w' ++ s ++ w'')) ::
        ((x.1.1, w₃ ++ x.1.2), x.2) :: xs, ?_, ?_, rfl, by simp [lead_first]⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact spells_key h1 h2
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact (h8 x (by simp)).lead h6
          · exact h8 y (by simp [hy])
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .pad h3 (spells_text h4) h5
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact h9 x (by simp)
          · exact h9 y (by simp [hy])

end

theorem spells_iff (j : Json) (s : List Char) : Spells j s ↔ Json.parse s = some j := by
  rw [Json.parse_iff]
  refine ⟨padded_of, ?_⟩
  rintro ⟨w, p, w', rfl, h1, h2, h3⟩
  exact .pad h1 (spells_text h2) h3

end Soulgem.Short
