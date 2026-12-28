module

public import Soulgem.Statement.Spells

/-! A text has one value, so bytes denote one file. -/

@[expose] public section

namespace Soulgem.Short

def ws (s : List Char) : List Char := s.dropWhile (· ∈ [' ', '\t', '\n', '\r'])

theorem ws_cons {c : Char} (h : c ∉ [' ', '\t', '\n', '\r']) (s : List Char) : ws (c :: s) = c :: s := by
  simp only [ws, List.dropWhile_cons, h, decide_false, Bool.false_eq_true, ite_false]

theorem ws_append {w : List Char} (h : Blank w) (s : List Char) : ws (w ++ s) = ws s := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : c ∈ [' ', '\t', '\n', '\r'] := h c (by simp)
    simpa only [ws, List.cons_append, List.dropWhile_cons, hc, decide_true, ite_true] using ih fun c hc => h c (by simp [hc])

/-- What may stand after a number. -/
def Stop (r : List Char) : Prop := ∀ c ∈ r.head?, c.isDigit = false

theorem Stop.pad {w r : List Char} (h : Blank w) (hr : Stop r) : Stop (w ++ r) := by
  cases w with
  | nil => exact hr
  | cons d w =>
    have := h d (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> simp [Stop] <;> decide

theorem stop_cons {c : Char} (h : c.isDigit = false) (r : List Char) : Stop (c :: r) := by simpa [Stop] using h

theorem digits_one {k k' : Nat} {r r' : List Char} (hr : Stop r) (hr' : Stop r')
    (e : Nat.toDigits 10 k ++ r = Nat.toDigits 10 k' ++ r') : k = k' ∧ r = r' := by
  have t : ∀ {k r}, Stop r → (Nat.toDigits 10 k ++ r).takeWhile Char.isDigit = Nat.toDigits 10 k := fun {k r} h => by
    rw [List.takeWhile_append_of_pos fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc]
    cases r with
    | nil => simp
    | cons c r => simp [show c.isDigit = false from h c rfl]
  have d := (t hr).symm.trans ((congrArg _ e).trans (t hr'))
  exact ⟨by rw [← Nat.ofDigitChars_ten_toDigits (n := k), d, Nat.ofDigitChars_ten_toDigits], List.append_cancel_left (d ▸ e)⟩

theorem chars_one {s cs : List Char} (h : Chars s cs) : ∀ {s' cs' r r' : List Char}, Chars s' cs' → s ++ '"' :: r = s' ++ '"' :: r' →
    cs = cs' ∧ r = r' := by
  have esc : ∀ {c}, Json.escape 'u' ≠ some c := nofun
  induction h with
  | nil =>
    intro s' cs' r r' h' e
    cases h' with
    | nil => simpa using e
    | plain _ h2 => simp at e; exact absurd e.1.symm (by simp at h2; exact h2.1)
    | _ => simp at e
  | plain h1 h2 _ ih =>
    intro s' cs' r r' h' e
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    cases h' with
    | plain _ _ h3 => simp only [List.cons_append, List.cons.injEq] at e; obtain ⟨rfl, e⟩ := e; exact ⟨congrArg _ (ih h3 e).1, (ih h3 e).2⟩
    | nil => simp at e; exact absurd e.1 h2.1
    | _ => simp at e; exact absurd e.1 h2.2
  | short h1 _ ih =>
    intro s' cs' r r' h' e
    cases h' with
    | short h2 h3 =>
      simp only [List.cons_append, List.cons.injEq, true_and] at e
      obtain ⟨rfl, e⟩ := e
      cases h1.symm.trans h2
      exact ⟨congrArg _ (ih h3 e).1, (ih h3 e).2⟩
    | nil => simp at e
    | plain _ h2 => simp at e; exact absurd e.1.symm (by simp at h2; exact h2.2)
    | _ => simp at e; exact absurd (e.1 ▸ h1) esc
  | hex h1 h2 _ ih =>
    intro s' cs' r r' h' e
    cases h' with
    | hex h3 _ h4 =>
      simp only [List.cons_append, List.cons.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e
      cases h1.symm.trans h3
      exact ⟨congrArg _ (ih h4 e).1, (ih h4 e).2⟩
    | pair h3 h4 =>
      simp only [List.cons_append, List.cons.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e
      cases h1.symm.trans h3
      unfold Nat.IsValidChar at h2; omega
    | nil => simp at e
    | plain _ h2 => simp at e; exact absurd e.1.symm (by simp at h2; exact h2.2)
    | short h2 => simp at e; exact absurd (e.1 ▸ h2) esc
  | pair h1 h2 h3 h4 _ ih =>
    intro s' cs' r r' h' e
    cases h' with
    | pair h5 _ h6 _ h7 =>
      simp only [List.cons_append, List.cons.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e⟩ := e
      have a := Option.some.inj (h1.symm.trans h5)
      have b := Option.some.inj (h3.symm.trans h6)
      obtain rfl := Nat.add_left_cancel a; obtain rfl := Nat.add_left_cancel b
      exact ⟨congrArg _ (ih h7 e).1, (ih h7 e).2⟩
    | hex h5 h6 =>
      simp only [List.cons_append, List.cons.injEq, true_and] at e
      obtain ⟨rfl, rfl, rfl, rfl, e⟩ := e
      cases h1.symm.trans h5
      unfold Nat.IsValidChar at h6; omega
    | nil => simp at e
    | plain _ h2 => simp at e; exact absurd e.1.symm (by simp at h2; exact h2.2)
    | short h2 => simp at e; exact absurd (e.1 ▸ h2) esc

/-- `p` is a text of `j` without white space around it. -/
def Bare : Json → List Char → Prop
  | .null, p => p = "null".toList
  | .bool b, p => p = (if b then "true" else "false").toList
  | .num n, p => ∃ k : Nat, p = Nat.toDigits 10 k ∧ n = k ∨ p = '-' :: Nat.toDigits 10 k ∧ n = -k
  | .str s, p => ∃ t, p = '"' :: t ++ ['"'] ∧ Chars t s.toList
  | .arr js, p => ∃ (xs : List (Json × List Char)) (w : _), js = xs.map (·.1) ∧ (∀ x ∈ xs, Spells x.1 x.2) ∧ Blank w ∧
      p = '[' :: w ++ [','].intercalate (xs.map (·.2)) ++ [']']
  | .obj kvs, p => ∃ (xs : List ((String × List Char) × (Json × List Char))) (w : _), kvs = xs.map (fun x => (x.1.1, x.2.1)) ∧
      (∀ x ∈ xs, Spells (.str x.1.1) x.1.2 ∧ Spells x.2.1 x.2.2) ∧ Blank w ∧
      p = '{' :: w ++ [','].intercalate (xs.map fun x => x.1.2 ++ ':' :: x.2.2) ++ ['}']

theorem Spells.bare {j : Json} {s : List Char} (h : Spells j s) : ∃ w p w', s = w ++ p ++ w' ∧ Blank w ∧ Bare j p ∧ Blank w' := by
  have go : ∀ {j p}, Bare j p → ∃ w q w', p = w ++ q ++ w' ∧ Blank w ∧ Bare j q ∧ Blank w' := fun h => ⟨[], _, [], by simp, blank_nil, h, blank_nil⟩
  induction h with
  | null | true | false => exact go rfl
  | num n =>
    refine go ?_
    rw [Int.repr_eq_ite]
    split
    · exact ⟨n.toNat, .inl ⟨Nat.toList_repr, by omega⟩⟩
    · exact ⟨(-n).toNat, .inr ⟨by rw [String.toList_append, Nat.toList_repr]; rfl, by omega⟩⟩
  | negZero => exact go ⟨0, .inr ⟨by rw [Nat.toDigits_zero]; rfl, rfl⟩⟩
  | str h => exact go ⟨_, rfl, by simpa using h⟩
  | arr h hw => exact go ⟨_, _, rfl, h, hw, rfl⟩
  | obj h h' hw => exact go ⟨_, _, rfl, fun x hx => ⟨h x hx, h' x hx⟩, hw, rfl⟩
  | pad h1 _ h2 ih =>
    obtain ⟨w, p, w', rfl, h3, h4, h5⟩ := ih
    exact ⟨_, p, _, by simp only [List.append_assoc], fun c hc => (List.mem_append.mp hc).elim (h1 c) (h3 c), h4,
      fun c hc => (List.mem_append.mp hc).elim (h5 c) (h2 c)⟩

def kind : Json → Nat
  | .null => 0
  | .bool _ => 1
  | .num _ => 2
  | .str _ => 3
  | .arr _ => 4
  | .obj _ => 5

def first (c : Char) : Nat :=
  if c = 'n' then 0 else if c = 't' ∨ c = 'f' then 1 else if c = '"' then 3 else if c = '[' then 4 else if c = '{' then 5 else
    if c = '-' ∨ c.isDigit then 2 else 6

theorem Bare.first {j : Json} {p : List Char} (h : Bare j p) : ∃ c t, p = c :: t ∧ first c = kind j := by
  cases j with
  | null => cases h; exact ⟨_, _, rfl, rfl⟩
  | bool b => cases h; cases b <;> exact ⟨_, _, rfl, rfl⟩
  | num n =>
    obtain ⟨k, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
    · cases e : Nat.toDigits 10 k with
      | nil => exact absurd e Nat.toDigits_ne_nil
      | cons c t =>
        have hc : c.isDigit := Nat.isDigit_of_mem_toDigits (by decide) (by decide) (e ▸ List.mem_cons_self ..)
        have h : ∀ d ∈ ['n', 't', 'f', '"', '[', '{'], c ≠ d := by
          rintro d hd rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hc (by decide)
        simp only [List.forall_mem_cons] at h
        exact ⟨c, t, rfl, by simp [Short.first, h, hc, kind]⟩
    · exact ⟨_, _, rfl, rfl⟩
  | str => obtain ⟨_, rfl, -⟩ := h; exact ⟨_, _, rfl, rfl⟩
  | arr => obtain ⟨_, _, -, -, -, rfl⟩ := h; exact ⟨_, _, rfl, rfl⟩
  | obj => obtain ⟨_, _, -, -, -, rfl⟩ := h; exact ⟨_, _, rfl, rfl⟩

theorem not_blank {j : Json} {c : Char} (h : first c = kind j) : c ∉ [' ', '\t', '\n', '\r'] ∧ c ∉ [',', ']', '}'] := by
  have : first c ≠ 6 := by rw [h]; cases j <;> simp [kind]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact this (by decide)

theorem Spells.first {j : Json} {s : List Char} (h : Spells j s) : ∃ c t, Short.first c = kind j ∧ ∀ r, ws (s ++ r) = c :: (t ++ r) := by
  obtain ⟨w, p, w', rfl, h1, h2, -⟩ := h.bare
  obtain ⟨c, t, rfl, h3⟩ := h2.first
  exact ⟨c, t ++ w', h3, fun r => by rw [List.append_assoc, List.append_assoc, ws_append h1, List.cons_append, ws_cons (not_blank h3).1]; simp⟩

/-- Two lists with the same text before the closing `e` have the same values, if that holds of their items. -/
theorem list_one {α β : Type} {f : α → List Char} {g : α → β} {G : α → Prop} {e : Char} (he : e ∈ [']', '}'])
    (start : ∀ {x}, G x → ∃ c t, c ∉ [',', ']', '}'] ∧ ∀ r, ws (f x ++ r) = c :: (t ++ r)) :
    ∀ {xs ys : List α} {r r' : List Char}, (∀ x ∈ xs, ∀ {y r r'}, G y → Stop r → Stop r' → ws (f x ++ r) = ws (f y ++ r') → g x = g y ∧ ws r = ws r') →
      (∀ x ∈ xs, G x) → (∀ y ∈ ys, G y) → ws ([','].intercalate (xs.map f) ++ e :: r) = ws ([','].intercalate (ys.map f) ++ e :: r') →
      xs.map g = ys.map g ∧ r = r' := by
  have e1 : e ∉ [' ', '\t', '\n', '\r'] := by simp at he; rcases he with rfl | rfl <;> decide
  have e2 : ',' ∉ [' ', '\t', '\n', '\r'] := by decide
  have e3 : e.isDigit = false ∧ e ≠ ',' := by simp at he; rcases he with rfl | rfl <;> decide
  have tail : ∀ (x : α) (xs : List α) (r : List Char), [','].intercalate ((x :: xs).map f) ++ e :: r =
      f x ++ if xs = [] then e :: r else ',' :: ([','].intercalate (xs.map f) ++ e :: r) := fun x xs r => by cases xs <;> simp
  have not : ∀ {y : α} {ys : List α} {r r' : List Char}, G y → ws (e :: r) ≠ ws ([','].intercalate ((y :: ys).map f) ++ e :: r') := fun h a => by
    obtain ⟨c, t, h1, h2⟩ := start h
    rw [tail, h2, ws_cons e1] at a
    exact h1 ((List.cons.inj a).1 ▸ List.mem_cons_of_mem _ he)
  intro xs
  induction xs with
  | nil =>
    intro ys r r' _ _ hy a
    cases ys with
    | nil => simpa [ws_cons e1] using a
    | cons y ys => exact absurd a (not (hy y (.head _)))
  | cons x xs ih =>
    intro ys r r' one hx hy a
    cases ys with
    | nil => exact absurd a.symm (not (hx x (.head _)))
    | cons y ys =>
      rw [tail, tail] at a
      have st : ∀ (xs : List α) r, Stop (if xs = [] then e :: r else ',' :: ([','].intercalate (xs.map f) ++ e :: r)) := fun xs r => by
        split <;> exact stop_cons (by first | exact e3.1 | decide) _
      obtain ⟨b, a⟩ := one x (.head _) (hy y (.head _)) (st xs r) (st ys r') a
      cases xs <;> cases ys <;> simp only [reduceCtorEq, if_true, if_false, ws_cons e1, ws_cons e2, List.cons.injEq, true_and] at a
      · exact ⟨by simp [b], a⟩
      · exact absurd a.1 e3.2
      · exact absurd a.1.symm e3.2
      · obtain ⟨c, d⟩ := ih (fun z hz => one z (.tail _ hz)) (fun z hz => hx z (.tail _ hz)) (fun z hz => hy z (.tail _ hz)) (congrArg ws a)
        exact ⟨by rw [List.map_cons, c, b]; rfl, d⟩

theorem spells_one {j j' : Json} {s s' r r' : List Char} (h : Spells j s) (h' : Spells j' s') (hr : Stop r) (hr' : Stop r')
    (e : ws (s ++ r) = ws (s' ++ r')) : j = j' ∧ ws r = ws r' := by
  induction hn : sizeOf j using Nat.strongRecOn generalizing j j' s s' r r' with | _ n ih
  subst hn
  obtain ⟨w, p, v, rfl, b1, H, b2⟩ := h.bare
  obtain ⟨w', p', v', rfl, b3, H', b4⟩ := h'.bare
  obtain ⟨c, t, rfl, k⟩ := H.first
  obtain ⟨c', t', rfl, k'⟩ := H'.first
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, ws_append b1, ws_append b3, List.cons_append, List.cons_append,
    ws_cons (not_blank k).1, ws_cons (not_blank k').1, ← List.cons_append, ← List.cons_append] at e
  replace hr := hr.pad b2
  replace hr' := hr'.pad b4
  rw [← ws_append b2 r, ← ws_append b4 r']
  generalize v ++ r = r at *
  generalize v' ++ r' = r' at *
  obtain rfl : c = c' := (List.cons.inj e).1
  replace k := k.symm.trans k'
  generalize c :: t = p at *
  generalize c :: t' = p' at *
  cases j <;> cases j' <;> (simp [kind] at k; try cases k)
  · cases H; cases H'; exact ⟨rfl, congrArg ws (List.append_cancel_left e)⟩
  · rename_i b b'
    cases H; cases H'
    cases b <;> cases b' <;> simp at e <;> exact ⟨rfl, congrArg ws e⟩
  · have ne : ∀ {k : Nat} {t t' : List Char}, Nat.toDigits 10 k ++ t ≠ '-' :: t' := fun {k t t'} e => by
      cases e1 : Nat.toDigits 10 k with
      | nil => exact Nat.toDigits_ne_nil e1
      | cons c u =>
        have : c.isDigit := Nat.isDigit_of_mem_toDigits (by decide) (by decide) (e1 ▸ List.mem_cons_self ..)
        rw [e1] at e; cases (List.cons.inj e).1; exact absurd this (by decide)
    obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := H <;> obtain ⟨a', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := H'
    · obtain ⟨rfl, rfl⟩ := digits_one hr hr' e; exact ⟨rfl, rfl⟩
    · exact absurd e ne
    · exact absurd e.symm ne
    · obtain ⟨rfl, rfl⟩ := digits_one hr hr' (List.cons.inj e).2; exact ⟨rfl, rfl⟩
  · obtain ⟨u, rfl, h1⟩ := H; obtain ⟨u', rfl, h2⟩ := H'
    obtain ⟨h3, rfl⟩ := chars_one h1 h2 (by simpa using e)
    exact ⟨congrArg _ (String.toList_inj.mp h3), rfl⟩
  · obtain ⟨xs, w, rfl, h1, h2, rfl⟩ := H; obtain ⟨ys, w', rfl, h3, h4, rfl⟩ := H'
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.cons.injEq, true_and] at e
    replace e := congrArg ws e
    rw [ws_append h2, ws_append h4] at e
    obtain ⟨h5, rfl⟩ := list_one (G := fun x : Json × List Char => Spells x.1 x.2) (g := (·.1)) (e := ']') (by decide)
      (fun h => let ⟨c, t, h1, h2⟩ := h.first; ⟨c, t, (not_blank h1).2, h2⟩) (fun x hx _ _ _ hy hr hr' e => ih _ (by
        have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := (·.1)) hx); simp; omega) (h1 x hx) hy hr hr' e rfl) h1 h3 e
    exact ⟨congrArg _ h5, rfl⟩
  · obtain ⟨xs, w, rfl, h1, h2, rfl⟩ := H; obtain ⟨ys, w', rfl, h3, h4, rfl⟩ := H'
    simp only [List.cons_append, List.append_assoc, List.singleton_append, List.cons.injEq, true_and] at e
    replace e := congrArg ws e
    rw [ws_append h2, ws_append h4] at e
    obtain ⟨h5, rfl⟩ := list_one (f := fun x => x.1.2 ++ ':' :: x.2.2) (G := fun x : (String × List Char) × (Json × List Char) => Spells (.str x.1.1) x.1.2 ∧ Spells x.2.1 x.2.2)
      (g := fun x => (x.1.1, x.2.1)) (e := '}') (by decide)
      (@fun x h => let ⟨c, t, h1, h2⟩ := h.1.first; ⟨c, t ++ ':' :: x.2.2, (not_blank h1).2, fun r => by rw [List.append_assoc, h2]; simp⟩)
      (fun x hx _ _ _ hy hr hr' e => by
        rw [List.append_assoc, List.append_assoc] at e
        have := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := fun x : (String × List Char) × (Json × List Char) => (x.1.1, x.2.1)) hx)
        simp only [Prod.mk.sizeOf_spec] at this
        obtain ⟨a, e⟩ := ih _ (by simp; omega) (h1 x hx).1 hy.1 (stop_cons (by decide) _) (stop_cons (by decide) _) e rfl
        rw [ws_cons (by decide), ws_cons (by decide), List.cons.injEq] at e
        obtain ⟨b, e⟩ := ih _ (by simp; omega) (h1 x hx).2 hy.2 hr hr' (congrArg ws e.2) rfl
        exact ⟨Prod.ext (Json.str.inj a) b, e⟩) h1 h3 e
    exact ⟨congrArg _ h5, rfl⟩

theorem Spells.one {j j' : Json} {s : List Char} (h : Spells j s) (h' : Spells j' s) : j = j' :=
  (spells_one (r := []) (r' := []) h h' (by simp [Stop]) (by simp [Stop]) rfl).1

theorem Reads.one {τ τ' : State} : ∀ {ls : List (List Char)} {σ : State}, Reads σ ls τ → Reads σ ls τ' → τ = τ'
  | [], _, rfl, h => h
  | _ :: _, _, ⟨_, _, h1, h2, h3⟩, ⟨_, _, h4, h5, h6⟩ => by
    cases h1.one h4; cases h2.symm.trans h5; exact Reads.one h3 h6

theorem Denotes.unique {b : Bytes} {f g : File} (hf : Denotes b f) (hg : Denotes b g) : f = g := by
  obtain ⟨s, l, ls, σ, h1, h2, h3, h4, h5⟩ := denotes_iff.mp hf
  obtain ⟨s', l', ls', σ', h1', h2', h3', h4', h5'⟩ := denotes_iff.mp hg
  obtain rfl : s = s' := String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (h1.trans h1'.symm)))
  obtain ⟨rfl, rfl⟩ := List.cons.inj (h2.symm.trans h2')
  cases h4.one h4'
  have := h3.one h3'
  cases f; cases g; simp_all

end Soulgem.Short
