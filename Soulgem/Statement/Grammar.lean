module

public import Soulgem.Statement.Json

/-! `Json.parse` reads exactly the grammar of RFC 8259, sections 2 to 7, integers only. -/

@[expose] public section

namespace Soulgem.Json

def Ws (s : List Char) : Prop := ∀ c ∈ s, c ∈ [' ', '\t', '\n', '\r']

inductive Chars : List Char → List Char → Prop
  | nil : Chars [] []
  | plain {c s cs} : 0x20 ≤ c.toNat → c ≠ '"' → c ≠ '\\' → Chars s cs → Chars (c :: s) (c :: cs)
  | short {e c s cs} : escape e = some c → Chars s cs → Chars ('\\' :: e :: s) (c :: cs)
  | hex {a b c d n s cs} : hex4 a b c d = some n → n.IsValidChar → Chars s cs →
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: s) (Char.ofNat n :: cs)
  | pair {a b c d a' b' c' d' n m s cs} : hex4 a b c d = some n → hex4 a' b' c' d' = some m →
      0xD800 ≤ n → n < 0xDC00 → 0xDC00 ≤ m → m < 0xE000 → Chars s cs →
      Chars ('\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: a' :: b' :: c' :: d' :: s)
        (Char.ofNat (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00)) :: cs)

mutual

inductive Text : List Char → Json → Prop
  | null : Text ['n', 'u', 'l', 'l'] .null
  | true : Text ['t', 'r', 'u', 'e'] (.bool true)
  | false : Text ['f', 'a', 'l', 's', 'e'] (.bool false)
  | num {s n} : number s = some (n, []) → Text s (.num n)
  | str {s cs} : Chars s cs → Text ('"' :: s ++ ['"']) (.str (.ofList cs))
  | arr₀ {w} : Ws w → Text ('[' :: w ++ [']']) (.arr [])
  | arr {w s xs} : Ws w → Elements s xs → Text ('[' :: w ++ s) (.arr xs)
  | obj₀ {w} : Ws w → Text ('{' :: w ++ ['}']) (.obj [])
  | obj {w s kvs} : Ws w → Members s kvs → Text ('{' :: w ++ s) (.obj kvs)

inductive Elements : List Char → List Json → Prop
  | last {s x w} : Text s x → Ws w → Elements (s ++ w ++ [']']) [x]
  | more {s x w w' t xs} : Text s x → Ws w → Ws w' → Elements t xs →
      Elements (s ++ w ++ ',' :: w' ++ t) (x :: xs)

inductive Members : List Char → List (String × Json) → Prop
  | last {k cs w w' s v w''} : Chars k cs → Ws w → Ws w' → Text s v → Ws w'' →
      Members ('"' :: k ++ '"' :: w ++ ':' :: w' ++ s ++ w'' ++ ['}']) [(.ofList cs, v)]
  | more {k cs w w' s v w'' w₃ t kvs} : Chars k cs → Ws w → Ws w' → Text s v → Ws w'' → Ws w₃ →
      Members t kvs → Members ('"' :: k ++ '"' :: w ++ ':' :: w' ++ s ++ w'' ++ ',' :: w₃ ++ t)
        ((.ofList cs, v) :: kvs)

end

set_option linter.unusedSimpArgs false in
local macro "unbind " h:ident : tactic => `(tactic| simp only [Option.bind_eq_bind,
  Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at $h:ident)

theorem ws_cons {c : Char} {s : List Char} (h : c ∉ [' ', '\t', '\n', '\r']) :
    ws (c :: s) = c :: s := by
  simp only [ws, List.dropWhile_cons, h, decide_false, Bool.false_eq_true, ite_false]

theorem ws_append {w : List Char} (h : Ws w) (s : List Char) : ws (w ++ s) = ws s := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : c ∈ [' ', '\t', '\n', '\r'] := h c (by simp)
    have := ih fun c hc => h c (by simp [hc])
    simpa only [ws, List.cons_append, List.dropWhile_cons, hc, decide_true, ite_true] using this

theorem ws_split (s : List Char) : ∃ w, s = w ++ ws s ∧ Ws w := by
  induction s with
  | nil => exact ⟨[], rfl, by simp [Ws]⟩
  | cons c s ih =>
    by_cases hc : c ∈ [' ', '\t', '\n', '\r']
    · obtain ⟨w, h1, h2⟩ := ih
      refine ⟨c :: w, ?_, fun x hx => ?_⟩
      · have := ws_append (w := [c]) (by simpa [Ws] using hc) s
        rw [List.singleton_append] at this
        rw [this, List.cons_append, ← h1]
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact h2 x hx
    · exact ⟨[], by rw [ws_cons hc]; rfl, by simp [Ws]⟩

def Stop (r : List Char) : Prop := ∀ c ∈ r.head?, c.isDigit = false

theorem stop_ws {w : List Char} (h : Ws w) {c : Char} (hc : c.isDigit = false) (t : List Char) :
    Stop (w ++ c :: t) := by
  cases w with
  | nil => simpa [Stop] using hc
  | cons d w =>
    have := h d (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> simp [Stop] <;> decide

theorem natural_iff (s : List Char) (n : Nat) (r : List Char) :
    natural s = some (n, r) ↔ (∃ t, s = '0' :: t ∧ n = 0 ∧ r = t) ∨
      (∀ t, s ≠ '0' :: t) ∧ s.takeWhile Char.isDigit ≠ [] ∧
        n = decimal (s.takeWhile Char.isDigit) ∧ r = s.dropWhile Char.isDigit := by
  unfold natural
  split
  · simp; constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · next h =>
    have : ∀ t, s ≠ '0' :: t := fun t e => h t e
    split
    · next e => simp [e, this]
    · next e =>
      have e' : s.takeWhile Char.isDigit ≠ [] := e
      simp [this, e']; constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem takeWhile_stop {r : List Char} (h : Stop r) :
    r.takeWhile Char.isDigit = [] ∧ r.dropWhile Char.isDigit = r := by
  cases r with
  | nil => simp
  | cons c r => have : c.isDigit = false := h c (by simp); simp [this]

theorem digits_takeWhile (s : List Char) : ∀ c ∈ s.takeWhile Char.isDigit, c.isDigit := by
  induction s with
  | nil => simp
  | cons c s ih =>
    by_cases hc : c.isDigit <;> simp only [List.takeWhile_cons, hc]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact ih d hd
    · simp

theorem natural_append {p r : List Char} {n : Nat} (h : natural p = some (n, [])) (hr : Stop r) :
    natural (p ++ r) = some (n, r) := by
  rw [natural_iff] at h ⊢
  rcases h with ⟨t, rfl, rfl, rfl⟩ | ⟨h0, h1, rfl, h2⟩
  · exact .inl ⟨r, rfl, rfl, rfl⟩
  · have hp : ∀ c ∈ p, c.isDigit := by
      have := List.takeWhile_append_dropWhile (p := Char.isDigit) (l := p)
      rw [← h2, List.append_nil] at this
      exact this ▸ digits_takeWhile p
    obtain ⟨t1, t2⟩ := takeWhile_stop hr
    refine .inr ⟨fun t e => ?_, ?_, ?_, ?_⟩
    · cases p with
      | nil => simp at h1
      | cons c p => simp only [List.cons_append, List.cons.injEq] at e; exact h0 p (by rw [e.1])
    · rw [List.takeWhile_append_of_pos hp, t1, List.append_nil]
      rintro rfl; simp at h1
    · rw [List.takeWhile_append_of_pos hp, t1, List.append_nil]
      have := List.takeWhile_append_of_pos (l₂ := []) hp
      simp only [List.append_nil, List.takeWhile_nil] at this
      rw [this]
    · rw [List.dropWhile_append_of_pos hp, t2]

theorem natural_sound {s r : List Char} {n : Nat} (h : natural s = some (n, r)) :
    ∃ p, s = p ++ r ∧ natural p = some (n, []) := by
  rw [natural_iff] at h
  rcases h with ⟨t, rfl, rfl, rfl⟩ | ⟨h0, h1, rfl, rfl⟩
  · exact ⟨['0'], rfl, rfl⟩
  · refine ⟨s.takeWhile Char.isDigit, (List.takeWhile_append_dropWhile).symm, ?_⟩
    rw [natural_iff]
    have hp := digits_takeWhile s
    have e := List.takeWhile_append_of_pos (l₂ := []) hp
    have d := List.dropWhile_append_of_pos (l₂ := []) hp
    simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at e d
    refine .inr ⟨fun t e' => ?_, by rwa [e], by rw [e], d.symm⟩
    cases s with
    | nil => simp at h1
    | cons c s =>
      by_cases hc : c.isDigit
      · simp only [List.takeWhile_cons, hc, ite_true, List.cons.injEq] at e'
        exact h0 s (by rw [e'.1])
      · simp [hc] at h1

theorem number_append {p r : List Char} {n : Int} (h : number p = some (n, [])) (hr : Stop r) :
    number (p ++ r) = some (n, r) := by
  unfold number at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨m, _, h1, rfl, rfl⟩ := h
    simp [number, natural_append h1 hr]
  · next h0 =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨m, _, h1, rfl, rfl⟩ := h
    unfold number
    split
    · next e =>
      cases p with
      | nil => simp [natural] at h1
      | cons c p => simp only [List.cons_append, List.cons.injEq] at e; exact absurd (by rw [e.1]) (h0 p)
    · simp [natural_append h1 hr]

theorem number_sound {s r : List Char} {n : Int} (h : number s = some (n, r)) :
    ∃ p, s = p ++ r ∧ number p = some (n, []) := by
  unfold number at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨m, _, h1, rfl, rfl⟩ := h
    obtain ⟨p, rfl, h2⟩ := natural_sound h1
    exact ⟨'-' :: p, rfl, by simp [number, h2]⟩
  · next h0 =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨m, _, h1, rfl, rfl⟩ := h
    obtain ⟨p, rfl, h2⟩ := natural_sound h1
    refine ⟨p, rfl, ?_⟩
    unfold number
    split
    · exact absurd rfl (h0 _)
    · simp [h2]

theorem string_append {p cs : List Char} (h : Chars p cs) (r : List Char) :
    string (p ++ '"' :: r) = some (cs, r) := by
  induction h with
  | nil => simp [string]
  | plain h1 h2 h3 _ ih => simp [string, h1, h2, h3, ih]
  | @short e c s cs h1 _ ih =>
    have : e ≠ 'u' := by rintro rfl; simp [escape] at h1
    simp [string, h1, this, ih]
  | hex h1 h2 _ ih => simp [string, h1, h2, ih]
  | @pair _ _ _ _ _ _ _ _ n _ _ _ h1 h2 h3 h4 h5 h6 _ ih =>
    have : ¬ n.IsValidChar := fun h => by unfold Nat.IsValidChar at h; omega
    simp [string, h1, h2, h4, h5, h6, ih, this]

theorem string_sound (s : List Char) {cs r : List Char} (h : string s = some (cs, r)) :
    ∃ p, s = p ++ '"' :: r ∧ Chars p cs := by
  fun_induction string s generalizing cs r with
  | case1 s => simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨[], by simp [h.2], h.1 ▸ .nil⟩
  | case2 a b c d s ih1 ih2 =>
    obtain ⟨n, h1, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hn =>
      unbind h
      obtain ⟨cs', r', h2, rfl, rfl⟩ := h
      obtain ⟨p, rfl, h3⟩ := ih1 h2
      exact ⟨_, by simp, .hex h1 hn h3⟩
    · next hn =>
      split at h
      · obtain ⟨m, h2, h⟩ := Option.bind_eq_some_iff.mp h
        split at h
        · next hm =>
          unbind h
          obtain ⟨cs', r', h3, rfl, rfl⟩ := h
          obtain ⟨p, rfl, h4⟩ := ih2 h3
          have : 0xD800 ≤ n := Decidable.byContradiction fun h =>
            hn (by unfold Nat.IsValidChar; omega)
          exact ⟨_, by simp, .pair h1 h2 this hm.1 hm.2.1 hm.2.2 h4⟩
        · cases h
      · cases h
  | case3 e s _ ih =>
    unbind h
    obtain ⟨c, h1, cs', r', h2, rfl, rfl⟩ := h
    obtain ⟨p, rfl, h3⟩ := ih h2
    exact ⟨_, by simp, .short h1 h3⟩
  | case4 c s hq hu hb ih =>
    obtain ⟨⟨cs', r'⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · next hc =>
      cases h
      obtain ⟨p, rfl, h3⟩ := ih h2
      refine ⟨_, by simp, .plain hc hq (fun hc => ?_) h3⟩
      cases p with
      | nil => exact hb _ _ hc rfl
      | cons e p => exact hb _ _ hc rfl
    · cases h
  | case5 => cases h

theorem Members.start {s kvs} (h : Members s kvs) : ∃ t, s = '"' :: t := by
  cases h <;> exact ⟨_, rfl⟩

theorem number_start {s : List Char} {x} (h : number s = some x) :
    ∃ c t, s = c :: t ∧ (c = '-' ∨ c.isDigit) := by
  cases s with
  | nil => simp [number, natural] at h
  | cons c t =>
    refine ⟨c, t, rfl, ?_⟩
    by_cases h1 : c = '-'
    · exact .inl h1
    · refine .inr (Decidable.byContradiction fun h2 => ?_)
      have h3 : c ≠ '0' := by rintro rfl; exact h2 (by decide)
      simp [number, natural, h1, h2, h3] at h

theorem Text.start {s v} (h : Text s v) :
    ∃ c t, s = c :: t ∧ c ∉ [' ', '\t', '\n', '\r'] ∧ c ≠ ']' := by
  cases h with
  | num h =>
    obtain ⟨c, t, rfl, h1⟩ := number_start h
    refine ⟨c, t, rfl, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl) <;> exact absurd h1 (by decide)
    · rintro rfl; exact absurd h1 (by decide)
  | _ => exact ⟨_, _, rfl, by decide, by decide⟩

theorem value_number {c : Char} {t : List Char} (h : c = '-' ∨ c.isDigit) :
    value (c :: t) = (number (c :: t)).map fun x => (.num x.1, x.2) := by
  rw [value]
  · cases number (c :: t) <;> rfl
  all_goals intros; next e => cases e; exact absurd h (by decide)

theorem Elements.start {s xs} (h : Elements s xs) :
    ∃ c t, s = c :: t ∧ c ∉ [' ', '\t', '\n', '\r'] ∧ c ≠ ']' := by
  cases h with
  | last h | more h => 
    obtain ⟨c, t, rfl, h1⟩ := h.start
    exact ⟨c, _, by simp only [List.cons_append]; rfl, h1⟩

mutual

theorem value_append {s v} (h : Text s v) (r : List Char) (hr : Stop r) :
    value (s ++ r) = some (v, r) := by
  cases h with
  | null | true | false => simp [value]
  | num h =>
    obtain ⟨c, t, rfl, h1⟩ := number_start h
    rw [List.cons_append, value_number h1, ← List.cons_append, number_append h hr]
    rfl
  | str h => simp [value, string_append h]
  | arr₀ h | obj₀ h => simp [value, ws_append h, ws_cons]
  | arr h1 h2 =>
    obtain ⟨c, t, rfl, h3, h4⟩ := h2.start
    have := elements_append h2 r
    simp only [List.cons_append] at this
    simp [value, ws_append h1, ws_cons h3, h4, this]
  | obj h1 h2 =>
    obtain ⟨t, rfl⟩ := h2.start
    have := members_append h2 r
    simp only [List.cons_append] at this
    simp [value, ws_append h1, ws_cons, this]

theorem elements_append {s xs} (h : Elements s xs) (r : List Char) :
    elements (s ++ r) = some (xs, r) := by
  cases h with
  | last h1 h2 =>
    have := value_append h1 _ (stop_ws h2 (c := ']') (by decide) r)
    rw [elements]
    simp [this, ws_append h2, ws_cons]
  | @more _ _ w w' t _ h1 h2 h3 h4 =>
    have := value_append h1 _ (stop_ws h2 (c := ',') (by decide) (w' ++ (t ++ r)))
    have h5 := elements_append h4 r
    obtain ⟨c, t', rfl, h6, _⟩ := h4.start
    simp only [List.cons_append] at h5 this
    rw [elements]
    simp [this, ws_append h2, ws_append h3, ws_cons, ws_cons h6, h5]

theorem members_append {s kvs} (h : Members s kvs) (r : List Char) :
    members (s ++ r) = some (kvs, r) := by
  cases h with
  | @last k _ w w' s _ w'' h1 h2 h3 h4 h5 =>
    have h6 := string_append h1 (w ++ ':' :: (w' ++ (s ++ (w'' ++ '}' :: r))))
    have h7 := value_append h4 _ (stop_ws h5 (c := '}') (by decide) r)
    obtain ⟨c, t, rfl, h8, _⟩ := h4.start
    simp only [List.cons_append] at h6 h7
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [members]
    simp [h6, ws_append h2, ws_append h3, ws_cons, ws_cons h8, h7, ws_append h5]
  | @more k _ w w' s _ w'' w₃ t _ h1 h2 h3 h4 h5 h6 h7 =>
    have h8 := string_append h1 (w ++ ':' :: (w' ++ (s ++ (w'' ++ ',' :: (w₃ ++ (t ++ r))))))
    have h9 := value_append h4 _ (stop_ws h5 (c := ',') (by decide) (w₃ ++ (t ++ r)))
    have h10 := members_append h7 r
    obtain ⟨c, t', rfl, h11, _⟩ := h4.start
    obtain ⟨t'', rfl⟩ := h7.start
    simp only [List.cons_append] at h8 h9 h10
    simp only [List.cons_append, List.append_assoc]
    rw [members]
    simp [h8, ws_append h2, ws_append h3, ws_cons, ws_cons h11, h9, ws_append h5, ws_append h6, h10]

end

theorem sound :
    (∀ s x, value s = some x → ∃ p, s = p ++ x.2 ∧ Text p x.1) ∧
    (∀ s x, members s = some x → ∃ p, s = p ++ x.2 ∧ Members p x.1) ∧
    (∀ s x, elements s = some x → ∃ p, s = p ++ x.2 ∧ Elements p x.1) := by
  refine value.mutual_partial_correctness _ _ _ ?_ ?_ ?_
  · intro members' elements' _ _ hm he s ⟨v, r⟩ h
    split at h
    · cases h; exact ⟨_, rfl, .null⟩
    · cases h; exact ⟨_, rfl, .true⟩
    · cases h; exact ⟨_, rfl, .false⟩
    · unbind h
      obtain ⟨cs, r', h1, rfl, rfl⟩ := h
      obtain ⟨p, rfl, h2⟩ := string_sound _ h1
      exact ⟨_, by simp, .str h2⟩
    · next s =>
      obtain ⟨w, h1, h2⟩ := ws_split s
      split at h
      · next h3 => cases h; exact ⟨_, by rw [h1, h3]; simp, .arr₀ h2⟩
      · unbind h
        obtain ⟨xs, r', h3, rfl, rfl⟩ := h
        obtain ⟨p, h4, h5⟩ := he _ _ h3
        exact ⟨_, by rw [h1, h4]; simp, .arr h2 h5⟩
    · next s =>
      obtain ⟨w, h1, h2⟩ := ws_split s
      split at h
      · next h3 => cases h; exact ⟨_, by rw [h1, h3]; simp, .obj₀ h2⟩
      · unbind h
        obtain ⟨xs, r', h3, rfl, rfl⟩ := h
        obtain ⟨p, h4, h5⟩ := hm _ _ h3
        exact ⟨_, by rw [h1, h4]; simp, .obj h2 h5⟩
    · unbind h
      obtain ⟨n, r', h1, rfl, rfl⟩ := h
      obtain ⟨p, h2, h3⟩ := number_sound h1
      exact ⟨p, h2, .num h3⟩
  · intro value' members' _ _ hv hm s ⟨kvs, r⟩ h
    split at h
    · next s =>
      unbind h
      obtain ⟨k, s₁, h1, h⟩ := h
      obtain ⟨p, rfl, hk⟩ := string_sound _ h1
      obtain ⟨w, e1, w1⟩ := ws_split s₁
      split at h
      · next s₂ h2 =>
        unbind h
        obtain ⟨v, s₃, h3, h⟩ := h
        obtain ⟨w', e2, w2⟩ := ws_split s₂
        obtain ⟨p', e3, hv⟩ := hv _ _ h3
        obtain ⟨w'', e4, w3⟩ := ws_split s₃
        split at h
        · next h5 =>
          cases h
          exact ⟨_, by rw [e1, h2, e2, e3, e4, h5]; simp, .last hk w1 w2 hv w3⟩
        · next s₄ h5 =>
          unbind h
          obtain ⟨kvs', r', h6, rfl, rfl⟩ := h
          obtain ⟨w₃, e5, w4⟩ := ws_split s₄
          obtain ⟨p'', e6, hm⟩ := hm _ _ h6
          exact ⟨_, by rw [e1, h2, e2, e3, e4, h5, e5, e6]; simp, .more hk w1 w2 hv w3 w4 hm⟩
        · cases h
      · cases h
    · cases h
  · intro value' elements' _ _ hv he s ⟨xs, r⟩ h
    unbind h
    obtain ⟨v, s₃, h3, h⟩ := h
    obtain ⟨p', e3, hv⟩ := hv _ _ h3
    obtain ⟨w'', e4, w3⟩ := ws_split s₃
    split at h
    · next h5 => cases h; exact ⟨_, by rw [e3, e4, h5]; simp, .last hv w3⟩
    · next s₄ h5 =>
      unbind h
      obtain ⟨kvs', r', h6, rfl, rfl⟩ := h
      obtain ⟨w₃, e5, w4⟩ := ws_split s₄
      obtain ⟨p'', e6, he⟩ := he _ _ h6
      exact ⟨_, by rw [e3, e4, h5, e5, e6]; simp, .more hv w3 w4 he⟩
    · cases h

/-- `parse` reads exactly the texts of the grammar, so the grammar gives a text one meaning. -/
theorem parse_iff (s : List Char) (v : Json) :
    parse s = some v ↔ ∃ w p w', s = w ++ p ++ w' ∧ Ws w ∧ Text p v ∧ Ws w' := by
  constructor
  · intro h
    unfold parse at h
    unbind h
    obtain ⟨v', r, h1, h⟩ := h
    obtain ⟨w, e1, w1⟩ := ws_split s
    obtain ⟨p, e2, h2⟩ := sound.1 _ _ h1
    obtain ⟨w', e3, w2⟩ := ws_split r
    split at h
    · next h3 => cases h; exact ⟨w, p, w', by rw [e1, e2, e3, h3]; simp, w1, h2, w2⟩
    · cases h
  · rintro ⟨w, p, w', rfl, w1, h, w2⟩
    have h1 := value_append h w' (by
      cases w' with
      | nil => simp [Stop]
      | cons c w' => exact stop_ws (w := []) (by simp [Ws]) (by
          have := w2 c (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl | rfl | rfl <;> decide) w')
    have h2 : ws w' = [] := by rw [← List.append_nil w', ws_append w2]; rfl
    obtain ⟨c, t, rfl, h3, _⟩ := h.start
    simp only [List.cons_append] at h1
    simp [parse, ws_append w1, ws_cons h3, h1, h2]

end Soulgem.Json
