module

public import Soulgem.Theory.Truth.Line
public import Soulgem.Statement.Claim
public import Soulgem.Statement.DenotesIff

@[expose] public section

namespace Soulgem

theorem byte_split {d : UInt8} : ∀ {a b r s : Bytes}, d ∉ a → d ∉ b → a ++ d :: r = b ++ d :: s →
    a = b ∧ r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: b, _, _, _, hb, h => by simp at h hb; exact absurd h.1 hb.1
  | c :: a, [], _, _, ha, _, h => by simp at h ha; exact absurd h.1.symm ha.1
  | c :: a, e :: b, r, s, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := byte_split (fun h' => ha (.tail _ h')) (fun h' => hb (.tail _ h')) h.2
    simp [h.1, this]

theorem last_split {P : UInt8 → Prop} {xs ys u v : Bytes} {d e : UInt8} (hd : P d) (he : P e)
    (hu : ∀ b ∈ u, ¬ P b) (hv : ∀ b ∈ v, ¬ P b) (h : xs ++ d :: u = ys ++ e :: v) :
    xs = ys ∧ d = e ∧ u = v := by
  rcases List.append_eq_append_iff.mp h with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
  · cases w with
    | nil => simp at h1 h2; exact ⟨h1.symm, h2⟩
    | cons c w => simp at h2; exact absurd he (hu e (by simp [h2]))
  · cases w with
    | nil => simp at h1 h2; exact ⟨h1, h2.1.symm, h2.2.symm⟩
    | cons c w => simp at h2; exact absurd hd (hv d (by simp [h2]))

theorem digits_range {n : Nat} {b : UInt8} (h : b ∈ digits n) : 48 ≤ b.toNat ∧ b.toNat < 58 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  have h : c.isDigit := by
    rw [Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 48 ≤ c.toNat := h.1
  have h2 : c.toNat ≤ 57 := h.2
  simp only [byte, UInt8.toNat_ofNat']
  omega

theorem digits_inj {n m : Nat} (h : digits n = digits m) : n = m := by
  have small {k : Nat} : ∀ c ∈ k.repr.toList, c.toNat < 256 := fun c hc => by
    have := digits_plain k c hc
    simp [plain] at this; omega
  exact Nat.repr_injective (String.toList_injective (bytes_inj small small h))

theorem hex_range {d : Nat} (h : d < 16) : 48 ≤ (hex d).toNat ∧ (hex d).toNat < 71 := by
  revert d; decide

theorem hex_inj {c d : Nat} (hc : c < 16) (hd : d < 16) (h : hex c = hex d) : c = d := by
  have : ∀ c < 16, ∀ d < 16, hex c = hex d → c = d := by decide
  exact this c hc d hd h

theorem shownByte_range {b c : UInt8} (h : c ∈ shownByte b) :
    33 ≤ c.toNat ∧ c.toNat < 127 ∧ c.toNat ≠ 35 ∧ c.toNat ≠ 46 := by
  have hb : b.toNat < 256 := b.toNat_lt
  unfold shownByte at h
  split at h
  · next h1 => simp at h h1; subst h; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide
    · have := hex_range (d := b.toNat / 16) (by omega); omega
    · have := hex_range (d := b.toNat % 16) (by omega); omega

theorem shownByte_inj {b c : UInt8} {r s : Bytes} (h : shownByte b ++ r = shownByte c ++ s) :
    b = c ∧ r = s := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hc : c.toNat < 256 := c.toNat_lt
  unfold shownByte at h
  split at h <;> split at h
  · simpa using h
  · next h1 _ => simp at h; simp [h.1] at h1
  · next _ h1 => simp at h; simp [← h.1] at h1
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    have h1 := hex_inj (by omega) (by omega) h.1
    have h2 := hex_inj (by omega) (by omega) h.2.1
    exact ⟨UInt8.toNat_inj.mp (by omega), h.2.2⟩

theorem shownBytes_inj : ∀ {l m : Bytes}, l.flatMap shownByte = m.flatMap shownByte → l = m
  | [], [], _ => rfl
  | [], c :: m, h => by
    have : shownByte c ≠ [] := by unfold shownByte; split <;> simp
    simp_all [List.flatMap_cons]
  | c :: l, [], h => by
    have : shownByte c ≠ [] := by unfold shownByte; split <;> simp
    simp_all [List.flatMap_cons]
  | c :: l, d :: m, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨rfl, h'⟩ := shownByte_inj h
    rw [shownBytes_inj h']

theorem shownName_range : ∀ {a : Name} {b : UInt8}, b ∈ shownName a → 33 ≤ b.toNat ∧ b.toNat < 127
  | .anonymous, _, h => by cases h
  | .str p s, b, h => by
    simp only [shownName, List.mem_append, List.mem_cons, List.mem_flatMap] at h
    rcases h with h | rfl | ⟨c, _, h⟩
    · exact shownName_range h
    · decide
    · have := shownByte_range h; omega
  | .num p n, b, h => by
    simp only [shownName, List.mem_append, List.mem_cons] at h
    rcases h with h | rfl | h
    · exact shownName_range h
    · decide
    · have := digits_range h; omega

theorem shownName_inj : ∀ {a b : Name}, shownName a = shownName b → a = b := by
  let P : UInt8 → Prop := fun b => b.toNat = 35 ∨ b.toNat = 46
  have hs : ∀ (s : String), ∀ b ∈ s.toByteArray.data.toList.flatMap shownByte, ¬ P b := by
    intro s b h
    obtain ⟨c, _, h⟩ := List.mem_flatMap.mp h
    have := shownByte_range h
    simp only [P]; omega
  have hn : ∀ (n : Nat), ∀ b ∈ digits n, ¬ P b := by
    intro n b h
    have := digits_range h
    simp only [P]; omega
  have p46 : P 46 := .inr rfl
  have p35 : P 35 := .inl rfl
  intro a
  induction a with
  | anonymous => intro b h; cases b <;> simp [shownName] at h ⊢
  | str p s ih =>
    intro b h
    cases b with
    | anonymous => simp [shownName] at h
    | str q t =>
      obtain ⟨h1, -, h2⟩ := last_split (P := P) p46 p46 (hs s) (hs t) h
      have h3 := shownBytes_inj h2
      rw [ih h1, String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h3))]
    | num q n => exact absurd (last_split (P := P) p46 p35 (hs s) (hn n) h).2.1 (by decide)
  | num p n ih =>
    intro b h
    cases b with
    | anonymous => simp [shownName] at h
    | str q t => exact absurd (last_split (P := P) p35 p46 (hn n) (hs t) h).2.1 (by decide)
    | num q m =>
      obtain ⟨h1, -, h2⟩ := last_split (P := P) p35 p35 (hn n) (hn m) h
      rw [ih h1, digits_inj h2]

theorem trueLine_prefix {φ ψ : Sentence} {t : Bytes} (h : trueLine φ ++ t = trueLine ψ) : φ = ψ := by
  have space : ∀ (χ : Sentence), ∀ w ∈ word "TRUE" :: χ.words false, ' ' ∉ w := fun χ w hw h => by
    have := trueWords_plain χ w hw _ h
    revert this; decide
  obtain ⟨u, v, h1, h2, -⟩ := List.append_eq_map_iff.mp h
  have hs : ∀ c ∈ u, c.toNat < 256 := fun c hc => by
    have := trueText_ascii ψ c (h1 ▸ List.mem_append_left _ hc); omega
  have h3 := bytes_inj (fun c hc => by have := trueText_ascii φ c hc; omega) hs h2.symm
  subst h3
  obtain rfl : v = [] := trueText_whole (φ := ψ) (by simpa [trueText] using h1.symm)
  exact (trueLine_injective (by simpa [trueLine] using congrArg (List.map byte) h1)).symm

theorem trueLine_head (φ : Sentence) : ∃ r, trueLine φ = 84 :: r := by
  simp only [trueLine, trueText, spaced, word, List.flatMap_cons]
  exact ⟨_, rfl⟩

theorem no_space {l : Bytes} (h : ∀ b ∈ l, 33 ≤ b.toNat) : (32 : UInt8) ∉ l := fun h' =>
  absurd (h _ h') (by decide)

theorem digits_space (n : Nat) : (32 : UInt8) ∉ digits n :=
  no_space fun _ h => by have := digits_range h; omega

theorem name_space (a : Name) : (32 : UInt8) ∉ shownName a := no_space fun _ h => (shownName_range h).1

theorem number_split {n m : Nat} {r s : Bytes} (h : digits n ++ 32 :: r = digits m ++ 32 :: s) :
    n = m ∧ r = s :=
  have ⟨h1, h2⟩ := byte_split (digits_space n) (digits_space m) h
  ⟨digits_inj h1, h2⟩

theorem Line.cut {l m : Line} (h : l.text <+: m.text) (hl : ∀ t, l ≠ .note t) : l = m := by
  obtain ⟨t, h⟩ := h
  have ht {b : UInt8} {r : Bytes} (ψ : Sentence) (hb : b ≠ 84) (h : b :: r = trueLine ψ) : False := by
    obtain ⟨r, h1⟩ := trueLine_head ψ
    rw [h1] at h; exact hb (List.cons.inj h).1
  cases l with
  | note t => exact absurd rfl (hl t)
  | «true» φ =>
    obtain ⟨r, h1⟩ := trueLine_head φ
    cases m with
    | «true» ψ => rw [trueLine_prefix h]
    | _ => simp [text, h1, word, byte] at h
  | unproved a =>
    cases m with
    | unproved b =>
      simp only [text, word, List.append_assoc] at h
      have h := List.append_cancel_left h
      have h : shownName a ++ 32 :: (59 :: t) = shownName b ++ 32 :: [59] := by simpa [byte] using h
      rw [shownName_inj (byte_split (name_space a) (name_space b) h).1]
    | «true» ψ => exact (ht ψ (by decide) h).elim
    | _ => simp [text, word, byte] at h
  | accept n k =>
    cases m with
    | accept n' k' =>
      simp only [text, List.append_assoc] at h
      have h := List.append_cancel_left h
      have h : digits n ++ 32 :: ((word "BYTES ").map byte ++ (digits k ++ 32 :: ((word "LINES").map byte ++ t))) =
          digits n' ++ 32 :: ((word "BYTES ").map byte ++ (digits k' ++ 32 :: (word "LINES").map byte)) := by
        simpa [word, byte] using h
      obtain ⟨rfl, h1⟩ := number_split h
      have h1 := List.append_cancel_left h1
      rw [(number_split h1).1]
    | «true» ψ => exact (ht ψ (by decide) h).elim
    | _ => simp [text, word, byte] at h

theorem Line.text_inj {l m : Line} (h : l.text = m.text) : l = m := by
  by_cases hl : ∃ t, l = .note t
  · obtain ⟨t, rfl⟩ := hl
    by_cases hm : ∃ t, m = .note t
    · obtain ⟨t', rfl⟩ := hm; rw [(List.cons.inj h).2]
    · exact (cut (h ▸ List.prefix_refl _) fun t h => hm ⟨t, h⟩).symm
  · exact cut (h ▸ List.prefix_refl _) fun t h => hl ⟨t, h⟩

theorem Line.ascii (l : Line) (hn : ∀ t, l = .note t → printable t) : printable l.text := by
  have fixed {w : String} (h : ((word w).map byte).all (fun b => 32 ≤ b.toNat ∧ b.toNat < 127) = Bool.true) :
      printable ((word w).map byte) := by simpa [printable] using h
  have num (n) : printable (digits n) := fun b h => by have := digits_range h; omega
  have app {a b : Bytes} (ha : printable a) (hb : printable b) : printable (a ++ b) :=
    fun x h => (List.mem_append.mp h).elim (ha x) (hb x)
  cases l with
  | unproved a =>
    exact app (app (fixed (by decide)) fun b h => by have := shownName_range h; omega) (fixed (by decide))
  | «true» φ =>
    intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have := trueText_ascii φ c hc
    simp only [byte, UInt8.toNat_ofNat']; omega
  | accept n k => exact app (app (app (app (fixed (by decide)) (num n)) (fixed (by decide))) (num k)) (fixed (by decide))
  | note t =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · decide
    · exact hn t rfl b h

theorem printable.ends {t : Bytes} (h : printable t) : lineEnd ∉ t := fun h' => absurd (h _ h').1 (by decide)

theorem printed_eq (ls : List Line) : printed ls = printLines (ls.map Line.text) := by
  simp [printed, printLines, List.flatMap_map, lineEnd]

theorem File.Sound.words {f : File} (h : f.Sound) {d : Decl} (hd : d ∈ f.decls) {t : Name} (φ : Sentence)
    (hp : d.Proves t φ.tree) (hu : ∀ c ∈ φ.tree.uses, f.Usual c) (hn : ¬ f.Unproved t) : φ.Holds :=
  φ.expand_holds ▸ h d hd t φ.expand hp hu hn

inductive Output
  | accept (n : Nat) (ls : List Line)
  | other (code : Nat) (notes : List Bytes)

namespace Output

def lines : Output → List Line
  | accept n ls => ls ++ [.accept n ls.length]
  | other _ ts => ts.map .note

def text (r : Output) : Bytes := printLines (r.lines.map Line.text)

def exitCode : Output → Nat
  | accept .. => 0
  | other c _ => c

def Fits (f : File) : Line → Prop
  | .unproved a => f.Unproved a
  | .true φ => ∃ d ∈ f.decls, ∃ t, d.Proves t φ.tree ∧ (∀ c ∈ φ.tree.uses, f.Usual c) ∧ ¬ f.Unproved t
  | .note t => printable t
  | .accept .. => False

def Holds (Typed : File → Prop) (input : Option Bytes) : Output → Prop
  | accept n ls => ∃ b f, input = some b ∧ b.length = n ∧ Denotes b f ∧ Typed f ∧
      (∀ l ∈ ls, Fits f l) ∧ ∀ a, f.Unproved a → .unproved a ∈ ls
  | other c ts => c ≠ 0 ∧ ∀ t ∈ ts, printable t

def Runs (Typed : File → Prop) (R : Run → Prop) : Prop :=
  ∀ x, R x → ∃ r : Output, r.Holds Typed x.input ∧ x.reported <+: r.text ∧
    (x.exit = .code 0 → r.exitCode = 0 ∧ x.reported = r.text)

variable {Typed : File → Prop} {input : Option Bytes} {r : Output}

theorem Holds.ends (h : r.Holds Typed input) : ∀ l ∈ r.lines, lineEnd ∉ l.text := by
  intro l hl
  refine (l.ascii ?_).ends
  rintro t rfl
  cases r with
  | accept n ls =>
    obtain ⟨_, _, _, _, _, _, h1, _⟩ := h
    simp only [lines, List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hl
    exact h1 _ hl
  | other c ts =>
    simp only [lines, List.mem_map, Line.note.injEq, exists_eq_right] at hl
    exact h.2 t hl

theorem Holds.whole (h : r.Holds Typed input) : completeLines r.text = r.lines.map Line.text := by
  have := completeLines_printLines (r.lines.map Line.text)
    (by simp only [List.mem_map]; rintro _ ⟨l, hl, rfl⟩; exact h.ends l hl) .nil (by simp)
  rwa [List.append_nil] at this

theorem claim {R : Run → Prop} {T : File → Prop} (hs : ∀ f, Typed f → T f ∧ f.Sound) (h : Runs Typed R) :
    Claim R T := by
  intro x hx
  obtain ⟨r, hr, hp, hc⟩ := h x hx
  rw [text, ← printed_eq] at hp hc
  refine ⟨r.lines, hp, fun before l after e => ?_, fun h0 => ⟨(hc h0).2, ?_⟩⟩
  · have hl : l ∈ r.lines := e ▸ List.mem_append_right _ (.head _)
    cases r with
    | other c ts =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      exact hr.2 t ht
    | accept n ls =>
      obtain ⟨b, f, h1, h2, h3, h4, h5, h6⟩ := hr
      rcases List.eq_nil_or_concat after with rfl | ⟨after, m, rfl⟩
      · have e : ls ++ [.accept n ls.length] = before ++ [l] := e
        have ⟨e1, e2⟩ := List.append_inj' e rfl
        subst e1
        obtain rfl := (List.cons.inj e2).1
        exact ⟨rfl, rfl, b, f, h2, h1, (Short.denotes_iff b f).mpr h3, (hs f h4).1, (hs f h4).2, fun a => ⟨h6 a, h5 (.unproved a)⟩⟩
      · have e : ls ++ [.accept n ls.length] = (before ++ l :: after) ++ [m] := by simpa [lines] using e
        have h7 := h5 l ((List.append_inj' e rfl).1 ▸ List.mem_append_right _ (.head _))
        cases l with
        | «true» φ =>
          obtain ⟨d, hd, t, h8, h9, h10⟩ := h7
          exact (hs f h4).2.words hd φ h8 h9 h10
        | note => exact h7
        | unproved => trivial
        | accept => exact h7.elim
  · cases r with
    | accept n ls => exact ⟨n, ls.length, by simp [lines]⟩
    | other c ts => exact absurd (hc h0).1 hr.1

theorem text_inj {s : Output} {input' : Option Bytes} (hr : r.Holds Typed input) (hs : s.Holds Typed input')
    (h : r.text = s.text) : r.lines = s.lines :=
  (List.map_inj_right fun _ _ => Line.text_inj).mp (hr.whole.symm.trans (h ▸ hs.whole))

end Output

theorem prefix_of_ends {p q r : Bytes} (hp : lineEnd ∉ p) (h : p <+: q ++ lineEnd :: r) : p <+: q := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append q _) with h1 | ⟨t, rfl⟩
  · exact h1
  · obtain ⟨u, h⟩ := h
    rw [List.append_assoc, List.append_cancel_left_eq] at h
    cases t with
    | nil => simp
    | cons c t => exact absurd (by simp [(List.cons.inj h).1]) hp

theorem split_printed {l : Line} (hn : ∀ t, l ≠ .note t) {z : Bytes} :
    ∀ {ls : List Line} {y : Bytes}, (∀ m ∈ ls, lineEnd ∉ m.text) → (y = [] ∨ ∃ w, y = w ++ [lineEnd]) →
      y ++ l.text ++ z <+: printLines (ls.map Line.text) →
      ∃ before after, ls = before ++ l :: after ∧ y = printLines (before.map Line.text)
  | [], y, _, _, h => by
    have h1 : l.text = [] := by
      have := List.prefix_nil.mp h
      simp only [List.append_eq_nil_iff] at this
      exact this.1.2
    exact absurd (Line.cut (m := .note []) (h1 ▸ List.nil_prefix) hn) (hn _)
  | m :: ls, y, he, hy, h => by
    have hl : lineEnd ∉ l.text := (l.ascii fun t e => absurd e (hn t)).ends
    have e : printLines ((m :: ls).map Line.text) = m.text ++ lineEnd :: printLines (ls.map Line.text) := by
      simp [printLines]
    rw [e] at h
    rcases hy with rfl | ⟨w, rfl⟩
    · have h1 := prefix_of_ends hl ((List.prefix_append _ _).trans h)
      cases Line.cut h1 hn
      exact ⟨[], ls, rfl, rfl⟩
    · have h1 : w ++ [lineEnd] <+: m.text ++ lineEnd :: printLines (ls.map Line.text) := by
        rw [List.append_assoc] at h; exact (List.prefix_append _ _).trans h
      have h2 : m.text ++ [lineEnd] <+: w ++ [lineEnd] := by
        rcases List.prefix_or_prefix_of_prefix (l₂ := m.text ++ [lineEnd]) h1 ⟨_, List.append_assoc ..⟩ with h3 | h3
        · rcases List.prefix_concat_iff.mp h3 with h3 | h3
          · exact h3 ▸ List.prefix_refl _
          · exact absurd (h3.subset (by simp)) (he m (.head _))
        · exact h3
      obtain ⟨y, h2⟩ := h2
      rw [← h2] at h ⊢
      have h3 : y ++ l.text ++ z <+: printLines (ls.map Line.text) := by
        have : m.text ++ [lineEnd] ++ (y ++ l.text ++ z) <+: m.text ++ [lineEnd] ++ printLines (ls.map Line.text) := by
          simpa [List.append_assoc] using h
        exact (List.prefix_append_right_inj _).mp this
      have hy : y = [] ∨ ∃ w, y = w ++ [lineEnd] := by
        rcases List.eq_nil_or_concat y with rfl | ⟨u, c, rfl⟩
        · exact .inl rfl
        · rw [List.concat_eq_append, ← List.append_assoc] at h2
          obtain rfl := List.cons.inj (List.append_inj' h2 rfl).2 |>.1
          exact .inr ⟨u, by simp⟩
      obtain ⟨before, after, rfl, rfl⟩ := split_printed hn (fun m h => he m (.tail _ h)) hy h3
      exact ⟨m :: before, after, rfl, by simp [printLines]⟩

theorem Claim.said {R : Run → Prop} {T : File → Prop} (h : Claim R T) {x : Run} (hx : R x) {l : Line}
    (hn : ∀ t, l ≠ .note t) {y z : Bytes} (hy : y = [] ∨ ∃ w, y = w ++ [lineEnd])
    (e : x.reported = y ++ l.text ++ z) :
    ∃ before after, l.Says T x.input before after ∧ y = printed before := by
  obtain ⟨ls, h1, h2, -⟩ := h x hx
  rw [e, printed_eq] at h1
  obtain ⟨before, after, rfl, h3⟩ := split_printed hn (fun m hm => by
    obtain ⟨p, q, e⟩ := List.append_of_mem hm
    have := h2 p m q e
    exact (m.ascii fun t e => by subst e; exact this).ends) hy h1
  exact ⟨before, after, h2 _ _ _ rfl, by rw [printed_eq, h3]⟩

end Soulgem
