module

public import Soulgem.Checker.Read.GenOk

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m m' : Mem} {l l' : Loc} {d n : Nat} {cs : List Char}
  {ws : List Nat} {Q : Mem → Loc → Prop}

def Reads (Pr : Fn → Stmt) (d n : Nat) (s : Stmt) (X : Src → List Char → List Nat → Prop) : Prop :=
  ∀ k m l, Room n l → Ends Pr k s (fun m' l' => ∃ cs ws, X (src m) cs ws ∧ Step d n m l m' l' cs ws) m l

theorem Reads.part {d' n' : Nat} {s : Stmt} {X} (h : Reads Pr d' n' s X) (S : Step d n m l m' l' cs ws) (hd : d ≤ d')
    (hr : Room (n + n') l)
    (hQ : ∀ m'' l'' cs' ws', X (src m) cs' ws' → Step d (n + n') m l m'' l'' (cs ++ cs') (ws ++ ws') →
      (∀ y, 50 ≤ y ∧ y < d' → l'' y = l' y) → Q m'' l'') : Ends Pr k s Q m' l' :=
  wp_part (X := X (src m)) S hd (S.src_eq ▸ h k m' l' (S.room hr)) hQ

def Flat (cs : List Char) (j : Json) : Prop := Short.Spells j cs ∧ '\n' ∉ cs

def Value (t : Tm) (f : Src) (cs : List Char) (ws : List Nat) : Prop :=
  ∃ j, Flat cs j ∧ Enc f t ws j

theorem chars_flat {s ds : List Char} (h : Short.Chars s ds) : '\n' ∉ s := by
  have hex : ∀ {a b c d n}, hex4 a b c d = some n → '\n' ∉ [a, b, c, d] := by
    intro a b c d n h hm
    have e : hexDigit '\n' = none := by decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [hex4, List.foldlM, e, Option.bind_eq_some_iff] at h
  induction h with
  | nil => simp
  | plain h1 _ _ ih =>
    simp only [List.mem_cons, not_or]; exact ⟨by rintro rfl; revert h1; decide, ih⟩
  | @short e _ _ _ h1 _ ih =>
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, by rintro rfl; revert h1; simp [escape], ih⟩
  | hex h1 _ _ ih => have := hex h1; simp at this ⊢; simp [this, ih]
  | pair h1 _ h2 _ _ ih =>
    have := hex h1; have h' := hex h2; simp at this h' ⊢; simp [this, h', ih]

theorem spell_chars (ds : List Char) : Short.Chars (spell ds) ds := by
  induction ds with
  | nil => exact .nil
  | cons c ds ih =>
    show Short.Chars (spellChar c ++ spell ds) _
    by_cases h : 0x20 ≤ c.toNat ∧ c ≠ '"' ∧ c ≠ '\\'
    · rw [spell_plain h.1 h.2.1 h.2.2]; exact .plain h.1 (by simp [h.2]) ih
    · by_cases h1 : c = '"'
      · subst h1; exact .short (by decide) ih
      by_cases h2 : c = '\\'
      · subst h2; exact .short (by decide) ih
      by_cases h3 : c = '\n'
      · subst h3; exact .short (by decide) ih
      by_cases h4 : c = '\r'
      · subst h4; exact .short (by decide) ih
      have hc : c.toNat < 32 := by
        apply Nat.lt_of_not_le; intro h'; exact h ⟨h', h1, h2⟩
      have key : ∀ k < 32, hex4 '0' '0' (hexChar (k / 16)) (hexChar (k % 16)) = some k := by
        decide +kernel
      have := Short.Chars.hex (key _ hc) (.inl (by omega)) ih
      rw [show Char.ofNat c.toNat = c from Char.ofNat_toNat c] at this
      simpa only [spellChar, h1, h2, h3, h4, hc, ite_false, ite_true, List.cons_append, List.nil_append]
        using this

theorem num_flat {v : Nat} : Flat v.repr.toList (.num v) := ⟨by
  simpa only [Int.repr_eq_ite, ite_eq_left (Int.natCast_nonneg v), Int.toNat_natCast] using Short.Spells.num (v : Int), by
  rw [Nat.toList_repr]; exact fun h => absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)⟩

theorem bytes_one {c : Char} (h : c.toNat < 128) : (bytes [c]).length = 1 := by rw [bytes_ascii h]; rfl

theorem string_ok : Reads Pr d Tm.str.size string (Value .str) := by
  intro k m l hr
  simp only [Tm.size] at hr
  have q1 : (bytes ['"']).length = 1 := bytes_one (by decide)
  have hh : high = 2 ^ 31 := rfl
  have hr' := hr; obtain ⟨r1, r2, -⟩ := hr'
  refine wp_seq (wp_lit (Step.refl d m l) (hr.mono (by omega)) fun l1 e1 S1 => ?_)
  rw [q1] at S1 e1
  have p1 : l1 40 = l 40 + 1 := by rw [e1, set_same]
  refine wp_seq (wp_set (wp_seq ?_))
  rw [show P.eval m l1 = l 40 + 1 from p1]
  refine wp_loop (fun m' l' => m' = m ∧ ∃ s ds, s = spell ds ∧ l' 43 = l 40 + 1 ∧
    Step d 7 m l m l' (['"'] ++ s) []) ?_ ?_ ?_
  · refine ⟨rfl, [], [], rfl, set_same, ?_⟩
    simpa using (S1.mono (n' := 7) (by omega)).setL (x := 43) (v := l 40 + 1) (by omega)
  · rintro k' - m' l' ⟨rfl, s, ds, i1, i3, S⟩ ⟨hq, hlt⟩
    have hlt : l' 40 < high := hlt
    refine wp_mono (character_ok (by omega) hq) ?_
    rintro m' l'' ⟨rfl, n, hn, ⟨c, x1, x2⟩, rfl⟩
    have T : Step d 6 m' l' m' (set (set l' 44 (rd m' .tx (l' 40))) 40 (l' 40 + n)) (spellChar c) [] :=
      ⟨x1, by rw [set_same, x2], trivial, by rw [set_ne (by decide), set_ne (by decide)]; rfl, by
        rw [set_same, set_ne (by decide), set_ne (by decide)]; omega, fun _ _ _ => rfl,
        fun y hy => by rw [set_ne (by omega), set_ne (by omega)]⟩
    refine ⟨rfl, s ++ spellChar c, ds ++ [c], by simp [i1, spell], ?_, ?_⟩
    · rw [set_ne (by decide), set_ne (by decide)]; exact i3
    · have t := S.trans T (Nat.le_refl d)
      have z := S.size
      refine ⟨by simpa using t.text, by simpa using t.pos, t.out, by simpa using t.top, ?_, t.mem, t.loc⟩
      rw [set_same, set_ne (by decide), set_ne (by decide)]; omega
  · rintro m' l' ⟨rfl, s, ds, i1, i3, S⟩ -
    refine wp_seq (wp_set ?_)
    have p := S.pos
    have z := S.size
    rw [bytes_append, List.length_append, q1] at p
    have v : (Exp.sub P (.var 43)).eval m' l' = (bytes s).length := by
      simp only [Exp.eval, P, i3, p]; omega
    rw [v]
    refine wp_seq (wp_lit (S.setL (x := 42) (v := (bytes s).length) (by omega)) (hr.mono (by omega))
      fun l2 e2 S2 => ?_)
    rw [q1] at S2 e2
    have e4 : l2 42 = (bytes s).length := by rw [e2, set_ne (by decide), set_same]
    have e5 : l2 43 = l 40 + 1 := by rw [e2, set_ne (by decide), set_ne (by decide), i3]
    have b : (bytes s).length < 2 ^ 32 := by omega
    refine wp_seq (wp_push S2 (hr.mono (by omega)) (show l2 43 < 2 ^ 32 by omega) fun m3 l3 S3 e3 =>
      wp_push S3 (hr.mono (by omega)) (show l3 42 < 2 ^ 32 by rw [e3 42 (by decide), e4]; exact b) fun m4 l4 S4 _ => ?_)
    have t := (has_append.mp S.text).2
    rw [q1] at t
    subst i1
    have i1 := spell_chars ds
    refine ⟨_, _, ⟨_, ⟨.str i1, by simp [chars_flat i1]⟩, .str ⟨ds, ?_, ?_, rfl⟩⟩, S4⟩
    · show At _ (l2 43) _; rw [e5]; exact t
    · show l3 42 = _; rw [e3 42 (by decide), e4]

def Blank (w : List Char) : Prop := Short.Blank w ∧ '\n' ∉ w

def Skips (Pr : Fn → Stmt) (g : Stmt) : Prop := ∀ {k d n m l m' l' cs ws Q}, Step d n m l m' l' cs ws →
  (∀ l'' w, Blank w → (∀ y, y ≠ 40 → l'' y = l' y) → Step d n m l m' l'' (cs ++ w) ws → Q m' l'') → Ends Pr k g Q m' l'

theorem skips_skip : Skips Pr .skip := fun S h => wp_skip (h _ [] ⟨by simp [Short.Blank], by simp⟩ (fun _ _ => rfl) (by simpa using S))

theorem skips_loop : Skips Pr gapLoop := by
  intro k d n m l m' l' cs ws Q S h
  refine wp_loop (fun m'' l'' => m'' = m' ∧ ∃ w, Blank w ∧ (∀ y, y ≠ 40 → l'' y = l' y) ∧ Step d n m l m' l'' (cs ++ w) ws)
    ⟨rfl, [], ⟨by simp [Short.Blank], by simp⟩, fun _ _ => rfl, by simpa using S⟩ ?_ ?_
  · rintro k' - m'' l1 ⟨rfl, w, b, o, S⟩ ⟨h1, h2⟩
    have h1 : rd m'' .tx (l1 40) ∈ [32, 9, 13] := oneOf_holds.mp h1
    have h2 : l1 40 < high := h2
    have hh : high = 2 ^ 31 := rfl
    refine skip_ok (by omega) ?_
    obtain ⟨c, c1, c2⟩ : ∃ c : Char, bytes [c] = [rd m'' .tx (l1 40)] ∧ Blank [c] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h | h | h <;> rw [h]
      · exact ⟨' ', by decide, by simp [Short.Blank], by decide⟩
      · exact ⟨'\t', by decide, by simp [Short.Blank], by decide⟩
      · exact ⟨'\r', by decide, by simp [Short.Blank], by decide⟩
    refine ⟨rfl, w ++ [c], ⟨fun x hx => (List.mem_append.mp hx).elim (b.1 x) (c2.1 x), fun hx =>
      (List.mem_append.mp hx).elim b.2 c2.2⟩, fun y hy => (set_ne hy).trans (o y hy), ?_⟩
    have z := S.size
    have T : Has m'' (l1 40) [c] := by rw [Has, c1]; exact ⟨rfl, trivial⟩
    refine ⟨?_, ?_, S.out, by rw [set_ne (by decide)]; exact S.top, ?_, S.mem, fun y hy => by rw [set_ne (by omega)]; exact S.loc y hy⟩
    · rw [← List.append_assoc, has_append]
      exact ⟨S.text, by rw [Has, S.text_eq, S.pos] at T; exact T⟩
    · rw [set_same, S.pos, ← List.append_assoc, bytes_append _ [c], List.length_append, c1]; simp only [List.length_singleton]; omega
    · rw [set_same, set_ne (by decide)]; omega
  · rintro _ l1 ⟨rfl, w, b, o, S⟩ -
    exact h l1 w b o S

theorem skips_gap [Procs Pr] : Skips Pr gap := by
  intro k d n m l m' l' cs ws Q S h
  refine wp_call fun k' _ => ?_
  rw [Procs.gap (Pr := Pr)]
  refine wp_seq (wp_set (wp_seq ?_))
  generalize hl0 : R.set _ 40 _ = l0
  have e40 : l0 40 = l' 40 := by subst hl0; rw [set_same]; rfl
  refine skips_loop (Step.refl 50 m' l0) fun l1 w b _ S1 => wp_set (h _ w b (fun y hy => set_ne hy) ?_)
  have p := S1.pos
  have z := S1.size.1
  have z0 := S.size
  have v : R.set l' 40 (R.set l1 0 (P.eval m' l1) 0) 40 = l1 40 := by rw [set_same, set_same]; rfl
  rw [e40] at p z
  rw [List.nil_append] at p
  refine ⟨has_append.mpr ⟨S.text, ?_⟩, ?_, S.out, by rw [set_ne (by decide)]; exact S.top, ?_, S.mem, fun y hy => by rw [set_ne (by omega)]; exact S.loc y hy⟩
  · have t := S1.text
    rw [e40] at t
    rwa [List.nil_append, Has, S.text_eq, S.pos] at t
  · rw [v, p, S.pos, bytes_append, List.length_append, Nat.add_assoc]
  · rw [v, set_ne (by decide)]; omega

inductive Parts : List Char → List Json → Prop
  | one {s x w} : Flat s x → Blank w → Parts (s ++ w) [x]
  | snoc {s xs w t x w'} : Parts s xs → Blank w → Flat t x → Blank w' → Parts (s ++ [','] ++ w ++ t ++ w') (xs ++ [x])

theorem Parts.elements {s xs} (h : Parts s xs) : Short.Elements (s ++ [']']) xs := by
  have key : ∀ {s xs}, Parts s xs → ∀ {w t ys}, Blank w → Short.Elements t ys → Short.Elements (s ++ ',' :: w ++ t) (xs ++ ys) := by
    intro s xs h
    induction h with
    | one h b => intro w t ys b' h'; simpa using Short.Elements.more h.1 b.1 b'.1 h'
    | snoc _ b h b' ih =>
      intro w t ys b2 h'
      simpa using ih b (Short.Elements.more h.1 b'.1 b2.1 h')
  cases h with
  | one h b => simpa using Short.Elements.last h.1 b.1
  | snoc h b h' b' => simpa using key h b (Short.Elements.last h'.1 b'.1)

theorem Parts.flat {s xs} (h : Parts s xs) : '\n' ∉ s := by
  induction h with
  | one h b => simp [h.2, b.2]
  | snoc _ b h b' ih => simp [ih, h.2, b.2, b'.2]

theorem Parts.length {s xs} (h : Parts s xs) : xs.length ≤ (bytes s).length + 1 := by
  induction h with
  | one => simp
  | snoc _ _ _ _ ih =>
    simp only [bytes_append, List.length_append, bytes_one (show ','.toNat < 128 by decide), List.length_singleton]
    omega

theorem Step.patch {w v : Nat} (S : Step d n m l m' l' cs (w :: ws)) (hv : v < 2 ^ 32) (ho : l' 41 < 2 ^ 32) :
    Step d n m l (wr m' .dg (l 41) v) l' cs (v :: ws) where
  text := S.text
  pos := S.pos
  out := by
    have := S.top; simp only [List.length_cons] at this
    refine ⟨by rw [rd_wr_same]; exact Nat.mod_eq_of_lt hv, at_congr (fun i hi => ?_) S.out.2⟩
    exact rd_wr_ne _ _ _ (by omega)
  top := S.top
  size := S.size
  mem c i hi := by
    have := S.top; simp only [List.length_cons] at this
    rw [rd_wr, ite_eq_right, S.mem c i hi]
    rintro ⟨rfl, e⟩
    rcases hi with hi | hi
    · exact hi rfl
    · omega
  loc := S.loc

theorem list_ok {t : Tm} {g st : Stmt} {N : Nat} (hg : Skips Pr g) (hd : 50 ≤ d) (h : Reads Pr (d + 2) N st (Value t)) :
    Reads Pr d (N + 5) (listGen d g st) (fun f cs ws => ∃ js us, Flat cs (.arr js) ∧ ws = js.length :: us ∧ Encs f t us js) := by
  intro k m l hr
  have hh : high = 2 ^ 31 := rfl
  have q1 : ∀ c : Char, c.toNat < 128 → (bytes [c]).length = 1 := fun c => bytes_one
  have hr' := hr; obtain ⟨r1, r2, r3⟩ := hr'
  refine wp_seq (wp_lit (Step.refl d m l) (hr.mono (by rw [q1 _ (by decide)]; omega)) fun l1 e1 S1 => ?_)
  rw [q1 _ (by decide)] at S1
  have o1 : l1 41 = l 41 := by simpa using S1.top
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))
  generalize e2 : set (set (set l1 d _) 41 _) (d + 1) _ = l2
  have f2 : l2 40 = l1 40 ∧ l2 41 = l1 41 + 1 ∧ l2 d = l 41 ∧ l2 (d + 1) = 0 := by
    subst e2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [set_ne (by omega), set_ne (by omega), set_ne (by omega)]
    · rw [set_ne (by omega), set_same]; simp only [O, Exp.eval, set_ne (show 41 ≠ d by omega)]; omega
    · rw [set_ne (by omega), set_ne (by omega), set_same]; exact o1
    · rw [set_same]; rfl
  have S2 : Step d 1 m l m l2 (['['] ++ []) (rd m .dg (l 41) :: []) := by
    refine ⟨by simpa using S1.text, by rw [f2.1]; simpa using S1.pos, ⟨rfl, trivial⟩, ?_, ?_,
      fun _ _ _ => rfl, ?_⟩
    · rw [f2.2.1, o1]; rfl
    · have := S1.size; rw [f2.1, f2.2.1, o1]; omega
    · intro y hy; subst e2
      rw [set_ne (by omega), set_ne (by omega), set_ne (by omega)]; exact S1.loc y hy
  clear e2
  refine hg S2 fun l3 w0 b0 g2 S2 => ?_
  have f3 : l3 d = l 41 ∧ l3 (d + 1) = 0 := ⟨(g2 _ (by omega)).trans f2.2.2.1, (g2 _ (by omega)).trans f2.2.2.2⟩
  clear f2 g2
  have fin : ∀ {m3 : Mem} {l3 : Loc} {cs' ws' js}, js.length ≤ (bytes cs').length + 1 →
      l3 d = l 41 → l3 (d + 1) = js.length →
      Step d (N + 2) m l m3 l3 (['['] ++ cs') (rd m .dg (l 41) :: ws') → Encs (src m) t ws' js →
      Flat (['['] ++ cs' ++ [']']) (.arr js) →
      Ends Pr k (lit [']'] ;; .store .dg (.var d) (.var (d + 1))) (fun m' l' =>
        ∃ cs ws, (∃ js us, Flat cs (.arr js) ∧ ws = js.length :: us ∧ Encs (src m) t us js) ∧ Step d (N + 5) m l m' l' cs ws) m3 l3 := by
    intro m3 l3 cs' ws' js hl g1 g2 S E T
    refine wp_seq (wp_lit S (hr.mono (by rw [q1 _ (by decide)]; omega)) fun l4 e4 S4 => wp_store ?_)
    rw [q1 _ (by decide)] at S4
    have p := S4.pos; have z := S4.size
    simp only [bytes_append, List.length_append, q1 _ (show '['.toNat < 128 by decide),
      q1 _ (show ']'.toNat < 128 by decide)] at p
    have h1 : (Exp.var d).eval m3 l4 = l 41 := by
      simp only [Exp.eval, e4, set_ne (show d ≠ 40 by omega), g1]
    have h2 : (Exp.var (d + 1)).eval m3 l4 = js.length := by
      simp only [Exp.eval, e4, set_ne (show d + 1 ≠ 40 by omega), g2]
    rw [h1, h2]
    exact ⟨_, _, ⟨_, _, T, rfl, E⟩, (S4.patch (by omega) (by omega)).mono (by omega)⟩
  refine wp_seq (wp_ite (fun _ => wp_skip ?_) fun _ => ?_)
  · exact fin (cs' := w0) (js := []) (by simp) f3.1 f3.2 (by simpa using S2.mono (n' := N + 2) (by omega)) .nil
      ⟨by simpa using Short.Spells.arr (xs := []) nofun b0.1, by simp [b0.2]⟩
  · refine wp_seq (Reads.part h S2 (by omega) (hr.mono (by omega)) fun m3 l4 cs3 ws3 V S3 g3 => wp_seq ?_)
    obtain ⟨j, T3, E3⟩ := V
    refine hg S3 fun l5 w3 b3 g4 S3 => ?_
    refine wp_seq (wp_set (wp_loop (fun m' l' => ∃ cs' ws' js, Parts cs' js ∧ Encs (src m) t ws' js ∧
      l' d = l 41 ∧ l' (d + 1) = js.length ∧
      Step d (N + 2) m l m' l' (['['] ++ (w0 ++ cs')) (rd m .dg (l 41) :: ws')) ?_ ?_ ?_))
    · refine ⟨cs3 ++ w3, ws3, [j], .one T3 b3, by simpa using Encs.snoc .nil E3, ?_, set_same, ?_⟩
      · rw [set_ne (by omega), g4 d (by omega), g3 d (by omega)]; exact f3.1
      · simpa using (S3.setL (x := d + 1) (v := Exp.eval m3 l5 (.lit 1)) (by omega)).mono (n' := N + 2) (by omega)
    · rintro k' - m' l' ⟨cs', ws', js, i1, i2, i4, i5, S⟩ ⟨-, c1, c2⟩
      have c1 : l' 40 < high := c1
      have c2 : l' 41 < high := c2
      have hl := i1.length
      have p := S.pos
      rw [bytes_append, List.length_append, q1 _ (by decide), bytes_append, List.length_append] at p
      have L : Room (1 + N) l' := by constructor <;> omega
      refine wp_seq (wp_lit (Step.refl d m' l') (L.mono (by rw [q1 _ (by decide)]; omega)) fun l4 e4 S4 => wp_seq ?_)
      rw [q1 _ (by decide)] at S4
      refine hg S4 fun l6 w4 b4 g4 S4 => ?_
      refine wp_seq (Reads.part (d' := d + 2) (n' := N) h (S4.mono (n' := 1) (by omega)) (by omega) L
        fun m5 l7 cs5 ws5 V S5 g5 => wp_seq ?_)
      obtain ⟨j5, T5, E5⟩ := V
      rw [S.src_eq] at E5
      refine hg S5 fun l8 w5 b5 g6 S5 => wp_set ?_
      have n4 : ∀ y, 50 ≤ y → y < d + 2 → l8 y = l' y := fun y h1 h2 => by
        rw [g6 y (by omega), g5 y ⟨h1, h2⟩, g4 y (by omega), e4, set_ne (by omega)]
      refine ⟨cs' ++ [','] ++ w4 ++ cs5 ++ w5, ws' ++ ws5, js ++ [j5], .snoc i1 b4 T5 b5, .snoc i2 E5, ?_, ?_, ?_⟩
      · rw [set_ne (by omega), n4 d (by omega) (by omega)]; exact i4
      · rw [set_same]
        simp only [Exp.eval]
        rw [n4 (d + 1) (by omega) (by omega), i5, List.length_append, List.length_singleton]; omega
      · have t := (S.trans S5 (Nat.le_refl d)).setL (x := d + 1)
          (v := Exp.eval m5 l8 (.add (.var (d + 1)) (.lit 1))) (by omega)
        have z := S5.size
        refine ⟨by simpa using t.text, by simpa [Nat.add_assoc] using t.pos, by simpa using t.out, by simpa using t.top,
          ?_, t.mem, t.loc⟩
        rw [set_ne (by omega), set_ne (by omega)]; omega
    · rintro m' l' ⟨cs', ws', js, i1, i2, i4, i5, S⟩ -
      exact fin (by have := i1.length; rw [bytes_append, List.length_append]; omega) i4 i5 S i2
        ⟨by simpa using i1.elements.arr b0.1, by simp [i1.flat, b0.2]⟩

theorem _root_.Soulgem.Short.Chars.append {s ds t es : List Char} (h : Short.Chars s ds) (h' : Short.Chars t es) : Short.Chars (s ++ t) (ds ++ es) := by
  induction h with
  | nil => exact h'
  | plain a b _ ih => exact .plain a b ih
  | short a _ ih => exact .short a ih
  | hex a b _ ih => exact .hex a b ih
  | pair a b c d _ ih => exact .pair a b c d ih

theorem Step.read {s : List Char} {n : Nat} (h : Has m (l 40) s) (e : l' 40 = l 40 + (bytes s).length) (hn : (bytes s).length ≤ n)
    (o : l' 41 = l 41) (f : ∀ y, y < 40 ∨ 50 ≤ y → l' y = l y) : Step d n m l m l' s [] :=
  ⟨h, e, trivial, by simpa using o, by omega, fun _ _ _ => rfl, fun y hy => f y (by omega)⟩

theorem pushes_ok {d n : Nat} {m0 : Mem} {l0 : Loc} : ∀ {es : List Exp} {k m l cs ws} {Q : Mem → Loc → Prop}, Step d n m0 l0 m l cs ws →
    Room (n + es.length) l0 →
    (∀ e ∈ es, e.eval m l < 2 ^ 32 ∧ ∀ m' l', (∀ y, y ≠ 41 → l' y = l y) → e.eval m' l' = e.eval m l) →
    (∀ m' l', Step d (n + es.length) m0 l0 m' l' cs (ws ++ es.map (·.eval m l)) → Q m' l') → Ends Pr k (pushes es) Q m l
  | [], _, _, _, _, _, _, S, _, _, h => wp_skip (h _ _ (by simpa using S))
  | e :: es, _, m, l, cs, ws, Q, S, hr, he, h => by
    simp only [List.length_cons] at hr h
    refine wp_seq (wp_push S (hr.mono (by omega)) (he e (by simp)).1 fun m1 l1 S1 o => ?_)
    have g : ∀ a ∈ es, a.eval m1 l1 = a.eval m l := fun a ha => (he a (by simp [ha])).2 _ _ o
    refine pushes_ok (es := es) S1 (hr.mono (by omega)) (fun a ha => ?_) fun m2 l2 S2 => h _ _ ?_
    · rw [g a ha]
      exact ⟨(he a (by simp [ha])).1, fun m' l' o' => (he a (by simp [ha])).2 _ _ fun y hy => (o' y hy).trans (o y hy)⟩
    · rw [List.map_congr_left g] at S2
      rw [show n + (es.length + 1) = n + 1 + es.length by omega]
      simpa using S2

theorem spellOut_ok {n v : Nat} {m0 : Mem} {l0 : Loc} (S : Step d n m0 l0 m l cs ws) (hr : Room (n + 6) l0) (hv : l 45 = v)
    (hc : v.IsValidChar) (h : ∀ m' l', Step d (n + 6) m0 l0 m' l' cs (ws ++ bytes (spellChar (.ofNat v))) → Q m' l') :
    Ends Pr k spellOut Q m l := by
  subst hv
  generalize hv : l 45 = v at *
  have t := ofNat_toNat hc
  have lt : v < 2 ^ 21 := by rcases hc with h | h <;> omega
  have go : ∀ {es : List Exp} {k}, es.length ≤ 6 → es.map (·.eval m l) = bytes (spellChar (.ofNat v)) →
      (∀ e ∈ es, ∀ m' l', (∀ y, y ≠ 41 → l' y = l y) → e.eval m' l' = e.eval m l) → Ends Pr k (pushes es) Q m l := by
    intro es k hl e he
    refine pushes_ok S (hr.mono (by omega)) (fun a ha => ⟨?_, he a ha⟩) fun m' l' S' => h m' l' (e ▸ S'.mono (by omega))
    have : a.eval m l ∈ bytes (spellChar (.ofNat v)) := e ▸ List.mem_map_of_mem ha
    simp only [bytes, List.mem_map] at this
    obtain ⟨b, -, e⟩ := this
    have := b.toNat_lt; omega
  have big : 128 ≤ v → spellChar (.ofNat v) = [.ofNat v] := fun h => by
    refine spell_plain (by omega) ?_ ?_ <;>
    · intro e; rw [e] at t; revert t; simp only [Char.reduceToNat]; omega
  have he := enc_ofNat hc
  refine wp_ite (fun h1 => wp_ite (fun h2 => ?_) fun h2 => wp_ite (fun h3 => ?_) fun h3 => wp_ite (fun h4 => ?_) fun h4 =>
      wp_ite (fun h5 => ?_) fun h5 => ?_)
    fun h1 => wp_ite (fun h2 => ?_) fun h2 => wp_ite (fun h3 => ?_) fun h3 => ?_
  all_goals
    simp only [Cnd.holds, oneOf_holds, Exp.eval, hv, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    try simp only [Cnd.holds, Exp.eval, hv] at h3
    try simp only [Cnd.holds, Exp.eval, hv] at h4
    try simp only [Cnd.holds, Exp.eval, hv] at h5
    refine go (by simp) ?_ (by
      intro e he m' l' o
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Exp.eval, o 45 (by decide)])
    simp only [List.map_cons, List.map_nil, Exp.eval, hv]
  · rcases h2 with rfl | rfl <;> decide
  · subst h3; decide
  · subst h4; decide
  · have : ∀ v < 32, v ≠ 10 → v ≠ 13 → [92, 117, 48, 48, (48 + v / 2 ^ 4) % 2 ^ 64,
        ((48 + v % 2 ^ 4) % 2 ^ 64 + 39 * ((v % 2 ^ 4 + 6) % 2 ^ 64 / 2 ^ 4) % 2 ^ 64) % 2 ^ 64] = bytes (spellChar (.ofNat v)) := by
      decide +kernel
    exact this v h5 h3 h4
  · rw [spell_plain (by omega) (fun e => h2 (.inl (by rw [← t, e]; rfl))) (fun e => h2 (.inr (by rw [← t, e]; rfl))),
      bytes_ascii (by omega), t]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)] at he
    rw [big (by omega), bytes, he]; simp; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at he
    rw [big (by omega), bytes, he]; simp; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at he
    rw [big (by omega), bytes, he]; simp; omega

def AnyHex (h : Nat) : Prop := (48 ≤ h ∧ h < 58 ∨ 97 ≤ h ∧ h < 103) ∨ 65 ≤ h ∧ h < 71

theorem hexDigit_ofNat : ∀ h < 128, (h % 16 + 9 * (h / 64) < 16 ∧ hexDigit (Char.ofNat h).toLower = some (h % 16 + 9 * (h / 64))) ∨
    ¬((48 ≤ h ∧ h < 58 ∨ 97 ≤ h ∧ h < 103) ∨ 65 ≤ h ∧ h < 71) := by decide +kernel

theorem codeUnit_ok {r : Nat} (hr : 42 ≤ r ∧ r < 50) (hp : l 40 + 6 < 2 ^ 32) :
    Ends Pr k (codeUnit r) (fun m' l' => m' = m ∧ ∃ a b c d v, hex4 a b c d = some v ∧ v < 65536 ∧ Has m (l 40) ['\\', 'u', a, b, c, d] ∧
      (bytes ['\\', 'u', a, b, c, d]).length = 6 ∧ l' = set (set l r v) 40 (l 40 + 6)) m l := by
  have hb : ∀ i, rd m .tx i < 256 := byte_lt m
  have ev : ∀ n ≤ 6, (next n).eval m l = rd m .tx (l 40 + n) := fun n hn => by
    simp only [next, IN, P, Exp.eval]; congr 1; omega
  have hx : ∀ n ≤ 6, (anyHex n).holds m l → AnyHex (rd m .tx (l 40 + n)) := fun n hn h => by
    have := hb (l 40 + n)
    simp only [anyHex, isHex, among, Cnd.holds, Exp.eval, ev n hn] at h
    simp only [AnyHex]; omega
  refine wp_seq (wp_need fun ⟨h0, h1, h2, h3, h4, h5⟩ => ?_)
  have h0 : rd m .tx (l 40) = 92 := h0
  have h1 : rd m .tx (l 40 + 1) = 117 := by simpa only [Cnd.holds, Exp.eval, ev 1 (by decide)] using h1
  have key : ∀ n ≤ 6, (anyHex n).holds m l → ∃ c : Char, c.toNat = rd m .tx (l 40 + n) ∧ c.toNat < 128 ∧ (hexAt n).eval m l < 16 ∧
      hexDigit c.toLower = some ((hexAt n).eval m l) := fun n hn h => by
    have h := hx n hn h
    simp only [hexAt, Exp.eval, ev n hn]
    generalize rd m .tx (l 40 + n) = b at h
    have b1 : b < 128 := by simp only [AnyHex] at h; omega
    rcases hexDigit_ofNat b b1 with ⟨a1, a2⟩ | a
    · refine ⟨.ofNat b, ofNat_toNat (.inl (by omega)), by rw [ofNat_toNat (.inl (by omega))]; exact b1, ?_⟩
      rw [show (b % 2 ^ 4 + 9 * (b / 2 ^ 6) % 2 ^ 64) % 2 ^ 64 = b % 16 + 9 * (b / 64) by omega]
      exact ⟨a1, a2⟩
    · exact absurd h a
  obtain ⟨c2, a2, b2, d2, e2⟩ := key 2 (by decide) h2
  obtain ⟨c3, a3, b3, d3, e3⟩ := key 3 (by decide) h3
  obtain ⟨c4, a4, b4, d4, e4⟩ := key 4 (by decide) h4
  obtain ⟨c5, a5, b5, d5, e5⟩ := key 5 (by decide) h5
  have e : bytes ['\\', 'u', c2, c3, c4, c5] = [92, 117, c2.toNat, c3.toNat, c4.toNat, c5.toNat] :=
    bytes_map (by simp only [List.forall_mem_cons]; exact ⟨by decide, by decide, b2, b3, b4, b5, by simp⟩)
  refine wp_seq (wp_set (skip_ok (by rw [set_ne (by omega)]; exact hp) ⟨rfl, c2, c3, c4, c5, _, ?_, ?_, ?_, by rw [e]; rfl, by rw [set_ne (by omega)]⟩))
  · simp only [hex4, List.foldlM, e2, e3, e4, e5, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Exp.eval,
      Option.some.injEq]
    generalize (hexAt 2).eval m l = x2 at *
    generalize (hexAt 3).eval m l = x3 at *
    generalize (hexAt 4).eval m l = x4 at *
    generalize (hexAt 5).eval m l = x5 at *
    omega
  · simp only [Exp.eval]
    generalize (hexAt 2).eval m l = x2 at *
    generalize (hexAt 3).eval m l = x3 at *
    generalize (hexAt 4).eval m l = x4 at *
    generalize (hexAt 5).eval m l = x5 at *
    omega
  · rw [Has, e]; exact ⟨h0, h1, a2.symm, a3.symm, a4.symm, a5.symm, trivial⟩

def Item (d : Nat) (m : Mem) (l : Loc) (m' : Mem) (l' : Loc) : Prop :=
  ∃ s c, Short.Chars s [c] ∧ Step d 18 m l m' l' s (bytes (spellChar c))

theorem shortEscape_ok (hr : Room 18 l) (h92 : rd m .tx (l 40) = 92) : ∀ {t}, (∀ x ∈ t, x.1 < 128 ∧ x.2 < 128 ∧ escape (.ofNat x.1) = some (.ofNat x.2)) →
    Ends Pr k (shortEscape t) (Item d m l) m l := by
  intro t
  induction t with
  | nil => exact fun _ => wp_refuse trivial
  | cons x t ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h x (by simp)
    have r := hr.pos
    refine wp_ite (fun g => wp_seq (wp_set (wp_seq (skip_ok (by rw [set_ne (by decide)]; omega) ?_)))) fun _ => ih fun y hy => h y (by simp [hy])
    have g : rd m .tx (l 40 + 1) = x.1 := by
      have : (l 40 + 1) % 2 ^ 64 = l 40 + 1 := by omega
      simpa only [Cnd.holds, next, IN, P, Exp.eval, this] using g
    have e : bytes ['\\', .ofNat x.1] = [92, x.1] := by
      have t := ofNat_toNat (v := x.1) (.inl (by omega))
      rw [bytes_map (by simp [t, h1])]; simp [t]
    refine spellOut_ok (v := x.2) (cs := ['\\', .ofNat x.1]) (ws := []) (n := 2) (Step.read (by rw [Has, e]; exact ⟨h92, g, trivial⟩) ?_ (by rw [e]; exact Nat.le_refl 2) ?_ ?_)
      (hr.mono (by omega)) (by rw [set_ne (by decide), set_same]; rfl) (.inl (by omega))
      fun m' l' S => ⟨_, _, .short h3 .nil, by simpa using S.mono (by omega)⟩
    · rw [set_same, set_ne (by decide), e]; rfl
    · rw [set_ne (by decide), set_ne (by decide)]
    · intro y hy; rw [set_ne (by omega), set_ne (by omega)]

theorem item_ok (hr : Room 18 l) (hq : rd m .tx (l 40) ≠ 34) : Ends Pr k item (Item d m l) m l := by
  have r := hr.pos
  refine wp_ite (fun ⟨h1, _⟩ => ?_) fun _ => ?_
  · have h1 : rd m .tx (l 40) = 92 := h1
    refine wp_ite (fun _ => ?_) fun _ => shortEscape_ok hr h1 (by decide)
    refine wp_seq (wp_mono (codeUnit_ok (r := 45) (by decide) (by omega)) ?_)
    rintro m _ ⟨rfl, a, b, c, d', v, hv, lv, T, len, rfl⟩
    generalize hl1 : set (set l 45 v) 40 (l 40 + 6) = l1
    have f40 : l1 40 = l 40 + 6 := by subst hl1; exact set_same
    have f45 : l1 45 = v := by subst hl1; rw [set_ne (by decide), set_same]
    have fr : ∀ y, y ≠ 40 → y ≠ 45 → l1 y = l y := fun y h1 h2 => by subst hl1; rw [set_ne h1, set_ne h2]
    have S1 : Step d 6 m l m l1 ['\\', 'u', a, b, c, d'] [] :=
      Step.read T (by rw [f40, len]) (by omega) (fr _ (by decide) (by decide)) fun y hy => fr y (by omega) (by omega)
    refine wp_ite (fun h2 => ?_) fun h2 => ?_
    · refine wp_seq (wp_need fun h3 => wp_seq (wp_mono (codeUnit_ok (r := 46) (by decide) (by omega)) ?_))
      have g3 : v < 0xDC00 := by simpa only [Cnd.holds, Exp.eval, f45] using h3
      have g2 : (v + 2 ^ 64 - 0xD800) % 2 ^ 64 < 0x800 := by simpa only [among, Cnd.holds, Exp.eval, f45] using h2
      rintro m _ ⟨rfl, a', b', c', e', w, hw, lw, T', len', rfl⟩
      generalize hl2 : set (set l1 46 w) 40 (l1 40 + 6) = l2
      have g40 : l2 40 = l1 40 + 6 := by subst hl2; exact set_same
      have g46 : l2 46 = w := by subst hl2; rw [set_ne (by decide), set_same]
      have gr : ∀ y, y ≠ 40 → y ≠ 46 → l2 y = l1 y := fun y h1 h2 => by subst hl2; rw [set_ne h1, set_ne h2]
      have S2 : Step d 6 m l1 m l2 ['\\', 'u', a', b', c', e'] [] :=
        Step.read T' (by rw [g40, len']) (by omega) (gr _ (by decide) (by decide)) fun y hy => gr y (by omega) (by omega)
      refine wp_seq (wp_need fun h4 => wp_seq (wp_set ?_))
      have g4 : (w + 2 ^ 64 - 0xDC00) % 2 ^ 64 < 0x400 := by simpa only [among, Cnd.holds, Exp.eval, g46] using h4
      obtain ⟨u, hu⟩ : ∃ u, u = 0x10000 + (v - 0xD800) * 0x400 + (w - 0xDC00) := ⟨_, rfl⟩
      have V : (Exp.add (.lit 0x10000) (.add (.shl 10 (.sub (.var 45) (.lit 0xD800))) (.sub (.var 46) (.lit 0xDC00)))).eval m l2 = u := by
        simp only [Exp.eval, g46, gr 45 (by decide) (by decide), f45]; omega
      rw [V]
      have P : Short.Chars (['\\', 'u', a, b, c, d'] ++ ['\\', 'u', a', b', c', e']) [.ofNat u] := by
        have := Short.Chars.pair (h := v - 0xD800) (l := w - 0xDC00) (hv.trans (congrArg some (by omega))) (by omega)
          (hw.trans (congrArg some (by omega))) (by omega) .nil
        rwa [← hu] at this
      exact spellOut_ok (n := 12) ((S1.trans S2 (Nat.le_refl d)).setL (x := 45) (v := u) (by omega)) (hr.mono (by omega)) set_same
        (.inr ⟨by omega, by omega⟩) fun m' l' S => ⟨_, _, P, by simpa using S⟩
    · have h2 : ¬(v + 2 ^ 64 - 0xD800) % 2 ^ 64 < 0x800 := by simpa only [among, Cnd.holds, Exp.eval, f45] using h2
      have vc : v.IsValidChar := by
        by_cases h : v < 0xd800
        · exact .inl h
        · exact .inr ⟨by omega, by omega⟩
      exact spellOut_ok S1 (hr.mono (by omega)) f45 vc fun m' l' S => ⟨_, _, .hex hv vc .nil, by simpa using S.mono (by omega)⟩
  · refine wp_seq (wp_set (wp_seq (wp_mono (character_ok (by rw [set_ne (by decide)]; omega) (by rw [set_ne (by decide)]; exact hq)) ?_)))
    rw [set_ne (show 40 ≠ 47 by decide)]
    rintro m l1 ⟨rfl, n, hn, ⟨c, T, len⟩, e1⟩
    have f40 : l1 40 = l 40 + n := by rw [e1, set_same]
    have f47 : l1 47 = l 40 := by rw [e1, set_ne (by decide), set_ne (by decide), set_same]; rfl
    have fr : ∀ y, y ≠ 40 → y ≠ 44 → y ≠ 47 → l1 y = l y := fun y a b c => by rw [e1, set_ne a, set_ne b, set_ne c]
    have S1 : Step d 6 m l m l1 (spellChar c) [] :=
      Step.read T (f40.trans (congrArg (l 40 + ·) len.symm)) (by omega) (fr _ (by decide) (by decide) (by decide)) fun y hy => fr y (by omega) (by omega) (by omega)
    refine wp_loop (fun m' l' => ∃ q us vs, bytes (spellChar c) = us ++ vs ∧ q = us.length ∧ q ≤ 6 ∧ l' 47 + vs.length = l' 40 ∧
      l' 40 = l 40 + n ∧ At (rd m .tx) (l' 47) vs ∧ Step d (6 + q) m l m' l' (spellChar c) us) ?_ ?_ ?_
    · exact ⟨0, [], _, rfl, rfl, by decide, by rw [f47, f40]; exact congrArg (l 40 + ·) len, f40, f47 ▸ T, S1⟩
    · rintro k' - m' l' ⟨q, us, vs, a1, rfl, a2, a3, a4, a5, S⟩ h
      have h : l' 47 < l' 40 := h
      have a6 := congrArg List.length a1
      rw [len, List.length_append] at a6
      match vs, a5 with
      | [], _ => simp at a3; omega
      | v :: vs, ⟨a7, a8⟩ =>
        simp only [List.length_cons] at a3 a6
        have ev : (IN (.var 47)).eval m' l' = v := by rw [← a7, ← S.text_eq]; rfl
        refine wp_seq (wp_push S (hr.mono (by omega)) (by rw [ev, ← a7]; have := byte_lt m (l' 47); omega) fun m2 l2 S2 o => wp_set ?_)
        rw [ev] at S2
        have e7 : (Exp.add (.var 47) (.lit 1)).eval m2 l2 = l' 47 + 1 := by simp only [Exp.eval, o 47 (by decide)]; omega
        rw [e7]
        refine ⟨us.length + 1, us ++ [v], vs, by simp [a1], by simp, by omega, ?_, ?_, ?_, S2.setL (by omega)⟩
        · rw [set_same, set_ne (by decide), o 40 (by decide)]; omega
        · rw [set_ne (by decide), o 40 (by decide)]; exact a4
        · rw [set_same]; exact a8
    · rintro m' l' ⟨q, us, vs, a1, rfl, a2, a3, a4, a5, S⟩ h
      have h : ¬l' 47 < l' 40 := h
      obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [List.append_nil] at a1
      exact ⟨_, c, by simpa [spell] using spell_chars [c], a1 ▸ S.mono (by omega)⟩

theorem text_ok (hd : 50 ≤ d) : Reads Pr d Tm.text.size (text d) (Value .text) := by
  intro k m l hr
  simp only [Tm.size] at hr ⊢
  have hh : high = 2 ^ 31 := rfl
  have q1 : (bytes ['"']).length = 1 := bytes_one (by decide)
  have hr' := hr; obtain ⟨r1, r2, r3⟩ := hr'
  refine wp_seq (wp_lit (Step.refl d m l) (hr.mono (by omega)) fun l1 e1 S1 => ?_)
  rw [q1] at S1
  have o1 : l1 41 = l 41 := by simpa using S1.top
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  generalize e2 : set (set l1 d _) 41 _ = l2
  have f1 : l2 40 = l1 40 := by subst e2; rw [set_ne (by omega), set_ne (by omega)]
  have f2 : l2 41 = l1 41 + 1 := by subst e2; rw [set_same]; simp only [O, Exp.eval, set_ne (show 41 ≠ d by omega)]; omega
  have f3 : l2 d = l 41 := by subst e2; rw [set_ne (by omega), set_same]; exact o1
  have S2 : Step d 1 m l m l2 (['"'] ++ []) (rd m .dg (l 41) :: []) := by
    refine ⟨by simpa using S1.text, by rw [f1]; simpa using S1.pos, ⟨rfl, trivial⟩, ?_, ?_, fun _ _ _ => rfl, ?_⟩
    · rw [f2, o1]; rfl
    · have := S1.size; rw [f1, f2, o1]; omega
    · intro y hy; subst e2
      rw [set_ne (by omega), set_ne (by omega)]; exact S1.loc y hy
  clear e2
  refine wp_loop (fun m' l' => ∃ s ds, Short.Chars s ds ∧ l' d = l 41 ∧
    Step d 18 m l m' l' (['"'] ++ s) (rd m .dg (l 41) :: bytes (spell ds))) ⟨[], [], .nil, f3, S2.mono (by omega)⟩ ?_ ?_
  · rintro k' - m' l' ⟨s, ds, i1, i2, S⟩ ⟨h1, h2, h3⟩
    have h1 : rd m' .tx (l' 40) ≠ 34 := h1
    have h2 : l' 40 < high := h2
    have h3 : l' 41 < high := h3
    refine wp_mono (item_ok (d := d + 1) (by constructor <;> omega) h1) ?_
    rintro m2 l2 ⟨s1, c, T, S3⟩
    have e : bytes (spell (ds ++ [c])) = bytes (spell ds) ++ bytes (spellChar c) := by simp [spell, bytes_append]
    have t := S.trans S3 (by omega)
    refine ⟨s ++ s1, ds ++ [c], i1.append T, (S3.loc d (.inr ⟨hd, by omega⟩)).trans i2, ?_⟩
    refine ⟨by simpa using t.text, by simpa using t.pos, by rw [e]; simpa using t.out, by rw [e]; simpa using t.top, ?_, t.mem, t.loc⟩
    have := S3.size; omega
  · rintro m' l' ⟨s, ds, i1, i2, S⟩ -
    refine wp_seq (wp_lit S (hr.mono (by omega)) fun l3 e3 S3 => wp_store ?_)
    rw [q1] at S3
    have g : l3 d = l 41 := by rw [e3, set_ne (by omega), i2]
    have t := S3.top
    have z := S3.size
    simp only [List.length_cons] at t
    have v : (Exp.sub O (.add (.var d) (.lit 1))).eval m' l3 = (bytes (spell ds)).length := by
      simp only [Exp.eval, O, g]; omega
    rw [v, show (Exp.var d).eval m' l3 = l 41 from g]
    exact ⟨_, _, ⟨_, ⟨.str i1, by simp [chars_flat i1]⟩, .text⟩, (S3.patch (by omega) (by omega)).mono (by omega)⟩

def _root_.Soulgem.R.Stmt.sets (a b : Nat) : Stmt → Bool := R.Stmt.all fun
  | .set x _ => a ≤ x && x < b
  | .call x f _ => a ≤ x && x < b && (f = .readgap || f = .readpass)
  | .store .. => false
  | _ => true

theorem sets_ok [Procs Pr] {a b : Nat} {s : Stmt} {k m l} (h : s.sets a b) :
    Ends Pr k s (fun m' l' => m' = m ∧ ∀ y, y < a ∨ b ≤ y → l' y = l y) m l := by
  induction k using Nat.strongRecOn generalizing a b s m l with | _ n IH =>
  refine wp_all (J := fun m' l' => m' = m ∧ ∀ y, y < a ∨ b ≤ y → l' y = l y) (fun h j => ?_) (fun h _ => (Bool.false_ne_true h).elim)
    (fun k hk x f as m l _ h j => wp_call fun k' hk' => ?_) (fun _ _ => trivial) h ⟨rfl, fun _ _ => rfl⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨j.1, fun y hy => (set_ne (by omega)).trans (j.2 y hy)⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have body : (Pr f).sets 0 100 := by
    rcases h.2 with rfl | rfl
    · rw [Procs.gap (Pr := Pr)]; decide
    · rw [Procs.pass (Pr := Pr)]; decide
  exact wp_mono (IH k' (by omega) body) fun _ _ ⟨h1, _⟩ => ⟨h1.trans j.1, fun y hy => (set_ne (by omega)).trans (j.2 y hy)⟩

theorem mark_only (d n : Nat) : ∀ i ks, i + ks.length ≤ n → (mark d i ks).sets (d + 1) (at1 d n)
  | _, [], _ => rfl
  | i, k :: ks, h => by
    simp only [List.length_cons] at h
    simp only [mark, Stmt.sets, R.Stmt.all, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by simp only [at1]; omega, mark_only d n (i + 1) ks (by omega)⟩

theorem clear_only {d n : Nat} : ∀ {is : List Nat}, (∀ i ∈ is, i < n) → (clear d is).sets (d + 1) (at1 d n)
  | [], _ => rfl
  | i :: is, h => by
    have := h i (by simp)
    simp only [clear, Stmt.sets, R.Stmt.all, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by simp only [at1]; omega, clear_only fun i hi => h i (by simp [hi])⟩

theorem scan_only (d : Nat) (ks : List (List Char)) : (scan d ks).sets (d + 1) (at1 d ks.length) := by
  have h := clear_only (d := d) (n := ks.length) (is := List.range ks.length) (by simp)
  have g := mark_only d ks.length 0 ks (by omega)
  unfold Stmt.sets at h g
  simp only [scan, blanks, Stmt.sets, R.Stmt.all, Bool.or_false, h, g, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_and, and_true, true_or, or_true]
  simp only [at1]; omega

def MemText (cs : List Char) (kv : String × Json) : Prop :=
  ∃ k w w' v w'', cs = quoted k ++ w ++ [':'] ++ w' ++ v ++ w'' ∧ Short.Chars k k ∧ kv.1 = .ofList k ∧ Flat v kv.2 ∧
    Blank w ∧ Blank w' ∧ Blank w''

theorem quoted_length (k : List Char) : (bytes (quoted k)).length = (bytes k).length + 2 := by
  rw [show quoted k = ['"'] ++ (k ++ ['"']) by simp [quoted]]
  simp only [bytes_append, List.length_append, bytes_one (show '"'.toNat < 128 by decide)]; omega

theorem quoted_flat {k : List Char} (h : Short.Chars k k) : '\n' ∉ quoted k := by simp [quoted, chars_flat h]

def Got (d : Nat) (f : Nat → Nat) (N : Nat) (l : Loc) (i : Nat) (kvs : List (String × Json)) : Prop :=
  ∀ q (h : q < kvs.length), ∃ cs, MemText cs kvs[q] ∧ At f (l (at1 d (i + q))) (bytes cs) ∧
    l (at2 d (i + q)) = l (at1 d (i + q)) + (bytes cs).length ∧ l (at2 d (i + q)) ≤ high + N

theorem memb_ok [Procs Pr] {d d' i : Nat} {k : List Char} {t : Tm} {st : Stmt} (hd : 50 ≤ d) (hi : at2 d i < d') (hk : Short.Chars k k)
    (h : Reads Pr d' t.size st (Value t)) {kk m l} (hB : l d = l 40) (hr : Room ((bytes k).length + 3 + t.size) l) :
    Ends Pr kk (memb d i k st) (fun m' l' => ∃ ws j cs, Enc (src m) t ws j ∧ MemText cs (.ofList k, j) ∧
      At (rd m .tx) (l (at1 d i)) (bytes cs) ∧ l' (at2 d i) = l (at1 d i) + (bytes cs).length ∧
      l' (at2 d i) ≤ high + ((bytes k).length + 3 + t.size) ∧
      Step d ((bytes k).length + 3 + t.size) m l m' l' [] ws ∧ ∀ y, d ≤ y → y < d' → y ≠ at2 d i → l' y = l y) m l := by
  simp only [memb, at1, at2] at *
  refine wp_seq (wp_set (wp_seq (wp_need fun h1 => ?_)))
  generalize hl0 : R.set l 40 _ = l0 at h1 ⊢
  have e40 : l0 40 = l (d + 3 + 2 * i) := by subst hl0; exact set_same
  have ne : ∀ y, y ≠ 40 → l0 y = l y := fun y hy => by subst hl0; exact set_ne hy
  have h1 : l0 40 < high := h1
  have hh : high = 2 ^ 31 := rfl
  obtain ⟨r1, r2, r3⟩ := hr
  have hr : Room ((bytes k).length + 3 + t.size) l0 := ⟨by omega, by rw [ne 41 (by decide)]; exact r2, r3⟩
  have q2 := quoted_length k
  have q3 : (bytes [':']).length = 1 := bytes_one (by decide)
  refine wp_seq (wp_lit (Step.refl d' m l0) (hr.mono (by omega)) fun l1 _ S1 => wp_seq ?_)
  refine skips_gap S1 fun l1 w1 b1 _ S1 => ?_
  refine wp_seq (wp_lit S1 (hr.mono (by omega)) fun l1 _ S1 => wp_seq ?_)
  refine skips_gap S1 fun l1 w2 b2 _ S1 => ?_
  have S1 := S1.mono (n' := (bytes k).length + 3) (by omega)
  refine wp_seq (h.part S1 (Nat.le_refl _) hr fun m2 l2 cs ws V S _ => wp_seq ?_)
  refine skips_gap S fun l2 w3 b3 _ S => wp_seq (wp_set (wp_set ?_))
  obtain ⟨j, T, E⟩ := V
  simp only [List.nil_append] at S
  have g : ∀ y, 50 ≤ y → y < d' → l2 y = l y := fun y a b => (S.loc y (.inr ⟨a, b⟩)).trans (ne y (by omega))
  have p := S.pos
  have z := S.size
  have q1 : (P.eval m2 l2) = l2 40 := rfl
  have q2 : (Exp.var d).eval m2 (R.set l2 (d + 4 + 2 * i) (l2 40)) = l 40 := by
    simp only [Exp.eval]; rw [set_ne (by omega), g d (by omega) (by omega), hB]
  rw [q1, q2]
  refine ⟨ws, j, _, E, ⟨k, w1, w2, cs, w3, rfl, hk, rfl, T, b1, b2, b3⟩, e40 ▸ S.text, ?_, ?_, ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [set_ne (by omega), set_same, p, e40]
  · rw [set_ne (by omega), set_same]; omega
  · rw [set_same]; rfl
  · rw [← ne 41 (by decide)]; exact S.out
  · rw [set_ne (by decide), set_ne (by omega), S.top, ne 41 (by decide)]
  · rw [set_same, set_ne (by decide), set_ne (by omega), ← ne 41 (by decide)]; omega
  · intro c a ha; exact S.mem c a (by rw [ne 41 (by decide)]; exact ha)
  · intro y hy
    rw [set_ne (by omega), set_ne (by omega), S.loc y (by omega), ne y (by omega)]
  · intro y a b c
    rw [set_ne (by omega), set_ne (by omega), g y (by omega) b]

theorem pick_ok {d : Nat} {is : List Nat} (h : ∀ i ∈ is, l 40 = l (at1 d i) → Q m (set l 40 (l (at2 d i)))) :
    Ends Pr k (pick d is) Q m l := by
  induction is with
  | nil => exact wp_refuse trivial
  | cons i is ih =>
    exact wp_ite (fun g => wp_set (h i (by simp) g)) fun _ => ih fun i hi => h i (by simp [hi])

theorem MemText.last {cs kv} (h : MemText cs kv) : Short.Members (cs ++ ['}']) [kv] ∧ '\n' ∉ cs ++ ['}'] := by
  obtain ⟨k, v⟩ := kv
  obtain ⟨k, w, w', s, w'', rfl, hk, rfl, T, b1, b2, b3⟩ := h
  refine ⟨?_, by simp [quoted_flat hk, T.2, b1.2, b2.2, b3.2]⟩
  simpa [quoted] using Short.Members.last hk b1.1 b2.1 T.1 b3.1

theorem MemText.more {cs w4 kv t kvs} (h : MemText cs kv) (b4 : Blank w4) (M : Short.Members t kvs ∧ '\n' ∉ t) :
    Short.Members (cs ++ [','] ++ w4 ++ t) (kv :: kvs) ∧ '\n' ∉ cs ++ [','] ++ w4 ++ t := by
  obtain ⟨k, v⟩ := kv
  obtain ⟨k, w, w', s, w'', rfl, hk, rfl, T, b1, b2, b3⟩ := h
  refine ⟨?_, by simp [quoted_flat hk, T.2, M.2, b1.2, b2.2, b3.2, b4.2]⟩
  simpa [quoted] using Short.Members.more hk b1.1 b2.1 T.1 b3.1 b4.1 M.1

def nth (kvs : List (String × Json)) (i : Nat) : String × Json := kvs.getD i ("", .null)

theorem tile_ok [Procs Pr] {d n N B : Nat} {kvs : List (String × Json)} (hd : 50 ≤ d) (hn : kvs.length = n) (h1 : 1 ≤ n) (h2 : n < 2 ^ 32)
    (hN : high + N + 1 ≤ B) (hB : B < 2 ^ 32)
    (G : Got d (rd m .tx) N l 0 kvs) (hp : l 40 ≤ B) : Ends Pr k (tile d n) (fun m' l' => m' = m ∧
      (∀ y, y ≠ 40 → y ≠ d + 2 → l' y = l y) ∧ l' 40 ≤ B ∧ ∃ (s : List Char) (is : List Nat),
        (Short.Members s (is.map (nth kvs)) ∧ '\n' ∉ s) ∧ Has m (l 40) s ∧ l' 40 = l 40 + (bytes s).length ∧ is.length = n ∧
        (∀ i ∈ is, i < n) ∧ is.Nodup) m l := by
  have hh : high = 2 ^ 31 := rfl
  have one : ∀ c : Char, c.toNat < 128 → (bytes [c]).length = 1 := fun c => bytes_one
  have ne1 : ∀ i, at1 d i ≠ 40 ∧ at1 d i ≠ d + 2 := fun i => by simp only [at1]; omega
  have ne2 : ∀ i, at2 d i ≠ 40 ∧ at2 d i ≠ d + 2 := fun i => by simp only [at2]; omega
  have go : ∀ {c : Char} {s : Stmt} {Q k l'}, (∀ y, y ≠ 40 → y ≠ d + 2 → l' y = l y) → c.toNat < 128 →
      (∀ k, ∀ i < n, ∀ cs, MemText cs (nth kvs i) → l' 40 = l (at1 d i) → Has m (l' 40) (cs ++ [c]) →
        l' 40 + (bytes cs).length + 1 ≤ B → Ends Pr k s Q m (set l' 40 (l' 40 + (bytes cs).length + 1))) →
      Ends Pr k (pick d (List.range n) ;; lit [c] ;; s) Q m l' := by
    intro c s Q k l' o hc h
    refine wp_seq (pick_ok fun i hi e => wp_seq ?_)
    have hi := List.mem_range.mp hi
    obtain ⟨cs, T, a, b, z⟩ := G i (by omega)
    rw [Nat.zero_add] at a b z
    rw [o _ (ne1 i).1 (ne1 i).2] at e
    rw [o _ (ne2 i).1 (ne2 i).2]
    rw [b, ← e] at z ⊢
    refine lit_ok (by rw [set_same, one c hc]; omega) fun ht => ?_
    rw [set_same] at ht
    have e2 : set (set l' 40 (l' 40 + (bytes cs).length)) 40 (set l' 40 (l' 40 + (bytes cs).length) 40 + (bytes [c]).length) =
        set l' 40 (l' 40 + (bytes cs).length + 1) := by
      funext y; simp only [R.set, one c hc, ite_true]; split <;> rfl
    rw [e2]
    exact h _ i hi cs (by simpa [nth, List.getD, List.getElem?_eq_getElem (show i < kvs.length by omega)] using T) e
      (has_append.mpr ⟨e ▸ a, ht⟩) (by omega)
  refine wp_seq (wp_set (wp_seq ?_))
  refine wp_loop (fun m' l' => m' = m ∧ (∀ y, y ≠ 40 → y ≠ d + 2 → l' y = l y) ∧ l' 40 ≤ B ∧ ∃ (s : List Char) (is : List Nat),
    (∀ t vs, Short.Members t vs ∧ '\n' ∉ t → Short.Members (s ++ t) (is.map (nth kvs) ++ vs) ∧ '\n' ∉ s ++ t) ∧ Has m (l 40) s ∧
    l' 40 = l 40 + (bytes s).length ∧ is.length + l' (d + 2) = n ∧ 1 ≤ l' (d + 2) ∧ (∀ i ∈ is, i < n ∧ l (at1 d i) < l' 40) ∧ is.Nodup) ?_ ?_ ?_
  · refine ⟨rfl, fun y a b => set_ne b, by rw [set_ne (by omega)]; exact hp, [], [], fun _ _ h => h, trivial, ?_, ?_, ?_, by simp, by simp⟩
    · rw [set_ne (by omega)]; rfl
    · rw [set_same]; simp [Exp.eval]
    · rw [set_same]; exact h1
  · rintro k' - m l' ⟨rfl, o, z, s, is, M, H, p, len, c1, inc, nd⟩ hc
    have hc : 1 < l' (d + 2) := hc
    refine go o (by decide) fun _ i hi cs T e H' z' => wp_seq (skips_gap (Step.refl d m _) fun l2 w b4 g2 S2 => wp_set ?_)
    have b1 : (bytes (cs ++ [','])).length = (bytes cs).length + 1 := by
      rw [bytes_append, List.length_append, one _ (by decide)]
    have e2 : l2 40 = l' 40 + (bytes (cs ++ [','] ++ w)).length := by
      rw [S2.pos, set_same, bytes_append (cs ++ [',']), List.length_append, b1]; simp; omega
    have t2 := S2.text
    rw [set_same] at t2
    have z2 := S2.size.1
    rw [set_same] at z2
    have e3 : l2 (d + 2) = l' (d + 2) := (g2 _ (by omega)).trans (set_ne (by omega))
    have ev : (Exp.sub (.var (d + 2)) (.lit 1)).eval m l2 = l' (d + 2) - 1 := by simp only [Exp.eval, e3]; omega
    rw [ev]
    have big : l' 40 < l2 40 := by rw [e2, bytes_append, List.length_append, b1]; omega
    have f40 : set l2 (d + 2) (l' (d + 2) - 1) 40 = l2 40 := set_ne (by omega)
    refine ⟨rfl, fun y a b => (set_ne b).trans ((g2 y a).trans ((set_ne a).trans (o y a b))), by rw [f40]; clear hh G; generalize high = H at *; omega,
      s ++ (cs ++ [','] ++ w), is ++ [i], fun t vs h => ?_, has_append.mpr ⟨H, ?_⟩, ?_, ?_, ?_, fun j hj => ?_, ?_⟩
    · simpa using M _ _ (T.more b4 h)
    · rw [← p]; exact has_append.mpr ⟨H', by rw [b1]; simpa [Nat.add_assoc] using t2⟩
    · rw [f40, e2, p, bytes_append s, List.length_append]; omega
    · rw [set_same, List.length_append, List.length_singleton]; omega
    · rw [set_same]; omega
    · rw [f40]
      rcases List.mem_append.mp hj with hj | hj
      · have := inc j hj; exact ⟨this.1, by omega⟩
      · rw [List.mem_singleton.mp hj, ← e]; exact ⟨hi, big⟩
    · refine List.nodup_append.mpr ⟨nd, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      rintro rfl
      have := (inc a ha).2; omega
  · rintro m l' ⟨rfl, o, z, s, is, M, H, p, len, c1, inc, nd⟩ hc
    have hc : ¬ 1 < l' (d + 2) := hc
    refine go o (by decide) fun _ i hi cs T e H' z' => wp_skip ⟨rfl, fun y a b => (set_ne a).trans (o y a b), by rw [set_same]; exact z',
      s ++ (cs ++ ['}']), is ++ [i], by simpa using M _ _ T.last, has_append.mpr ⟨H, p ▸ H'⟩, ?_, ?_, fun j hj => ?_, ?_⟩
    · rw [set_same, p, bytes_append s, List.length_append, bytes_append cs, List.length_append, one _ (by decide)]; omega
    · rw [List.length_append, List.length_singleton]; omega
    · rcases List.mem_append.mp hj with hj | hj
      · exact (inc j hj).1
      · rw [List.mem_singleton.mp hj]; exact hi
    · refine List.nodup_append.mpr ⟨nd, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      rintro rfl
      have := (inc a ha).2; omega

theorem nodup_length : ∀ {n : Nat} {is : List Nat}, is.Nodup → (∀ i ∈ is, i < n) → is.length ≤ n
  | 0, [], _, _ => Nat.le_refl _
  | 0, i :: _, _, h => absurd (h i (by simp)) (Nat.not_lt_zero _)
  | n + 1, is, nd, h => by
    have := nodup_length (n := n) (nd.erase n) fun i hi => by
      have := (nd.mem_erase_iff).mp hi; have := h i this.2; omega
    have := List.length_erase (a := n) (l := is); split at this <;> omega

theorem perm_range : ∀ {n : Nat} {is : List Nat}, is.Nodup → (∀ i ∈ is, i < n) → is.length = n → is.Perm (List.range n)
  | 0, [], _, _, _ => .nil
  | n + 1, is, nd, h, e => by
    have hn : n ∈ is := by
      false_or_by_contra
      rename_i hn
      have := nodup_length nd fun i hi => (by have := h i hi; have : i ≠ n := (fun e => hn (e ▸ hi)); omega : i < n)
      omega
    have := perm_range (n := n) (nd.erase n) (fun i hi => by have := (nd.mem_erase_iff).mp hi; have := h i this.2; omega)
      (by rw [List.length_erase_of_mem hn]; omega)
    rw [List.range_succ]
    exact (List.perm_cons_erase hn).trans ((this.cons n).trans (List.perm_append_comm (l₁ := [n])))

theorem nth_range (kvs : List (String × Json)) : (List.range kvs.length).map (nth kvs) = kvs :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [nth, List.getD, List.getElem?_eq_getElem h2]

def AnyReads (Pr : Fn → Stmt) (q : Tm → Option Fn) (ms : Ms) : Prop := ∀ {d d' i k m l}, 50 ≤ d → at1 d (i + ms.keys.length) ≤ d' → l d = l 40 → Room ms.size l →
  Ends Pr k (ms.genAny q d d' i) (fun m' l' => ∃ ws kvs, EncM (src m) ms ws kvs ∧ kvs.length = ms.keys.length ∧
    Got d (rd m .tx) ms.size l' i kvs ∧ Step d ms.size m l m' l' [] ws ∧
    ∀ y, d ≤ y → y < d' → (∀ q, i ≤ q → y ≠ at2 d q) → l' y = l y) m l

theorem Ms.keys_pos : ∀ ms : Ms, 1 ≤ ms.keys.length
  | .last .. => Nat.le_refl 1
  | .more .. => by simp [Ms.keys]

theorem Ms.keys_size : ∀ ms : Ms, ms.keys.length ≤ ms.size
  | .last .. => by simp [Ms.keys, Ms.size]; omega
  | .more _ _ ms => by have := ms.keys_size; simp only [Ms.keys, Ms.size, List.length_cons]; omega

theorem any_ok [Procs Pr] {q : Tm → Option Fn} {ms : Ms} (hd : 50 ≤ d) (h : AnyReads Pr q ms) : Reads Pr d (Tm.any ms).size ((Tm.any ms).gen q d) (Value (.any ms)) := by
  intro k m l hr
  simp only [Tm.size] at hr ⊢
  have b1 : ∀ c : Char, c.toNat < 128 → (bytes [c]).length = 1 := fun c => bytes_one
  refine wp_seq (wp_set (wp_seq (wp_mono (sets_ok (scan_only d ms.keys)) ?_)))
  rintro m l2 ⟨rfl, o2⟩
  have hd1 : d + 1 ≤ at1 d ms.keys.length := by simp only [at1]; omega
  have o : ∀ y, y < d ∨ at1 d ms.keys.length ≤ y → l2 y = l y := fun y hy => (o2 y (by omega)).trans (set_ne (by omega))
  have e40 := o 40 (by omega)
  have e41 := o 41 (by omega)
  have hB : l2 d = l2 40 := by rw [e40]; exact (o2 d (by omega)).trans set_same
  have hr2 : Room (ms.size + 2) l2 := ⟨by rw [e40]; exact hr.pos, by rw [e41]; exact hr.out, hr.top⟩
  refine wp_seq (wp_mono (h hd (by simp) hB (hr2.mono (by omega))) ?_)
  rintro m3 l3 ⟨ws, kvs, E, len, G, S, -⟩
  refine wp_seq (wp_lit S (hr2.mono (by rw [b1 _ (by decide)]; omega)) fun l4 e4 S4 => wp_seq ?_)
  rw [b1 _ (by decide)] at S4 e4
  refine skips_gap S4 fun l5 w b0 g4 S4 => ?_
  simp only [List.nil_append] at S4
  have e5 : l5 40 = l 40 + (bytes (['{'] ++ w)).length := by rw [S4.pos, e40]
  have G4 : Got d (rd m3 .tx) ms.size l5 0 kvs := fun q h => by
    obtain ⟨cs, h1, h2, h3, h5⟩ := G q h
    have a1 : at1 d (0 + q) ≠ 40 := by simp only [at1]; omega
    have a2 : at2 d (0 + q) ≠ 40 := by simp only [at2]; omega
    rw [S.text_eq, g4 _ a1, g4 _ a2, e4, set_ne a1, set_ne a2]
    exact ⟨cs, h1, h2, h3, h5⟩
  have top := hr.top
  refine wp_mono (tile_ok (B := max (l5 40) (high + ms.size + 1)) hd len ms.keys_pos (by have := ms.keys_size; omega) (by omega)
    (by have := S4.size.1; have := hr.pos; omega) G4 (by omega)) ?_
  rintro _ l6 ⟨rfl, o5, b, s, is, M, H, p, ln, inc, nd⟩
  rw [e5] at H p
  have pm : (is.map (nth kvs)).Perm kvs := by
    have := (perm_range nd inc ln).map (nth kvs)
    rwa [← len, nth_range] at this
  have t1 : Has m (l 40) (['{'] ++ w ++ s) := has_append.mpr ⟨e40 ▸ S4.text, by rwa [Has, S.text_eq] at H⟩
  refine ⟨['{'] ++ w ++ s, ws, ⟨_, ⟨by simpa using M.1.obj b0.1, by simp [M.2, b0.2]⟩, .any E pm⟩, t1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p, bytes_append (['{'] ++ w), List.length_append, Nat.add_assoc]
  · have := S4.out; rw [e41] at this; simpa using this
  · rw [o5 41 (by decide) (by omega), S4.top, e41]
  · have z := S4.size; rw [o5 41 (by decide) (by omega)]; rw [e41] at z; omega
  · intro c a ha; exact S.mem c a (by rw [e41]; exact ha)
  · intro y hy
    rw [o5 y (by omega) (by omega), S4.loc y hy, o y (by omega)]

theorem plain_chars {s : List Char} (h : plain s) : Short.Chars s s := by
  induction s with
  | nil => exact .nil
  | cons c s ih =>
    simp only [plain, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .plain h.1.1 (by simp [h.1.2]) (ih h.2)

theorem Fixed.text_json {c : Fixed} (h : c.ok) : Flat c.text c.json := by
  simp only [Fixed.ok, Bool.and_eq_true] at h
  match c with
  | .str s => exact ⟨.str (plain_chars h.2), by simp [Fixed.text, chars_flat (plain_chars h.2)]⟩
  | .bool true => exact ⟨.true, by decide⟩
  | .bool false => exact ⟨.false, by decide⟩

def MsText (ms : Ms) (o : List Char) (f : Src) (cs : List Char) (ws : List Nat) : Prop :=
  ∃ s kvs, cs = o ++ s ∧ (Short.Members s kvs ∧ '\n' ∉ s) ∧ EncM f ms ws kvs

theorem number_reads : Reads Pr d 11 number (Value .num) := by
  intro k m l hr
  refine wp_mono (number_ok (d := d) hr) ?_
  rintro m' l' ⟨_, _, ⟨v, rfl, rfl, hx⟩, S⟩
  exact ⟨_, [v], ⟨_, num_flat, .num hx⟩, S⟩

/-- The place of the number just read, in its place. -/
theorem order_ok {k : Kind} {v : Nat} (S : Step d 11 m l m' l' cs [v]) (hr : Room 11 l) (hx : v < 2 ^ 32) :
    Ends Pr n (order k) (fun m'' l'' => ∃ w, w < 2 ^ 32 ∧ k.Same (src m).cell v w ∧ Step d 11 m l m'' l'' cs [w]) m' l' := by
  have top := S.top
  have out := hr.out
  have cell : ∀ i, rd m' .rc (2 ^ 31 + i) = (src m).cell i := fun i => S.mem _ _ (.inl (by decide))
  have wrap : ∀ i, rd m' .rc (i % 2 ^ 64) = rd m' .rc i := fun i => by simp only [rd]; rw [Nat.mod_mod_of_dvd _ (by decide)]
  refine wp_ite (fun h => ?_) fun h => wp_skip ⟨v, hx, ?_, S⟩
  · have h : (src m).cell 0 = 2 := (cell 0).symm.trans h
    have at_ : ∀ l'', l'' 41 = l' 41 → (Exp.sub O (.lit 1)).eval m' l'' = l 41 := fun l'' h => by
      simp only [O, Exp.eval, h]; simp only [List.length_singleton] at top; omega
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need ?_)))))
    have hv : (Exp.load .dg (.sub O (.lit 1))).eval m' l' = v := by rw [Exp.eval, at_ _ rfl]; exact S.out.1
    rw [hv]
    generalize e : (Exp.load .rc _).eval m' _ = w
    have ew : (src m).cell (k.at_ 0 + v) = w := by
      rw [← cell, ← e]; simp only [Exp.eval, set_same]; rw [wrap, Nat.add_assoc]
    rintro ⟨h1, h2, h3, h4⟩
    simp only [Cnd.holds, Exp.eval, set_same, set_ne (show 42 ≠ 43 by decide), IDS] at h1 h2 h3 h4
    refine wp_store ⟨w, by omega, ?_, ?_⟩
    · rw [Kind.Same, ite_eq_left h]
      refine ⟨h1, h2, ew, ?_, ?_⟩
      · rw [← cell, ← h3, wrap, Nat.add_assoc]
      · cases k <;> simp [Kind.ctorIdx] at h4 ⊢ <;> omega
    · rw [at_ _ (by rw [set_ne (by decide), set_ne (by decide)])]
      simp only [Exp.eval, set_same]
      have S' := (S.setL (x := 42) (v := v) (.inl (by decide))).setL (x := 43) (v := w) (.inl (by decide))
      refine { S' with out := ⟨?_, trivial⟩, mem := fun c i hc => ?_ }
      · rw [rd_wr, ite_eq_left ⟨rfl, rfl⟩]; exact Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide))
      · rw [rd_wr, ite_eq_right]
        · exact S.mem c i hc
        · rintro ⟨rfl, e⟩
          simp only [ne_eq, not_true_eq_false, false_or] at hc; omega
  · rw [Kind.Same, ite_eq_right fun e : (src m).cell 0 = 2 => h ((cell 0).trans e)]

def Calls (Pr : Fn → Stmt) (q : Tm → Option Fn) : Prop :=
  ∀ {t : Tm} {f : Fn}, q t = some f → ∀ {d}, 50 ≤ d → Reads Pr d t.size (via f) (Value t)

theorem part_ok {t : Tm} {s : Stmt} {q : Tm → Option Fn} (hq : Calls Pr q) (hd : 50 ≤ d) (h : Reads Pr d t.size s (Value t)) :
    Reads Pr d t.size (part (q t) s) (Value t) := by
  cases e : q t with
  | none => exact h
  | some f => exact hq e hd

mutual

theorem Tm.reads [Procs Pr] {q : Tm → Option Fn} (hq : Calls Pr q) (t : Tm) (d : Nat) (hd : 50 ≤ d) (hok : t.ok) : Reads Pr d t.size (t.gen q d) (Value t) := by
  match t with
  | .num => exact number_reads
  | .ref k =>
    refine fun n m l hr => wp_seq (wp_mono (number_ok (d := d) hr) ?_)
    rintro m' l' ⟨_, _, ⟨v, rfl, rfl, hx⟩, S⟩
    refine wp_mono (order_ok S hr hx) ?_
    rintro m2 l2 ⟨w, hw, hs, S⟩
    exact ⟨_, [w], ⟨_, num_flat, .ref hw hs⟩, S⟩
  | .one cs =>
    intro k m l hr
    simp only [Tm.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    refine wp_mono (choice_ok (d := d) (all := cs) (i := 0) hr (by simpa using hok.2) (by simp) (by omega)) ?_
    rintro m' l' ⟨i, c, h, hc, S⟩
    exact ⟨_, _, ⟨_, Fixed.text_json hc, .one h⟩, S⟩
  | .str => exact string_ok
  | .text => exact text_ok hd
  | .list t =>
    exact fun k m l hr => wp_mono (list_ok skips_skip hd (part_ok hq (by omega) (Tm.reads hq t (d + 2) (by omega) hok)) k m l hr)
      fun _ _ ⟨_, _, ⟨_, _, T, e, E⟩, S⟩ => ⟨_, _, ⟨_, T, e ▸ .list E⟩, S⟩
  | .many t =>
    exact fun k m l hr => wp_mono (list_ok skips_gap hd (part_ok hq (by omega) (Tm.reads hq t (d + 2) (by omega) hok)) k m l hr)
      fun _ _ ⟨_, _, ⟨_, _, T, e, E⟩, S⟩ => ⟨_, _, ⟨_, T, e ▸ .many E⟩, S⟩
  | .obj ms =>
    intro k m l hr
    refine wp_mono (Ms.reads hq ms d hd ['{'] (bytes_one (by decide)) hok _ m l hr) ?_
    rintro m' l' ⟨cs, ws, ⟨s, kvs, rfl, h, h'⟩, S⟩
    exact ⟨_, _, ⟨_, ⟨by simpa using h.1.obj Short.blank_nil, by simp [h.2]⟩, .obj h'⟩, S⟩
  | .any ms => exact any_ok hd fun h1 h2 => Ms.readsAny hq ms hok h1 h2
  | .either c a b =>
    intro k m l hr
    simp only [Tm.ok, Bool.and_eq_true] at hok
    simp only [Tm.size] at hr ⊢
    simp only [Tm.gen]
    refine wp_ite (fun _ => wp_seq ?_) fun _ => wp_seq ?_
    · refine wp_push (Step.refl d m l) (hr.mono (by omega)) (show 1 < 2 ^ 32 by decide) fun m1 l1 S1 _ => ?_
      refine (part_ok hq hd (Tm.reads hq a d hd hok.1)).part S1 (Nat.le_refl d) (hr.mono (by omega)) fun m2 l2 cs ws V S _ => ?_
      obtain ⟨j, T, E⟩ := V
      exact ⟨_, _, ⟨j, T, .left E⟩, S.mono (by omega)⟩
    · refine wp_push (Step.refl d m l) (hr.mono (by omega)) (show 0 < 2 ^ 32 by decide) fun m1 l1 S1 _ => ?_
      refine (part_ok hq hd (Tm.reads hq b d hd hok.2)).part S1 (Nat.le_refl d) (hr.mono (by omega)) fun m2 l2 cs ws V S _ => ?_
      obtain ⟨j, T, E⟩ := V
      exact ⟨_, _, ⟨j, T, .right E⟩, S.mono (by omega)⟩

theorem Ms.reads [Procs Pr] {q : Tm → Option Fn} (hq : Calls Pr q) (ms : Ms) (d : Nat) (hd : 50 ≤ d) (o : List Char) (ho1 : (bytes o).length = 1)
    (hok : ms.ok) : Reads Pr d ms.size (ms.gen q d o) (MsText ms o) := by
  have hk : ∀ k, (bytes (o ++ key k)).length = (bytes k).length + 4 := by
    intro k
    have h1 : (bytes ['"']).length = 1 := bytes_one (by decide)
    have h2 : (bytes ['"', ':']).length = 2 := by decide
    rw [show o ++ key k = o ++ (['"'] ++ (k ++ ['"', ':'])) by simp [key]]
    simp only [bytes_append, List.length_append, ho1, h1, h2]; omega
  have h3 : (bytes ['}']).length = 1 := bytes_one (by decide)
  match ms with
  | .last k t =>
    intro kk m l hr
    simp only [Ms.ok, Bool.and_eq_true] at hok
    simp only [Ms.size] at hr ⊢
    simp only [Ms.gen]
    refine wp_seq (wp_lit (Step.refl d m l) (hr.mono (by rw [hk]; omega)) fun l1 _ S1 => ?_)
    rw [hk] at S1
    refine wp_seq ((part_ok hq hd (Tm.reads hq t d hd hok.2)).part S1 (Nat.le_refl d) (hr.mono (by omega)) fun m2 l2 cs ws V S2 _ => ?_)
    obtain ⟨j, T, E⟩ := V
    refine wp_lit S2 (hr.mono (by rw [h3]; omega)) fun l3 _ S3 => ?_
    rw [h3] at S3
    refine ⟨_, _, ⟨_, _, ?_, ⟨.last (w := []) (w' := []) (w'' := []) (plain_chars hok.1)
      (by simp [Short.Blank]) (by simp [Short.Blank]) T.1 (by simp [Short.Blank]), by simp [chars_flat (plain_chars hok.1), T.2]⟩,
      .last E⟩, S3.mono (by omega)⟩
    simp [key]
  | .more k t ms =>
    intro kk m l hr
    simp only [Ms.ok, Bool.and_eq_true] at hok
    simp only [Ms.size] at hr ⊢
    simp only [Ms.gen]
    refine wp_seq (wp_lit (Step.refl d m l) (hr.mono (by rw [hk]; omega)) fun l1 _ S1 => ?_)
    rw [hk] at S1
    refine wp_seq ((part_ok hq hd (Tm.reads hq t d hd hok.1.2)).part S1 (Nat.le_refl d) (hr.mono (by omega)) fun m2 l2 cs ws V S2 _ => ?_)
    obtain ⟨j, T, E⟩ := V
    refine (Ms.reads hq ms d hd [','] (bytes_one (by decide)) hok.2).part S2 (Nat.le_refl d) (hr.mono (by omega))
      fun m3 l3 cs3 ws3 V S3 _ => ?_
    obtain ⟨s, kvs, rfl, M, E'⟩ := V
    refine ⟨_, _, ⟨_, _, ?_, ⟨.more (w := []) (w' := []) (w'' := []) (w₃ := [])
      (plain_chars hok.1.1) (by simp [Short.Blank]) (by simp [Short.Blank]) T.1 (by simp [Short.Blank]) (by simp [Short.Blank]) M.1,
      by simp [chars_flat (plain_chars hok.1.1), T.2, M.2]⟩, .more E E'⟩, S3.mono (by omega)⟩
    simp [key]

theorem Ms.readsAny [Procs Pr] {q : Tm → Option Fn} (hq : Calls Pr q) (ms : Ms) (hok : ms.ok) : AnyReads Pr q ms := by
  match ms with
  | .last k t =>
    intro d d' i kk m l h1 h2 h3 hr
    simp only [Ms.ok, Bool.and_eq_true] at hok
    simp only [Ms.size, Ms.keys, List.length_singleton] at hr h2 ⊢
    refine wp_mono (memb_ok h1 (by simp only [at1, at2] at *; omega) (plain_chars hok.1)
      (part_ok hq (by simp only [at1] at h2; omega) (Tm.reads hq t d' (by simp only [at1] at h2; omega) hok.2)) h3 (hr.mono (by omega))) ?_
    rintro m' l' ⟨ws, j, cs, E, T, a, b, c, S, o⟩
    refine ⟨ws, _, .last E, rfl, fun q hq => ?_, S.mono (by omega), fun y h4 h5 h6 => o y h4 h5 (h6 i (Nat.le_refl _))⟩
    obtain rfl : q = 0 := by simpa using hq
    have o1 : l' (at1 d i) = l (at1 d i) := o _ (by simp only [at1]; omega) (by simp only [at1] at *; omega) (by simp only [at1, at2]; omega)
    exact ⟨cs, T, by rw [Nat.add_zero, o1]; exact a, by rw [Nat.add_zero, o1]; exact b, by rw [Nat.add_zero]; omega⟩
  | .more k t ms =>
    intro d d' i kk m l h1 h2 h3 hr
    simp only [Ms.ok, Bool.and_eq_true] at hok
    simp only [Ms.size, Ms.keys, List.length_cons] at hr h2 ⊢
    refine wp_seq (wp_mono (memb_ok h1 (by simp only [at1, at2] at *; omega) (plain_chars hok.1.1)
      (part_ok hq (by simp only [at1] at h2; omega) (Tm.reads hq t d' (by simp only [at1] at h2; omega) hok.1.2)) h3 (hr.mono (by omega))) ?_)
    rintro m1 l1 ⟨ws, j, cs, E, T, a, b, c, S, o⟩
    have p1 : l1 40 = l 40 := by have := S.pos; simpa [bytes, enc] using this
    have hB : l1 d = l1 40 := by rw [p1, o d (Nat.le_refl _) (by simp only [at1] at h2; omega) (by simp only [at2]; omega), h3]
    refine wp_mono (Ms.readsAny hq ms hok.2 (i := i + 1) h1 (by rw [Nat.add_assoc, Nat.add_comm 1]; exact h2) hB
      (S.room (hr.mono (by omega)))) ?_
    rintro m2 l2 ⟨ws2, kvs, E2, len, G, S2, o2⟩
    rw [S.src_eq] at E2; rw [S.text_eq] at G
    refine ⟨ws ++ ws2, _, .more E E2, by simp [len], fun q hq => ?_, (S.trans S2 (Nat.le_refl d)).mono (by omega), fun y h4 h5 h6 => ?_⟩
    · cases q with
      | zero =>
        have x1 : l2 (at1 d i) = l (at1 d i) := (o2 _ (by simp only [at1]; omega) (by simp only [at1] at *; omega)
          fun q _ => by simp only [at1, at2]; omega).trans (o _ (by simp only [at1]; omega) (by simp only [at1] at *; omega) (by simp only [at1, at2]; omega))
        have x2 : l2 (at2 d i) = l1 (at2 d i) := o2 _ (by simp only [at2]; omega) (by simp only [at1, at2] at *; omega)
          fun q _ => by simp only [at2]; omega
        exact ⟨cs, T, by rw [Nat.add_zero, x1]; exact a, by rw [Nat.add_zero, x1, x2]; exact b, by rw [Nat.add_zero, x2]; omega⟩
      | succ q =>
        obtain ⟨cs, g1, g2, g3, g4⟩ := G q (by simpa using hq)
        rw [show i + 1 + q = i + (q + 1) by omega] at g2 g3 g4
        exact ⟨cs, g1, g2, g3, by omega⟩
    · rw [o2 y h4 h5 fun q hq => h6 q (by omega), o y h4 h5 (h6 i (Nat.le_refl _))]

end

theorem inline_ok : Calls Pr inline := fun h => by cases h

theorem via_ok {f : Fn} {st : Stmt} {n : Nat} {X} (hf : Pr f = proc st) (h : Reads Pr 50 n st X) : Reads Pr d n (via f) X := by
  intro k m l hr
  have hr' := hr; obtain ⟨r1, r2, r3⟩ := hr'
  refine wp_seq (wp_call fun k' _ => ?_)
  rw [hf]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  generalize hl0 : R.set (R.set _ 40 _) 41 _ = l0
  have e40 : l0 40 = l 40 := by subst hl0; rw [set_ne (by decide), set_same]; rfl
  have e41 : l0 41 = l 41 := by subst hl0; rw [set_same]; simp only [Exp.eval]; rw [set_ne (by decide)]; rfl
  refine wp_mono (h k' m l0 ⟨by omega, by omega, r3⟩) ?_
  rintro m1 l1 ⟨cs, ws, V, S⟩
  have z := S.size
  rw [e40, e41] at z
  refine wp_set ?_
  rw [set_same]
  have v : (Exp.add (.shl 32 O) P).eval m1 l1 = l1 41 * 2 ^ 32 + l1 40 := by simp only [Exp.eval, O, P]; omega
  rw [v]
  refine wp_seq (wp_set (wp_set ⟨cs, ws, V, e40 ▸ S.text, ?_, e41 ▸ S.out, ?_, ?_, e41 ▸ S.mem, fun y hy => ?_⟩))
  · have p := S.pos
    rw [set_same, ← e40, ← p]; simp only [Exp.eval]; rw [set_ne (by decide), set_same]; omega
  · have p := S.top
    rw [set_ne (by decide), set_same, ← e41, ← p]; simp only [Exp.eval]; rw [set_same]; omega
  · rw [set_same, set_ne (show 41 ≠ 40 by decide), set_same]; simp only [Exp.eval]
    rw [set_ne (show 42 ≠ 41 by decide), set_same]; omega
  · rw [set_ne (by omega), set_ne (by omega), set_ne (by omega)]

theorem calls_ok [Procs Pr] : Calls Pr Tm.fn? := fun {t f} h {d} _ =>
  via_ok (Procs.ok h) (Tm.reads inline_ok t 50 (Nat.le_refl _) (by unfold Tm.fn? at h; split at h <;> first | rfl | cases h))

class Chosen (q : Tm → Option Fn) : Prop where
  ok : ∀ {Pr : Fn → Stmt} [Procs Pr], Calls Pr q

instance : Chosen inline := ⟨inline_ok⟩
instance : Chosen Tm.fn? := ⟨calls_ok⟩

theorem gen_ok [Procs Pr] {q : Tm → Option Fn} [Chosen q] {t : Tm} (h : t.ok) : Reads Pr 50 t.size (t.gen q 50) (Value t) :=
  t.reads Chosen.ok 50 (Nat.le_refl _) h

end Soulgem.Reader
