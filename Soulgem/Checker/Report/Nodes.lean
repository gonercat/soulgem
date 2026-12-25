module

public import Soulgem.Checker.Report.Layout

@[expose] public section

namespace Soulgem.Layout

open R (Exp Cnd Stmt Mem Loc rd)

abbrev Items := Nat → Nat → Nat

def text (I : Items) (j : Nat) : Bytes :=
  if j < 128 then if j = 0 then [] else [.ofNat j] else
    (List.range' 0 10).flatMap fun p => if h : I p j < j then text I (I p j) else []
termination_by j

abbrev itemsOf (m : Mem) : Items := fun p => view m (60 + p)

variable {I : Items} {m : Mem} {j N : Nat}

theorem peek_eval {a : Nat} {e : Exp} {l : Loc} : (peek a e).eval m l = view m a (e.eval m l) := rfl

theorem ind {P : Nat → Prop} (h : ∀ j, (∀ i < j, P i) → P j) (j : Nat) : P j := Nat.strongRecOn j h

theorem text_low (h : j < 128) (h0 : j ≠ 0) : text I j = [.ofNat j] := by
  rw [text]; simp [h, h0]

theorem text_zero : text I 0 = [] := by rw [text]; simp

theorem text_chr {c : Char} (h : 0 < c.toNat ∧ c.toNat < 128) : text I (chr c) = [byte c] :=
  text_low h.2 (by unfold chr; omega)

theorem text_node (h : ¬ j < 128) (hb : ∀ p < 10, I p j < j) :
    text I j = (List.range' 0 10).flatMap fun p => text I (I p j) := by
  rw [text, ite_eq_right h]
  simp only [List.flatMap_def]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  exact dite_eq_left (hb p (by simp at hp; omega))

def pieces (I : Items) (j : Nat) : Nat → List (Option Char) → Bytes
  | _, [] => []
  | p, some c :: l => byte c :: pieces I j (p + 1) l
  | p, none :: l => text I (I p j) ++ pieces I j (p + 1) l

theorem pieces_some : ∀ (l : List Char) p, pieces I j p (l.map some) = l.map byte
  | [], _ => rfl
  | c :: l, p => by simp [pieces, pieces_some l]

def low (l : List (Option Char)) : Bool :=
  l.all fun | some c => 0 < c.toNat && c.toNat < 128 | none => true

theorem shape_text : ∀ (r p : Nat) (l : List (Option Char)), l.length ≤ r →
    low l → (shape p r l).holds m (fun _ => j) →
    ((List.range' p r).flatMap fun p => text (itemsOf m) (itemsOf m p j)) = pieces (itemsOf m) j p l
  | 0, p, l, hl, _, _ => by cases l <;> simp_all [pieces]
  | r + 1, p, [], _, hc, h => by
    have ih := shape_text r (p + 1) .nil (by simp) rfl h.2
    have h1 : view m (60 + p) j = 0 := h.1
    simp only [List.range'_succ, List.flatMap_cons, ih, itemsOf, h1, text_zero, pieces, List.append_nil]
  | r + 1, p, some c :: l, hl, hc, h => by
    simp only [low, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hc
    have ih := shape_text r (p + 1) l (by simpa using hl) hc.2 h.2
    have h1 : view m (60 + p) j = chr c := h.1
    simp only [List.range'_succ, List.flatMap_cons, ih]
    simp only [itemsOf, h1, pieces, text_chr hc.1]
    rfl
  | r + 1, p, none :: l, hl, hc, h => by
    have ih := shape_text r (p + 1) l (by simpa using hl) hc h
    simp only [List.range'_succ, List.flatMap_cons, ih, pieces]

abbrev Good (m : Mem) (j : Nat) : Prop := rule.holds m fun _ => j

theorem any_holds {v : Loc} : ∀ {l : List Cnd}, (any l).holds m v → ∃ c ∈ l, c.holds m v
  | [], h => absurd rfl h
  | c :: l, h => h.elim (fun h => ⟨c, .head _, h⟩) fun h =>
    let ⟨c, hc, h⟩ := any_holds h
    ⟨c, .tail _ hc, h⟩

theorem below_holds {v : Loc} : ∀ {k p : Nat}, (below k).holds m v → p < k → view m (60 + p) (v 0) < v 0
  | k + 1, p, h, hp => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h1 | rfl
    · exact below_holds h.2 h1
    · exact h.1

structure Is (m : Mem) (j : Nat) (c : Cnd) : Prop where
  high : ¬ j < 128
  below : ∀ p < 10, itemsOf m p j < j
  holds : c.holds m fun _ => j

theorem Good.is (h : Good m j) {k : Nat} {c : Cnd} (hk : view m 70 j = k) (hc : (k, c) ∈ rules) :
    Is m j c := by
  have keys : (rules.map Prod.fst).Nodup := by decide
  have pos : ∀ x ∈ rules.map Prod.fst, x ≠ 0 := by decide
  rcases h with ⟨-, h1, -⟩ | ⟨h1, h2, h3⟩
  · exact absurd (hk.symm.trans h1) (pos k (List.mem_map_of_mem hc))
  · obtain ⟨_, h4, h5⟩ := any_holds h3
    obtain ⟨⟨k', c'⟩, h7, rfl⟩ := List.mem_map.mp h4
    obtain ⟨h5, h6⟩ := h5
    have h5 : view m 70 j = k' := h5
    rw [hk] at h5
    subst h5
    have e := List.inj_on_of_nodup_map (f := Prod.fst) keys hc h7 rfl
    rw [Prod.mk.injEq] at e
    exact ⟨h1, fun p hp => below_holds (v := fun _ => j) (p := p) h2 hp, by rw [e.2]; exact h6⟩

theorem Is.text {c : Cnd} (h : Is m j c) {l : List (Option Char)} (hs : (shape 0 10 l).holds m fun _ => j)
    (hl : l.length ≤ 10 := by decide) (hc : low l := by decide) :
    text (itemsOf m) j = pieces (itemsOf m) j 0 l :=
  (text_node h.high h.below).trans (shape_text 10 0 l hl hc hs)

variable (H : ∀ j < N, Good m j)
include H

theorem token {t : Nat} {s : String} (hj : j < N) (hk : view m 70 j = 20 + t) (ht : tokens[t]? = some s) :
    text (itemsOf m) j = s.toList.map byte := by
  have hm : (20 + t, shape 0 10 (s.toList.map some)) ∈ rules :=
    List.mem_append_right _ (List.mem_mapIdx.mpr ⟨t, (List.getElem?_eq_some_iff.mp ht).1, by
      rw [(List.getElem?_eq_some_iff.mp ht).2]⟩)
  have h := (H j hj).is hk hm
  have fine : ∀ s ∈ tokens, s.toList.length ≤ 10 ∧ low (s.toList.map some) := by decide
  obtain ⟨o1, o2⟩ := fine s (List.mem_of_getElem? ht)
  rw [h.text h.holds (by simpa using o1) o2]
  exact pieces_some _ 0

omit H in
theorem digits_low {k : Nat} (h : k < 10) : digits k = [.ofNat (k + 48)] := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rw [digits, Nat.toList_repr, Nat.toDigits_of_lt_base h, List.map_singleton]
  congr 1
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [congrArg byte (Nat.digitChar_eq_zero.mpr rfl), congrArg byte (Nat.digitChar_eq_one.mpr rfl),
    congrArg byte (Nat.digitChar_eq_two.mpr rfl), congrArg byte (Nat.digitChar_eq_three.mpr rfl),
    congrArg byte (Nat.digitChar_eq_four.mpr rfl), congrArg byte (Nat.digitChar_eq_five.mpr rfl),
    congrArg byte (Nat.digitChar_eq_six.mpr rfl), congrArg byte (Nat.digitChar_eq_seven.mpr rfl),
    congrArg byte (Nat.digitChar_eq_eight.mpr rfl), congrArg byte (Nat.digitChar_eq_nine.mpr rfl)]

omit H in
theorem digits_step {q d : Nat} (hq : 0 < q) (hd : d < 10) : digits (10 * q + d) = digits q ++ [.ofNat (d + 48)] := by
  rw [← digits_low hd]
  simp only [digits, Nat.toList_repr, ← List.map_append, Nat.toDigits_append_toDigits (b := 10) (by decide) hq hd]

omit H in
theorem two {β : Type} (f : Nat → List β) : (List.range' 0 10).flatMap f = f 0 ++ (f 1 ++ (List.range' 2 8).flatMap f) := by
  simp [List.range'_succ]

theorem number_text : ∀ j, j < N → view m 70 j = 1 → text (itemsOf m) j = digits (view m 71 j) := by
  refine ind fun j ih hj hk => ?_
  have h := (H j hj).is (k := 1) (c := number) hk (by simp [rules])
  have hT := text_node h.high h.below
  rcases h.holds with ⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7, h8⟩
  · have s := shape_text 9 1 .nil (by decide) rfl h3
    simp only [Cnd.holds, Exp.eval, peek_eval, fA, it, item, Layout.j, n] at h1 h2
    have b : itemsOf m 0 j = view m 71 j + 48 := by simp only [itemsOf, h2]; omega
    rw [hT, List.range'_succ, List.flatMap_cons, s, b, text_low (by omega) (by omega), digits_low h1]
    simp [pieces]
  · have s := shape_text 8 2 .nil (by decide) rfl h8
    simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, it, item, Layout.j, n, kind] at h1 h2 h3 h4 h5 h6 h7
    have t0 := ih _ h1 (Nat.lt_trans h1 hj) h2
    have b : itemsOf m 1 j = view m 72 j + 48 := by simp only [itemsOf, h6]; omega
    have c : view m 71 j = 10 * view m 71 (view m (60 + 0) j) + view m 72 j := by rw [h7]; omega
    have t1 : text (itemsOf m) (itemsOf m 1 j) = [.ofNat (view m 72 j + 48)] := by
      rw [b, text_low (by omega) (by omega)]
    rw [hT, two, s, t1, c, digits_step (Nat.pos_of_ne_zero h3) h5, ← t0]
    simp [pieces]

def bytesAt (m : Mem) (a k : Nat) : Bytes := (List.range k).map fun i => .ofNat (view m 84 (a + i))

omit H in
theorem view_byte (x : Nat) : view m 84 (x % 2 ^ 64) = view m 84 x ∧ view m 84 x < 256 :=
  ⟨by simp [view, place], R.rd_lt m .nb _⟩

omit H in
theorem isHex_hex {i d : Exp} {v : Loc} (h : (isHex i d).holds m v) (hd : d.eval m v < 16) :
    text I (i.eval m v) = [hex (d.eval m v)] := by
  generalize hx : d.eval m v = x at *
  generalize hy : i.eval m v = y at *
  simp only [isHex, Cnd.holds, Exp.eval, hx, hy, n] at h
  have : y = if x < 10 then 48 + x else 55 + x := by split <;> omega
  rw [text_low (by rw [this]; split <;> omega) (by rw [this]; split <;> omega), this, hex]

theorem bytes_text : ∀ j, j < N → view m 70 j = 2 →
    text (itemsOf m) j = (bytesAt m (view m 71 j) (view m 72 j)).flatMap shownByte := by
  refine ind fun j ih hj hk => ?_
  have h := (H j hj).is (k := 2) (c := bytes) hk (by simp [rules])
  have hT := text_node h.high h.below
  rcases h.holds with ⟨h1, h2⟩ | ⟨⟨h2, h3⟩, h4, h5, h6, h7⟩
  · have h1 : view m 72 j = 0 := h1
    rw [h.text h2, h1]; rfl
  · simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, it, item, Layout.j, n, kind] at h2 h3 h4 h5 h6
    have t0 := ih _ h2 (Nat.lt_trans h2 hj) h3
    have hb : view m 72 j = view m 72 (view m (60 + 0) j) + 1 := by rw [h6]; omega
    have hc : ∀ v : Loc, v 0 = j → (textByte (.add (fA Layout.j) (fB (it 0)))).eval m v =
        view m 84 (view m 71 j + view m 72 (view m (60 + 0) j)) := fun v hv => by
      simp only [Exp.eval, peek_eval, textByte, fA, fB, it, item, Layout.j, hv, view_byte]
    generalize hc' : view m 84 (view m 71 j + view m 72 (view m (60 + 0) j)) = c at hc
    have lt : c < 256 := hc' ▸ (view_byte _).2
    have hu : (UInt8.ofNat c).toNat = c := by simp; omega
    have hR : (bytesAt m (view m 71 j) (view m 72 j)).flatMap shownByte =
        text (itemsOf m) (view m (60 + 0) j) ++ shownByte (.ofNat c) := by
      rw [t0, h4, hb, bytesAt, List.range_succ, List.map_append, List.flatMap_append]
      simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hc']
      rfl
    rw [hR, hT]
    have vis : (visible (textByte (.add (fA Layout.j) (fB (it 0))))).holds m (fun _ => j) ↔
        33 ≤ c ∧ c < 127 ∧ c ∉ [35, 37, 46] := by
      simp only [visible, Cnd.holds, hc (fun _ => j) rfl]
      simp only [n, Exp.eval, List.mem_cons, List.not_mem_nil, not_or, or_false]
      omega
    rcases h7 with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9, h10, h11⟩
    · have s := shape_text 8 2 .nil (by decide) rfl h9
      have h8 : itemsOf m 1 j = c := Eq.trans h8 (hc (fun _ => j) rfl)
      have h7 := vis.mp h7
      have t1 : text (itemsOf m) c = _ := text_low (by omega) (by omega)
      rw [two, s, h8, t1]
      simp only [shownByte, hu, ite_eq_left h7, pieces, List.append_nil]
    · have s := shape_text 6 4 .nil (by decide) rfl h11
      have h7 := fun h => h7 (vis.mpr h)
      have e1 : (Exp.shr 4 (textByte (.add (fA Layout.j) (fB (it 0))))).eval m (fun _ => j) = c / 16 :=
        congrArg (· / 2 ^ 4) (hc (fun _ => j) rfl)
      have e2 : (Exp.low 4 (textByte (.add (fA Layout.j) (fB (it 0))))).eval m (fun _ => j) = c % 16 :=
        congrArg (· % 2 ^ 4) (hc (fun _ => j) rfl)
      have x1 := isHex_hex (I := itemsOf m) h9 (by rw [e1]; omega)
      have x2 := isHex_hex (I := itemsOf m) h10 (by rw [e2]; omega)
      rw [e1] at x1; rw [e2] at x2
      have x1 : text (itemsOf m) (itemsOf m 2 j) = _ := x1
      have x2 : text (itemsOf m) (itemsOf m 3 j) = _ := x2
      have h8 : itemsOf m 1 j = 37 := h8
      have : (List.range' 2 8).flatMap (fun p => text (itemsOf m) (itemsOf m p j)) =
          text (itemsOf m) (itemsOf m 2 j) ++ (text (itemsOf m) (itemsOf m 3 j) ++
            (List.range' 4 6).flatMap fun p => text (itemsOf m) (itemsOf m p j)) := by simp [List.range'_succ]
      have t1 : text (itemsOf m) 37 = _ := text_low (by decide) (by decide)
      rw [two, this, s, h8, t1, x1, x2]
      simp only [shownByte, hu, ite_eq_right h7, pieces]
      simp

inductive Spelled (m : Mem) : Nat → Name → Prop
  | anonymous {w} : view m 80 w = 0 → Spelled m w .anonymous
  | str {w p} {s : String} : view m 80 w = 1 → Spelled m (view m 81 w) p →
      s.toByteArray.data.toList = bytesAt m (view m 82 w) (view m 83 w) → Spelled m w (.str p s)
  | num {w p} : view m 80 w = 2 → Spelled m (view m 81 w) p → Spelled m w (.num p (view m 82 w))

theorem name_text : ∀ j, j < N → view m 70 j = 3 → ∀ a, Spelled m (view m 71 j) a →
    text (itemsOf m) j = shownName a := by
  refine ind fun j ih hj hk a ha => ?_
  have h := (H j hj).is (k := 3) (c := name) hk (by simp [rules])
  have hN {i} (hi : i < j) := Nat.lt_trans hi hj
  rcases h.holds with ⟨h1, h2⟩ | ⟨h1, ⟨⟨h2, h3⟩, h4⟩, ⟨h5, h6⟩, h7, h8, h9⟩ | ⟨h1, ⟨⟨h2, h3⟩, h4⟩, ⟨h5, h6⟩, h7, h9⟩ <;>
    rw [h.text ‹_›] <;>
    simp only [Cnd.holds, Exp.eval, peek_eval, fA, fB, it, item, Layout.j, n, kind, nameKind, nameUp, nameAt, nameLen] at *
  · cases ha <;> simp_all [pieces, shownName]
  · cases ha with
    | str _ p e =>
      have t1 := ih _ h2 (hN h2) h3 _ (h4 ▸ p)
      have t2 := bytes_text H _ (hN h5) h6
      simp only [pieces, itemsOf, shownName] at *
      rw [t1, t2, e, h7, h8]; simp [byte]
    | _ => simp_all
  · cases ha with
    | num _ p =>
      have t1 := ih _ h2 (hN h2) h3 _ (h4 ▸ p)
      have t2 := number_text H _ (hN h5) h6
      simp only [pieces, itemsOf, shownName] at *
      rw [t1, t2, h7]; simp [byte]
    | _ => simp_all

end Soulgem.Layout
