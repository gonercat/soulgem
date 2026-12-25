module

public import Soulgem.Checker.Read.Leaves
public import Soulgem.Checker.Read.GenOk

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m m0 m' : Mem} {l l' : Loc} {F n0 : Nat} {τ : State} {f : Nat → Nat} {ws : List Nat}
  {Q : Mem → Loc → Prop}

def Rest (T R : List Nat) : Prop :=
  ∃ (p : List Nat) (ds : List Char), (∀ b ∈ p, 128 ≤ b) ∧ T = p ++ bytes (spell ds) ∧ R = p ++ bytes ds

def hexVal (h : Nat) : Nat := if h < 58 then h - 48 else h - 87

def byteAt (f : Nat → Nat) (p : Nat) : Nat × Nat :=
  if f p = 92 then
    if f (p + 1) = 117 then (16 * (f (p + 4) - 48) + hexVal (f (p + 5)), 6)
    else (if f (p + 1) = 110 then 10 else if f (p + 1) = 114 then 13 else f (p + 1), 2)
  else (f p, 1)

def Digits (f : Nat → Nat) (p : Nat) : Prop := f p = 92 → f (p + 1) = 117 →
  48 ≤ f (p + 4) ∧ 48 ≤ f (p + 5) ∧ (58 ≤ f (p + 5) → 87 ≤ f (p + 5))

theorem bytes_high {ch : Char} (h : 128 ≤ ch.toNat) : (∀ b ∈ bytes [ch], 128 ≤ b) ∧ bytes [ch] ≠ [] := by
  have hv : ch.val.toNat = ch.toNat := rfl
  constructor
  · intro b hb
    simp only [bytes, enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, String.utf8EncodeChar, hv] at hb
    split at hb
    · omega
    · split at hb
      · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, UInt8.toNat_ofNat'] at hb
        omega
      · split at hb <;>
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, UInt8.toNat_ofNat'] at hb <;>
          omega
  · simp only [bytes, enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, String.utf8EncodeChar]
    split <;> [simp; split <;> [simp; split <;> simp]]

theorem control_byte : ∀ q < 32,
    16 * (48 + q / 16 - 48) + hexVal (if q % 16 < 10 then 48 + q % 16 else 87 + q % 16) = q := by decide

theorem byteAt_ok {p : Nat} {T R : List Nat} (h : Rest T R) (ht : At f p T) (hn : T ≠ []) :
    Digits f p ∧ ∃ T' R', R = (byteAt f p).1 :: R' ∧ Rest T' R' ∧ T.length = (byteAt f p).2 + T'.length ∧
      At f (p + (byteAt f p).2) T' := by
  obtain ⟨pend, ds, h1, rfl, rfl⟩ := h
  match pend, ds with
  | b :: pend, ds =>
    have hb := h1 b (by simp)
    obtain ⟨e, ht⟩ := ht
    have q : byteAt f p = (b, 1) := by rw [byteAt, ite_eq_right (by omega), e]
    rw [q]
    exact ⟨fun h => by omega, pend ++ bytes (spell ds), pend ++ bytes ds, rfl,
      ⟨pend, ds, fun a ha => h1 a (by simp [ha]), rfl, rfl⟩, by simp; omega, ht⟩
  | [], [] => exact absurd rfl hn
  | [], ch :: ds =>
    have e1 : bytes (spell (ch :: ds)) = bytes (spellChar ch) ++ bytes (spell ds) := by simp [spell, bytes_append]
    have e2 : bytes (ch :: ds) = bytes [ch] ++ bytes ds := by rw [← bytes_append]; rfl
    simp only [List.nil_append, e1, e2] at ht hn ⊢
    have r0 : Rest (bytes (spell ds)) (bytes ds) := ⟨[], ds, by simp, rfl, rfl⟩
    have two : ∀ (a : Char), a.toNat < 128 → ch.toNat < 128 → spellChar ch = ['\\', a] → a.toNat ≠ 117 →
        (if a.toNat = 110 then 10 else if a.toNat = 114 then 13 else a.toNat) = ch.toNat →
        Digits f p ∧ ∃ T' R', bytes [ch] ++ bytes ds = (byteAt f p).1 :: R' ∧ Rest T' R' ∧
          (bytes (spellChar ch) ++ bytes (spell ds)).length = (byteAt f p).2 + T'.length ∧
          At f (p + (byteAt f p).2) T' := by
      intro a ha hc e hu hv
      have b : bytes (spellChar ch) = [92, a.toNat] := by
        rw [e, bytes_map (by simpa using ha)]; rfl
      rw [b] at ht ⊢
      obtain ⟨t1, t2, t3⟩ := ht
      have q : byteAt f p = (ch.toNat, 2) := by rw [byteAt, ite_eq_left t1, t2, ite_eq_right hu, hv]
      rw [q, bytes_ascii hc]
      exact ⟨fun _ h => absurd (t2.symm.trans h) hu, _, _, rfl, r0, by simp; omega, t3⟩
    by_cases c1 : ch = '"'
    · subst c1; exact two '"' (by decide) (by decide) rfl (by decide) (by decide)
    by_cases c2 : ch = '\\'
    · subst c2; exact two '\\' (by decide) (by decide) rfl (by decide) (by decide)
    by_cases c3 : ch = '\n'
    · subst c3; exact two 'n' (by decide) (by decide) rfl (by decide) (by decide)
    by_cases c4 : ch = '\r'
    · subst c4; exact two 'r' (by decide) (by decide) rfl (by decide) (by decide)
    by_cases c5 : ch.toNat < 32
    · have t := spell_control ch.toNat c5 (fun h => c3 (Char.toNat_inj.mp h)) fun h => c4 (Char.toNat_inj.mp h)
      rw [Char.ofNat_toNat] at t
      have v1 : (Char.ofNat (48 + ch.toNat / 16)).toNat = 48 + ch.toNat / 16 := ofNat_toNat (.inl (by omega))
      have v2 : (Char.ofNat (if ch.toNat % 16 < 10 then 48 + ch.toNat % 16 else 87 + ch.toNat % 16)).toNat = _ :=
        ofNat_toNat (.inl (by split <;> omega))
      have b : bytes (spellChar ch) = [92, 117, 48, 48, 48 + ch.toNat / 16,
          if ch.toNat % 16 < 10 then 48 + ch.toNat % 16 else 87 + ch.toNat % 16] := by
        rw [t, bytes_map]
        · simp only [List.map_cons, List.map_nil, v1, v2]; rfl
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · decide
          · decide
          · decide
          · rw [v1]; omega
          · rw [v2]; split <;> omega
      rw [b] at ht ⊢
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := ht
      have t5 : f (p + 4) = _ := t5
      have t6 : f (p + 5) = _ := t6
      have q : byteAt f p = (ch.toNat, 6) := by
        rw [byteAt, ite_eq_left t1, ite_eq_left t2, t5, t6, control_byte _ c5]
      rw [q, bytes_ascii (by omega)]
      refine ⟨fun _ _ => ?_, _, _, rfl, r0, by simp; omega, t7⟩
      rw [t5, t6]; split <;> omega
    · have sp := spell_plain (by omega) c1 c2
      rw [sp] at ht ⊢
      have n92 : ch.toNat ≠ 92 := fun h => c2 (Char.toNat_inj.mp h)
      by_cases c6 : ch.toNat < 128
      · rw [bytes_ascii c6] at ht ⊢
        obtain ⟨t1, t2⟩ := ht
        have q : byteAt f p = (ch.toNat, 1) := by rw [byteAt, t1, ite_eq_right n92]
        rw [q]
        exact ⟨fun h => absurd (t1.symm.trans h) n92, _, _, rfl, r0, by simp; omega, t2⟩
      · obtain ⟨g1, g2⟩ := bytes_high (ch := ch) (by omega)
        generalize bytes [ch] = B at ht g1 g2 ⊢
        match B, g2 with
        | b :: B, _ =>
          have hb := g1 b (by simp)
          obtain ⟨t1, t2⟩ := ht
          have q : byteAt f p = (b, 1) := by rw [byteAt, ite_eq_right (by omega), t1]
          rw [q]
          exact ⟨fun h => by omega, B ++ bytes (spell ds), B ++ bytes ds, rfl,
            ⟨B, ds, fun a ha => g1 a (by simp [ha]), rfl, rfl⟩, by simp; omega, t2⟩

def T' (C : Col) (n : Nat) : Exp := .load C (.add (x 43) (c n))

def unescape (C : Col) : Stmt :=
  .ite (.eq (T' C 0) (c 92))
    (.ite (.eq (T' C 1) (c 117))
      (.ite (.lt (T' C 5) (c 58)) (.set 46 (.sub (T' C 5) (c 48))) (.set 46 (.sub (T' C 5) (c 87))) ;;
        .set 46 (.add (.mul (c 16) (.sub (T' C 4) (c 48))) (x 46)) ;; .set 43 (.add (x 43) (c 6)))
      (.set 46 (T' C 1) ;;
        .ite (.eq (x 46) (c 110)) (.set 46 (c 10)) (.ite (.eq (x 46) (c 114)) (.set 46 (c 13)) .skip) ;;
        .set 43 (.add (x 43) (c 2))))
    (.set 46 (T' C 0) ;; .set 43 (.add (x 43) (c 1)))

def sameText (C : Col) : Stmt :=
  .loop (.lt (x 43) (x 44)) (unescape C ;; need (.eq (.load .nb (x 45)) (x 46)) ;; .set 45 (.add (x 45) (c 1)))

theorem unescape_ok {C : Col} (b : ∀ i, rd m C i < 2 ^ 32) (hp : l 43 + 6 < 2 ^ 64) (hx : Digits (rd m C) (l 43))
    (h : ∀ l', (∀ y, y ≠ 43 → y ≠ 46 → l' y = l y) → l' 46 = (byteAt (rd m C) (l 43)).1 →
      l' 43 = l 43 + (byteAt (rd m C) (l 43)).2 → Q m l') : Ends Pr k (unescape C) Q m l := by
  have t : ∀ {l' n}, l' 43 = l 43 → n < 6 → (T' C n).eval m l' = rd m C (l 43 + n) := fun {l' n} e hn => by
    simp only [T', x, c, Exp.eval, e]; rw [Nat.mod_eq_of_lt (by omega)]
  refine wp_ite (fun h1 => ?_) fun h1 => ?_
  · have h1 : rd m C (l 43) = 92 := (t (l' := l) (n := 0) rfl (by decide)).symm.trans h1
    refine wp_ite (fun h2 => ?_) fun h2 => ?_
    · have h2 : rd m C (l 43 + 1) = 117 := (t (l' := l) rfl (by decide)).symm.trans h2
      obtain ⟨x1, x2, x3⟩ := hx h1 h2
      have b4 := b (l 43 + 4); have b5 := b (l 43 + 5)
      have fin : ∀ l1, (∀ y, y ≠ 46 → l1 y = l y) → l1 46 = hexVal (rd m C (l 43 + 5)) →
          Ends Pr k (.set 46 (.add (.mul (c 16) (.sub (T' C 4) (c 48))) (x 46)) ;; .set 43 (.add (x 43) (c 6))) Q m l1 := by
        intro l1 o1 e1
        have hv : hexVal (rd m C (l 43 + 5)) < 2 ^ 32 := by unfold hexVal; split <;> omega
        refine wp_seq (wp_set (wp_set (h _ (fun y a1 a2 => by rw [set_ne a1, set_ne a2, o1 y a2]) ?_ ?_)))
        · rw [set_ne (by decide), set_same, byteAt, ite_eq_left h1, ite_eq_left h2]
          simp only [Exp.eval, t (o1 43 (by decide)) (show 4 < 6 by decide), c, x, e1]; omega
        · rw [set_same, byteAt, ite_eq_left h1, ite_eq_left h2]
          simp only [Exp.eval, x, c, set_ne (show 43 ≠ 46 by decide), o1 43 (by decide)]; omega
      have e5 := t (l' := l) (n := 5) rfl (by decide)
      refine wp_seq (wp_ite (fun h3 => wp_set (fin _ (fun y a => set_ne a) ?_)) fun h3 =>
        wp_set (fin _ (fun y a => set_ne a) ?_))
      · have h3 : (T' C 5).eval m l < 58 := h3
        rw [e5] at h3
        rw [set_same, hexVal, ite_eq_left h3]; simp only [Exp.eval, e5, c]; omega
      · have h3 : ¬ (T' C 5).eval m l < 58 := h3
        rw [e5] at h3
        have := x3 (by omega)
        rw [set_same, hexVal, ite_eq_right h3]; simp only [Exp.eval, e5, c]; omega
    · have h2 : ¬ rd m C (l 43 + 1) = 117 := fun e => h2 ((t (l' := l) rfl (by decide)).trans e)
      have fin : ∀ l1, (∀ y, y ≠ 46 → l1 y = l y) → l1 46 = (byteAt (rd m C) (l 43)).1 →
          Ends Pr k (.set 43 (.add (x 43) (c 2))) Q m l1 := by
        intro l1 o1 e1
        refine wp_set (h _ (fun y a1 a2 => by rw [set_ne a1, o1 y a2]) (by rw [set_ne (by decide), e1]) ?_)
        rw [set_same, byteAt, ite_eq_left h1, ite_eq_right h2]
        simp only [Exp.eval, x, c, o1 43 (by decide)]; omega
      have e0 : set l 46 ((T' C 1).eval m l) 46 = rd m C (l 43 + 1) := by rw [set_same]; exact t rfl (by decide)
      have q : (byteAt (rd m C) (l 43)).1 = if rd m C (l 43 + 1) = 110 then 10
          else if rd m C (l 43 + 1) = 114 then 13 else rd m C (l 43 + 1) := by
        rw [byteAt, ite_eq_left h1, ite_eq_right h2]
      refine wp_seq (wp_set (wp_seq (wp_ite (fun h3 => wp_set (fin _ (fun y a => by rw [set_ne a, set_ne a]) ?_)) fun h3 =>
        wp_ite (fun h4 => wp_set (fin _ (fun y a => by rw [set_ne a, set_ne a]) ?_)) fun h4 =>
          wp_skip (fin _ (fun y a => set_ne a) ?_))))
      · have h3 : rd m C (l 43 + 1) = 110 := e0.symm.trans h3
        rw [set_same, q, ite_eq_left h3]; rfl
      · have h3 : ¬ rd m C (l 43 + 1) = 110 := fun e => h3 (e0.trans e)
        have h4 : rd m C (l 43 + 1) = 114 := e0.symm.trans h4
        rw [set_same, q, ite_eq_right h3, ite_eq_left h4]; rfl
      · have h3 : ¬ rd m C (l 43 + 1) = 110 := fun e => h3 (e0.trans e)
        have h4 : ¬ rd m C (l 43 + 1) = 114 := fun e => h4 (e0.trans e)
        rw [e0, q, ite_eq_right h3, ite_eq_right h4]
  · have h1 : ¬ rd m C (l 43) = 92 := fun e => h1 ((t (l' := l) (n := 0) rfl (by decide)).trans e)
    have q : byteAt (rd m C) (l 43) = (rd m C (l 43), 1) := by rw [byteAt, ite_eq_right h1]
    refine wp_seq (wp_set (wp_set (h _ (fun y a1 a2 => by rw [set_ne a1, set_ne a2]) ?_ ?_)))
    · rw [set_ne (by decide), set_same, q]; exact t (n := 0) rfl (by decide)
    · rw [set_same, q]; simp only [Exp.eval, x, c, set_ne (show 43 ≠ 46 by decide)]; omega

theorem sameText_ok {C : Col} (hC : ∀ m i, rd m C i < 2 ^ 32) {a n b : Nat} {s : String} (hs : IsStr (rd m C) a n s) (h1 : l 43 = a) (h2 : l 44 = a + n)
    (h3 : l 45 = b) (few : a + n + 6 < 2 ^ 63) (hb : b < 2 ^ 32)
    (h : ∀ l' (R : List Nat), (∀ y, y < 43 ∨ y = 44 ∨ 46 < y → l' y = l y) → l' 45 = b + R.length → R.length ≤ a + n → At (rd m .nb) b R →
      R.map UInt8.ofNat = s.toByteArray.data.toList → Q m l') : Ends Pr k (sameText C) Q m l := by
  obtain ⟨ds, ht, rfl, rfl⟩ := hs
  refine wp_loop (fun m' l' => m' = m ∧ (∀ y, y < 43 ∨ y = 44 ∨ 46 < y → l' y = l y) ∧ ∃ D T R, Rest T R ∧
    D ++ R = bytes ds ∧ At (rd m C) (l' 43) T ∧ l' 43 + T.length = a + (bytes (spell ds)).length ∧
    At (rd m .nb) b D ∧ l' 45 = b + D.length ∧ b + D.length ≤ b + l' 43)
    ⟨rfl, fun _ _ => rfl, [], _, _, ⟨[], ds, by simp, rfl, rfl⟩, rfl, h1 ▸ ht, by rw [h1]; simp, trivial, h3, by simp⟩ ?_ ?_
  · rintro k - m' l1 ⟨rfl, o, D, T, R, r1, r2, r3, r4, r5, r6, r7⟩ hc
    have hc : l1 43 < l1 44 := hc
    rw [o 44 (by omega), h2] at hc
    obtain ⟨dg, T1, R1, rfl, s2, s3, s4⟩ := byteAt_ok r1 r3 (by rintro rfl; simp at r4; omega)
    refine wp_seq (unescape_ok (hC _) (by omega) dg fun l2 o2 e1 e2 => wp_seq (wp_need fun g => wp_set ?_))
    have g : rd m' .nb (l2 45) = l2 46 := g
    rw [o2 45 (by decide) (by decide), r6, e1] at g
    have ev : (Exp.add (x 45) (c 1)).eval m' l2 = b + D.length + 1 := by
      simp only [Exp.eval, x, c, o2 45 (by decide) (by decide), r6]; omega
    have pos : 1 ≤ (byteAt (rd m' C) (l1 43)).2 := by unfold byteAt; split <;> [split; skip] <;> simp
    rw [ev]
    refine ⟨rfl, fun y hy => by rw [set_ne (by omega), o2 y (by omega) (by omega), o y hy],
      D ++ [(byteAt (rd m' C) (l1 43)).1], T1, R1, s2, by simpa using r2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [set_ne (by decide), e2]; exact s4
    · rw [set_ne (by decide), e2]; omega
    · exact at_append.mpr ⟨r5, g, trivial⟩
    · rw [set_same]; simp; omega
    · rw [set_ne (by decide), e2]; simp; omega
  · rintro m' l1 ⟨rfl, o, D, T, R, ⟨p, es, _, rfl, rfl⟩, r2, r3, r4, r5, r6, r7⟩ hc
    have hc : ¬ l1 43 < l1 44 := hc
    rw [o 44 (by omega), h2] at hc
    have t0 : p ++ bytes (spell es) = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨rfl, t1⟩ := List.append_eq_nil_iff.mp t0
    have es0 : es = [] := by
      match es with
      | [] => rfl
      | e :: es =>
        exfalso
        have r : Rest (bytes (spell (e :: es))) (bytes (e :: es)) := ⟨[], _, by simp, rfl, rfl⟩
        have q : bytes (e :: es) = bytes [e] ++ bytes es := by rw [← bytes_append]; rfl
        have z : bytes (spell (e :: es)) = bytes (spellChar e) ++ bytes (spell es) := by simp [spell, bytes_append]
        rw [z] at t1
        have := (List.append_eq_nil_iff.mp t1).1
        revert this
        simp only [spellChar]
        repeat' split
        all_goals intro h
        all_goals simp [bytes, enc, String.utf8EncodeChar] at h
        repeat' split at h
        all_goals simp at h
    subst es0
    have r2 : D = bytes ds := by simpa [bytes, enc] using r2
    refine h l1 D o r6 (by omega) r5 ?_
    rw [r2, bytes, List.map_map, String.toByteArray_ofList, List.utf8Encode_eq_toByteArray]
    simp [enc, Function.comp_def]

end Soulgem.Reader
