module

public import Soulgem.Checker.Read.TemplateOk

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m : Mem} {l : Loc}

theorem enc_ofNat {v : Nat} (h : v.IsValidChar) : enc [Char.ofNat v] =
    if v ≤ 0x7f then [.ofNat v]
    else if v ≤ 0x7ff then [.ofNat (v / 64 % 32) + 192, .ofNat (v % 64) + 128]
    else if v ≤ 0xffff then
      [.ofNat (v / 4096 % 16) + 224, .ofNat (v / 64 % 64) + 128, .ofNat (v % 64) + 128]
    else [.ofNat (v / 262144 % 8) + 240, .ofNat (v / 4096 % 64) + 128, .ofNat (v / 64 % 64) + 128,
      .ofNat (v % 64) + 128] := by
  have := ofNat_toNat h
  simp [enc, String.utf8EncodeChar, this]

def OneChar (f : Nat → Nat) (p : Nat) (n : Nat) : Prop :=
  ∃ c, At f p (bytes (spellChar c)) ∧ (bytes (spellChar c)).length = n

theorem spell_plain {c : Char} (h : 0x20 ≤ c.toNat) (h1 : c ≠ '"') (h2 : c ≠ '\\') : spellChar c = [c] := by
  have h3 : c ≠ '\n' := by rintro rfl; revert h; decide
  have h4 : c ≠ '\r' := by rintro rfl; revert h; decide
  simp only [spellChar, h1, h2, h3, h4, ite_false]; rw [ite_eq_right (by omega)]

theorem spell_control : ∀ k < 32, k ≠ 10 → k ≠ 13 → spellChar (.ofNat k) = ['\\', 'u', '0', '0',
    .ofNat (48 + k / 16), .ofNat (if k % 16 < 10 then 48 + k % 16 else 87 + k % 16)] := by decide +kernel

theorem plainChar {f : Nat → Nat} {p : Nat} {v n : Nat} (h : v.IsValidChar)
    (hv : 0x80 ≤ v) (ha : At f p (bytes [Char.ofNat v])) (hn : (bytes [Char.ofNat v]).length = n) :
    OneChar f p n := by
  have t := ofNat_toNat h
  have e : spellChar (Char.ofNat v) = [.ofNat v] := by
    refine spell_plain (by omega) ?_ ?_ <;>
    · intro e; rw [e] at t
      revert t; simp only [Char.reduceToNat]; omega
  exact ⟨.ofNat v, by rwa [e], by rwa [e]⟩

theorem oneOf_holds {e : Exp} {ws : List Nat} : (oneOf e ws).holds m l ↔ e.eval m l ∈ ws := by
  induction ws with
  | nil => simp [oneOf, Cnd.holds]
  | cons w ws ih => simp [oneOf, Cnd.holds, ih, Exp.eval]

theorem bytes_map {s : List Char} (h : ∀ c ∈ s, c.toNat < 128) : bytes s = s.map Char.toNat := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [← List.singleton_append, bytes_append, bytes_ascii (h c (by simp)), ih fun c hc => h c (by simp [hc])]
    rfl

theorem among_iff {x lo n : Nat} (hx : x < 256) (hl : lo < 256) (hn : n < 256) :
    (x + 2 ^ 64 - lo) % 2 ^ 64 < n ↔ lo ≤ x ∧ x < lo + n := by omega

theorem character_ok (hp : l 40 + 6 < 2 ^ 32) (hq : rd m .tx (l 40) ≠ 34) :
    Ends Pr k character (fun m' l' => m' = m ∧ ∃ n ≤ 6, OneChar (rd m .tx) (l 40) n ∧
      l' = set (set l 44 (rd m .tx (l 40))) 40 (l 40 + n)) m l := by
  have hb : ∀ i, rd m .tx i < 256 := byte_lt m
  have w : ∀ n ≤ 6, (l 40 + n) % 2 ^ 64 = l 40 + n := fun n hn => by omega
  have step : ∀ {n}, n ≤ 6 → OneChar (rd m .tx) (l 40) n → Ends Pr k (skipBy n) (fun m' l' => m' = m ∧
      ∃ n ≤ 6, OneChar (rd m .tx) (l 40) n ∧ l' = set (set l 44 (rd m .tx (l 40))) 40 (l 40 + n)) m
      (set l 44 (rd m .tx (l 40))) := fun hn h =>
    skip_ok (by rw [set_ne (by decide)]; omega) ⟨rfl, _, hn, h, by rw [set_ne (by decide)]⟩
  refine wp_seq (wp_set ?_)
  rw [show (IN P).eval m l = rd m .tx (l 40) from rfl]
  generalize ha : rd m .tx (l 40) = a at *
  have ab : a < 256 := ha ▸ hb _
  have ev : ∀ n ≤ 6, (next n).eval m (set l 44 a) = rd m .tx (l 40 + n) := fun n hn => by
    simp only [next, IN, P, Exp.eval, set_ne (show 40 ≠ 44 by decide), w n hn]
  have among' : ∀ n ≤ 6, ∀ lo c, lo < 256 → c < 256 → ((among (next n) lo c).holds m (set l 44 a) ↔
      lo ≤ rd m .tx (l 40 + n) ∧ rd m .tx (l 40 + n) < lo + c) := fun n hn lo c h1 h2 => by
    simp only [among, Cnd.holds, Exp.eval, ev n hn]; exact among_iff (hb _) h1 h2
  have amongV : ∀ lo c, lo < 256 → c < 256 → ((among (.var 44) lo c).holds m (set l 44 a) ↔
      lo ≤ a ∧ a < lo + c) := fun lo c h1 h2 => by
    simp only [among, Cnd.holds, Exp.eval, set_same]; exact among_iff ab h1 h2
  have b1b := hb (l 40 + 1); have b2b := hb (l 40 + 2); have b3b := hb (l 40 + 3)
  have b4b := hb (l 40 + 4); have b5b := hb (l 40 + 5)
  refine wp_ite (fun h0 => wp_ite (fun h1 => wp_ite (fun h2 => ?_) fun _ => wp_seq (wp_need fun h2 => ?_))
      fun h1 => wp_seq (wp_need fun h2 => ?_))
    fun h0 => wp_ite (fun h1 => wp_seq (wp_need fun h2 => ?_)) fun _ => wp_ite
      (fun h1 => wp_seq (wp_need fun h2 => ?_)) fun h1 => wp_seq (wp_need fun h2 => ?_)
  all_goals simp (disch := decide) only [Cnd.holds, oneOf_holds, tail, isHex, among', amongV, ev, Exp.eval,
    set_same, List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
  · -- a short escape
    refine step (by decide) ?_
    have key : ∀ x c : Char, x.toNat < 128 → spellChar c = ['\\', x] → rd m .tx (l 40 + 1) = x.toNat →
        OneChar (rd m .tx) (l 40) 2 := by
      intro x c hx he h
      have e : bytes ['\\', x] = [92, x.toNat] := bytes_map (by simpa using hx)
      exact ⟨c, by rw [he, e]; exact ⟨ha.trans h1, h, trivial⟩, by rw [he, e]; rfl⟩
    rcases h2 with h | h | h | h
    · exact key '"' '"' (by decide) (by decide) h
    · exact key '\\' '\\' (by decide) (by decide) h
    · exact key 'n' '\n' (by decide) (by decide) h
    · exact key 'r' '\r' (by decide) (by decide) h
  · -- an escape by number
    obtain ⟨h2, h3, h4, h5, h6, h7⟩ := h2
    refine step (by decide) ?_
    generalize hb4 : rd m .tx (l 40 + 4) = b4 at *
    generalize hb5 : rd m .tx (l 40 + 5) = b5 at *
    have g7 : b4 = 48 → b5 ≠ 97 ∧ b5 ≠ 100 := fun h =>
      ⟨fun h' => h7 ⟨h, .inl h'⟩, fun h' => h7 ⟨h, .inr h'⟩⟩
    obtain ⟨j, hj⟩ : ∃ j, j < 32 ∧ j ≠ 10 ∧ j ≠ 13 ∧ 48 + j / 16 = b4 ∧
        (if j % 16 < 10 then 48 + j % 16 else 87 + j % 16) = b5 := by
      refine ⟨16 * (b4 - 48) + if b5 < 58 then b5 - 48 else b5 - 87, ?_⟩
      split <;> split <;> omega
    have e := spell_control j hj.1 hj.2.1 hj.2.2.1
    rw [hj.2.2.2.1, hj.2.2.2.2] at e
    have n4 : (Char.ofNat b4).toNat = b4 := ofNat_toNat (.inl (by omega))
    have n5 : (Char.ofNat b5).toNat = b5 := ofNat_toNat (.inl (by omega))
    have e' : bytes ['\\', 'u', '0', '0', .ofNat b4, .ofNat b5] = [92, 117, 48, 48, b4, b5] := by
      rw [bytes_map (by simp [n4, n5]; omega)]; simp [n4, n5]
    exact ⟨.ofNat j, by rw [e, e']; exact ⟨ha.trans h1, h2, h3, h4, hb4, hb5, trivial⟩, by rw [e, e']; rfl⟩
  · -- a plain ASCII character
    refine step (by decide) ?_
    have ht : (Char.ofNat a).toNat = a := ofNat_toNat (.inl (by omega))
    have e : spellChar (.ofNat a) = [.ofNat a] := by
      refine spell_plain (by rw [ht]; omega) ?_ ?_
      · intro e; rw [e] at ht; exact hq ht.symm
      · intro e; rw [e] at ht; exact h1 ht.symm
    have e' : bytes [Char.ofNat a] = [a] := by rw [bytes_ascii (by omega), ht]
    exact ⟨.ofNat a, by rw [e, e']; exact ⟨ha, trivial⟩, by rw [e, e']; rfl⟩
  · -- two bytes
    refine step (by decide) ?_
    generalize hv : (a - 0xC0) * 64 + (rd m .tx (l 40 + 1) - 0x80) = v
    have hvc : v.IsValidChar := .inl (by omega)
    have he := enc_ofNat hvc
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at he
    refine plainChar hvc (by omega) ?_ (by rw [bytes, he]; rfl)
    rw [bytes, he]
    refine ⟨ha.trans ?_, ?_, trivial⟩ <;> simp <;> omega
  · -- three bytes
    obtain ⟨h2, h3, h4, h5⟩ := h2
    refine step (by decide) ?_
    have r1 : a = 0xE0 → 0xA0 ≤ rd m .tx (l 40 + 1) := fun e => Nat.le_of_not_lt fun h => h4 ⟨e, h⟩
    have r2 : a = 0xED → rd m .tx (l 40 + 1) < 0xA0 := fun e => Nat.lt_of_not_le fun h =>
      h5 ⟨e, Nat.not_lt.mpr h⟩
    generalize hv : (a - 0xE0) * 4096 + (rd m .tx (l 40 + 1) - 0x80) * 64 + (rd m .tx (l 40 + 2) - 0x80) = v
    have hvc : v.IsValidChar := by
      by_cases h : v < 0xd800
      · exact .inl h
      · exact .inr ⟨by omega, by omega⟩
    have he := enc_ofNat hvc
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at he
    refine plainChar hvc (by omega) ?_ (by rw [bytes, he]; rfl)
    rw [bytes, he]
    refine ⟨ha.trans ?_, ?_, ?_, trivial⟩ <;> simp [Nat.add_assoc] <;> omega
  · -- four bytes
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h2
    refine step (by decide) ?_
    have r1 : a = 0xF0 → 0x90 ≤ rd m .tx (l 40 + 1) := fun e => Nat.le_of_not_lt fun h => h5 ⟨e, h⟩
    have r2 : a = 0xF4 → rd m .tx (l 40 + 1) < 0x90 := fun e => Nat.lt_of_not_le fun h =>
      h6 ⟨e, Nat.not_lt.mpr h⟩
    generalize hv : (a - 0xF0) * 262144 + (rd m .tx (l 40 + 1) - 0x80) * 4096 +
      (rd m .tx (l 40 + 2) - 0x80) * 64 + (rd m .tx (l 40 + 3) - 0x80) = v
    have hvc : v.IsValidChar := .inr ⟨by omega, by omega⟩
    have he := enc_ofNat hvc
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at he
    refine plainChar hvc (by omega) ?_ (by rw [bytes, he]; rfl)
    rw [bytes, he]
    refine ⟨ha.trans ?_, ?_, ?_, ?_, trivial⟩ <;> simp [Nat.add_assoc] <;> omega

end Soulgem.Reader
