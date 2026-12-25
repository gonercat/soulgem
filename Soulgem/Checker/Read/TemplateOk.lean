module

public import Soulgem.Checker.Read.Template

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m m' m'' : Mem} {l l' l'' : Loc} {Q : Mem → Loc → Prop}

abbrev Ends (Pr : Fn → Stmt) (k : Nat) (s : Stmt) (Q : Mem → Loc → Prop) : Mem → Loc → Prop :=
  wp Pr (fun _ => True) k s Q

theorem wp_need {c : Cnd} (h : c.holds m l → Q m l) : Ends Pr k (need c) Q m l :=
  wp_ite (fun h' => wp_skip (h h')) fun _ => wp_refuse trivial

theorem set_same {l : Loc} {x v : Nat} : set l x v x = v := by simp [R.set]

theorem set_ne {l : Loc} {x y v : Nat} (h : y ≠ x) : set l x v y = l y := by simp [R.set, h]

theorem rd_wr (m : Mem) (c c' : Col) (i v j : Nat) : rd (wr m c i v) c' j =
    if c' = c ∧ j % 2 ^ 32 = i % 2 ^ 32 then v % c.size else rd m c' j := by
  unfold rd wr; split <;> simp_all

theorem byte_lt (m : Mem) (i : Nat) : rd m .tx i < 256 := rd_lt m .tx i

theorem rd_wrap (m : Mem) (c : Col) (i : Nat) : rd m c (i % 2 ^ 64) = rd m c i := by
  unfold rd; rw [show i % 2 ^ 64 % 2 ^ 32 = i % 2 ^ 32 by omega]

def taken (m : Mem) (p k : Nat) : List Nat := (List.range' p k).map (rd m .tx)

theorem taken_lt {p k : Nat} : ∀ a ∈ taken m p k, a < 256 := by
  intro a h; obtain ⟨i, -, rfl⟩ := List.mem_map.mp h; exact byte_lt m i

theorem taken_length {p k : Nat} : (taken m p k).length = k := by simp [taken]

theorem taken_at {p k : Nat} : At (rd m .tx) p (taken m p k) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih => rw [taken, List.range'_succ, List.map_cons]; exact ⟨rfl, ih⟩

theorem word_taken {p : Nat} : ∀ {k}, p % 2 ^ 32 + k ≤ 2 ^ 32 → word m p k = lanes (taken m p k)
  | 0, _ => rfl
  | k + 1, h => by
    have e : taken m p (k + 1) = taken m p k ++ [rd m .tx (p + k)] := by simp [taken, List.range'_concat]
    have i : (p + k) % 2 ^ 32 = p % 2 ^ 32 + k := by omega
    rw [e, lanes_append, taken_length, word, word_taken (by omega)]
    simp only [lanes, rd, i, Col.size]; ring

theorem lanes_inj : ∀ {a b : List Nat}, a.length = b.length → (∀ x ∈ a, x < 256) → (∀ x ∈ b, x < 256) →
    lanes a = lanes b → a = b
  | [], [], _, _, _, _ => rfl
  | x :: a, y :: b, hl, ha, hb, h => by
    have hx := ha x (by simp); have hy := hb y (by simp)
    simp only [lanes] at h
    have h1 : x = y ∧ lanes a = lanes b := by omega
    rw [h1.1, lanes_inj (by simpa using hl) (fun x h => ha x (by simp [h])) (fun x h => hb x (by simp [h])) h1.2]

theorem word_wrap (m : Mem) (p : Nat) : ∀ k, word m (p % 2 ^ 64) k = word m p k
  | 0 => rfl
  | k + 1 => by rw [word, word, word_wrap m p k, show p % 2 ^ 64 % 2 ^ 32 = p % 2 ^ 32 by omega]

theorem at_word {p : Nat} {bs : List Nat} (hp : p + bs.length ≤ 2 ^ 32) (hb : ∀ x ∈ bs, x < 256)
    (h : word m (p % 2 ^ 64) bs.length = lanes bs) : At (rd m .tx) p bs := by
  rw [word_wrap, word_taken (by omega)] at h
  rw [← lanes_inj taken_length taken_lt hb h]; exact taken_at

theorem same_holds (n : Nat) (bs : List Nat) (hp : l 40 + n + bs.length ≤ 2 ^ 32) (hb : ∀ x ∈ bs, x < 256) :
    (same n bs).holds m l → At (rd m .tx) (l 40 + n) bs := by
  fun_induction same n bs with
  | case1 n bs h => exact fun h => at_word hp hb h
  | case2 n bs h ih =>
    rintro ⟨h1, h2⟩
    have h8 : (bs.take 8).length = 8 := by simp; omega
    rw [← List.take_append_drop 8 bs, at_append, h8]
    refine ⟨at_word (by omega) (fun x h => hb x (List.mem_of_mem_take h)) ?_,
      ih (by simp only [List.length_drop]; omega) (fun x h => hb x (List.mem_of_mem_drop h)) h2⟩
    rw [h8]; exact h1

theorem skip_ok {n : Nat} (hp : l 40 + n < 2 ^ 32) (h : Q m (set l 40 (l 40 + n))) :
    Ends Pr k (skipBy n) Q m l := by
  refine wp_set ?_
  simp only [P, Exp.eval]; rwa [Nat.mod_eq_of_lt (by omega)]

theorem lit_ok {s : List Char} (hp : l 40 + (bytes s).length < 2 ^ 32)
    (h : Has m (l 40) s → Q m (set l 40 (l 40 + (bytes s).length))) : Ends Pr k (lit s) Q m l := by
  refine wp_seq (wp_need fun hs => skip_ok hp (h ?_))
  simpa using same_holds 0 _ (by omega) bytes_lt hs

structure Step (d n : Nat) (m : Mem) (l : Loc) (m' : Mem) (l' : Loc) (cs : List Char) (ws : List Nat) :
    Prop where
  text : Has m (l 40) cs
  pos : l' 40 = l 40 + (bytes cs).length
  out : At (rd m' .dg) (l 41) ws
  top : l' 41 = l 41 + ws.length
  size : l' 40 ≤ max (l 40) high + n ∧ l' 41 ≤ max (l 41) high + n
  mem : ∀ c i, c ≠ .dg ∨ i < l 41 → rd m' c i = rd m c i
  loc : ∀ y, y < 40 ∨ 50 ≤ y ∧ y < d → l' y = l y

structure Room (n : Nat) (l : Loc) : Prop where
  pos : l 40 + n < 2 ^ 32
  out : l 41 + n < 2 ^ 32
  top : high + n < 2 ^ 32

variable {d d' n n' : Nat} {cs cs' : List Char} {ws ws' : List Nat}

theorem Room.mono (h : Room n l) (hn : n' ≤ n) : Room n' l := by
  obtain ⟨a, b, c⟩ := h; constructor <;> omega

theorem Step.room (S : Step d n m l m' l' cs ws) (h : Room (n + n') l) : Room n' l' := by
  obtain ⟨a, b, c⟩ := h; have := S.size; constructor <;> omega

theorem Step.text_eq (S : Step d n m l m' l' cs ws) : rd m' .tx = rd m .tx :=
  funext fun i => S.mem _ _ (.inl (by decide))

theorem Step.trans (h : Step d n m l m' l' cs ws) (h' : Step d' n' m' l' m'' l'' cs' ws') (hd : d ≤ d') :
    Step d (n + n') m l m'' l'' (cs ++ cs') (ws ++ ws') := by
  have s1 := h.size; have s2 := h'.size
  constructor
  · rw [has_append]; exact ⟨h.text, by have t := h'.text; rwa [Has, h.text_eq, h.pos] at t⟩
  · rw [h'.pos, h.pos, bytes_append, List.length_append, Nat.add_assoc]
  · rw [at_append]
    exact ⟨at_congr (fun i hi => h'.mem _ _ (.inr (by rw [h.top]; omega))) h.out, h.top ▸ h'.out⟩
  · rw [h'.top, h.top, List.length_append, Nat.add_assoc]
  · omega
  · intro c i hi
    rw [h'.mem c i (hi.imp id fun h2 => by rw [h.top]; omega), h.mem c i hi]
  · intro y hy
    rw [h'.loc y (by omega), h.loc y hy]

theorem Step.mono (h : Step d n m l m' l' cs ws) (hn : n ≤ n') : Step d n' m l m' l' cs ws :=
  { h with size := by have := h.size; omega }

theorem Step.refl (d : Nat) (m : Mem) (l : Loc) : Step d 0 m l m l [] [] :=
  ⟨trivial, rfl, trivial, rfl, by omega, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Step.skip {s : List Char} (h : Has m (l 40) s) :
    Step d (bytes s).length m l m (set l 40 (l 40 + (bytes s).length)) s [] where
  text := h
  pos := set_same
  out := trivial
  top := set_ne (by decide)
  size := by rw [set_same, set_ne (by decide)]; omega
  mem _ _ _ := rfl
  loc y hy := set_ne (by omega)

theorem Step.setL {x v : Nat} (S : Step d n m l m' l' cs ws) (hx : 42 ≤ x ∧ x < 50 ∨ d ≤ x ∧ 50 ≤ x) :
    Step d n m l m' (set l' x v) cs ws :=
  { S with
    pos := by rw [set_ne (by omega)]; exact S.pos
    top := by rw [set_ne (by omega)]; exact S.top
    size := by rw [set_ne (by omega), set_ne (by omega)]; exact S.size
    loc := fun y hy => by rw [set_ne (by omega)]; exact S.loc y hy }

theorem wp_lit {s : List Char} (S : Step d n m l m' l' cs ws) (hr : Room (n + (bytes s).length) l)
    (h : ∀ l'', l'' = set l' 40 (l' 40 + (bytes s).length) →
      Step d (n + (bytes s).length) m l m' l'' (cs ++ s) ws → Q m' l'') : Ends Pr k (lit s) Q m' l' :=
  lit_ok (S.room hr).pos fun ht => h _ rfl (by
    simpa using S.trans (d' := d) (Step.skip ht) (Nat.le_refl d))

theorem wp_part {X : List Char → List Nat → Prop} {s : Stmt} (S : Step d n m l m' l' cs ws) (hd : d ≤ d')
    (h : Ends Pr k s (fun m'' l'' => ∃ cs' ws', X cs' ws' ∧ Step d' n' m' l' m'' l'' cs' ws') m' l')
    (hQ : ∀ m'' l'' cs' ws', X cs' ws' → Step d (n + n') m l m'' l'' (cs ++ cs') (ws ++ ws') →
      (∀ y, 50 ≤ y ∧ y < d' → l'' y = l' y) → Q m'' l'') : Ends Pr k s Q m' l' :=
  wp_mono h fun _ _ ⟨_, _, hx, S'⟩ => hQ _ _ _ _ hx (S.trans S' hd) fun y hy => S'.loc y (.inr hy)

theorem wp_push {e : Exp} (S : Step d n m l m' l' cs ws) (hr : Room (n + 1) l) (he : e.eval m' l' < 2 ^ 32)
    (h : ∀ m'' l'', Step d (n + 1) m l m'' l'' cs (ws ++ [e.eval m' l']) →
      (∀ y, y ≠ 41 → l'' y = l' y) → Q m'' l'') : Ends Pr k (push e) Q m' l' := by
  have r := (S.room hr).out
  refine wp_seq (wp_store (wp_set ?_))
  simp only [O, Exp.eval]
  rw [Nat.mod_eq_of_lt (a := l' 41 + 1) (by omega)]
  refine h _ _ ?_ fun y hy => set_ne hy
  have T : Step d 1 m' l' (wr m' .dg (l' 41) (e.eval m' l')) (set l' 41 (l' 41 + 1)) [] [e.eval m' l'] := by
    refine ⟨trivial, set_ne (by decide), ⟨?_, trivial⟩, set_same, ?_, fun c i hi => ?_, fun y hy => set_ne (by omega)⟩
    · rw [rd_wr_same]; exact Nat.mod_eq_of_lt he
    · rw [set_ne (by decide), set_same]; omega
    · rw [rd_wr, ite_eq_right]; rintro ⟨rfl, e⟩
      rcases hi with hi | hi
      · exact hi rfl
      · omega
  simpa using S.trans T (Nat.le_refl d)

theorem choice_ok {all cs : List Fixed} {i : Nat} (hr : Room 31 l) (hok : ∀ c ∈ cs, c.ok)
    (hc : ∀ j, cs[j]? = all[i + j]?) (hi : i + cs.length < 2 ^ 32) :
    Ends Pr k (choice i cs) (fun m' l' => ∃ k c, all[k]? = some c ∧ c.ok ∧
      Step d 31 m l m' l' c.text [k]) m l := by
  induction cs generalizing i with
  | nil => exact wp_refuse trivial
  | cons c cs ih =>
    have hk := hok c (by simp)
    have hl : (bytes c.text).length ≤ 30 := by
      simp only [Fixed.ok, Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1
    simp only [List.length_cons] at hi
    refine wp_ite (fun hs => ?_) fun _ => ih (fun c h => hok c (by simp [h])) (fun j => ?_) (by omega)
    · have ht : Has m (l 40) c.text := by
        have := hr.pos; simpa using same_holds 0 _ (by omega) bytes_lt hs
      refine wp_seq (skip_ok (hr.mono (by omega)).pos ?_)
      exact wp_push (Step.skip (d := d) ht) (hr.mono (by omega)) (show i < 2 ^ 32 by omega) fun m' l' S _ =>
        ⟨i, c, by simpa using (hc 0).symm, hk, S.mono (by omega)⟩
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hc (j + 1)

theorem ofNat_toNat {v : Nat} (h : v.IsValidChar) : (Char.ofNat v).toNat = v := by
  rw [Char.ofNat, dite_eq_left h]; rfl

theorem bytes_ascii {c : Char} (h : c.toNat < 128) : bytes [c] = [c.toNat] := by
  have h1 : c.toNat ≤ 127 := by omega
  have h2 : c.toNat % 256 = c.toNat := by omega
  simp [bytes, enc, String.utf8EncodeChar, h1, h2]

theorem bytes_digits : ∀ {ds : List Nat}, (∀ a ∈ ds, IsDigit a) →
    bytes (ds.map Char.ofNat) = ds ∧ (∀ c ∈ ds.map Char.ofNat, c.isDigit) ∧
      decimal (ds.map Char.ofNat) = deci (ds.map (· - 48)) := by
  have one : ∀ {a}, IsDigit a → (Char.ofNat a).toNat = a := fun h => ofNat_toNat (.inl (by
    unfold IsDigit at h; omega))
  intro ds h
  refine ⟨?_, ?_, ?_⟩
  · induction ds with
    | nil => rfl
    | cons a ds ih =>
      have ha := h a (by simp); have e := one ha; unfold IsDigit at ha
      rw [List.map_cons, ← List.singleton_append, bytes_append, bytes_ascii (by omega), e,
        ih fun b hb => h b (by simp [hb])]
      rfl
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    have e := one (h a ha); have ha := h a ha; unfold IsDigit at ha
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · show (48 : UInt32).toNat ≤ (Char.ofNat a).toNat; rw [e]; exact ha.1
    · show (Char.ofNat a).toNat ≤ (57 : UInt32).toNat; rw [e]; exact Nat.le_of_lt_succ ha.2
  · have key : ∀ (ds : List Nat) n, (∀ a ∈ ds, IsDigit a) →
        (ds.map Char.ofNat).foldl (fun n c => 10 * n + (c.toNat - 48)) n =
          (ds.map (· - 48)).foldl (fun n d => 10 * n + d) n := by
      intro ds
      induction ds with
      | nil => intros; rfl
      | cons a ds ih =>
        intro n h
        simp only [List.map_cons, List.foldl_cons]
        rw [one (h a (by simp)), ih _ fun b hb => h b (by simp [hb])]
    exact key ds 0 h

theorem natural_digits {c : Char} {ds : List Char} (h : ∀ x ∈ c :: ds, x.isDigit) (hc : c ≠ '0') :
    natural (c :: ds) = some (decimal (c :: ds), []) := by
  have t : ∀ s : List Char, (∀ x ∈ s, x.isDigit) → s.takeWhile Char.isDigit = s ∧
      s.dropWhile Char.isDigit = [] := by
    intro s hs
    induction s with
    | nil => simp
    | cons x s ih => simp [hs x (by simp), ih fun y hy => hs y (by simp [hy])]
  exact (natural_iff _ _ _).mpr (.inr ⟨by simpa using hc, by simp [t _ h], by rw [(t _ h).1], (t _ h).2.symm⟩)

theorem deci_lt {ds : List Nat} (h : ∀ a ∈ ds, a < 10) : deci ds < 10 ^ ds.length := by
  have key : ∀ (ds : List Nat) n, (∀ a ∈ ds, a < 10) →
      ds.foldl (fun n d => 10 * n + d) n < (n + 1) * 10 ^ ds.length := by
    intro ds
    induction ds with
    | nil => intro n _; simp
    | cons a ds ih =>
      intro n h
      have ha := h a (by simp)
      refine Nat.lt_of_lt_of_le (ih _ fun b hb => h b (by simp [hb])) ?_
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (10 ^ _) 10, ← Nat.mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      show 10 * n + a + 1 ≤ _; omega
  simpa [deci] using key ds 0 h

theorem deci_snoc (ds : List Nat) (d : Nat) : deci (ds ++ [d]) = 10 * deci ds + d := by
  simp [deci, List.foldl_append]

structure Reading (m : Mem) (l : Loc) (n : Nat) (l' : Loc) (ds : List Nat) : Prop where
  digit : ∀ a ∈ ds, IsDigit a
  first : ds.head? = some 48 → ds.length = 1
  length : 0 < ds.length ∧ ds.length ≤ n
  text : At (rd m .tx) (l 40) ds
  pos : l' 40 = l 40 + ds.length
  val : l' 42 = deci (ds.map (· - 48))
  loc : ∀ y, y ≠ 40 → y ≠ 42 → y ≠ 43 → l' y = l y

variable {ds : List Nat}

theorem Reading.lt (h : Reading m l n l' ds) : l' 42 < 10 ^ n := by
  rw [h.val]
  refine Nat.lt_of_lt_of_le (deci_lt ?_) (Nat.pow_le_pow_right (by decide) ?_)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := h.digit b hb; unfold IsDigit at this; omega
  · simpa using h.length.2

theorem Reading.mono (h : Reading m l n l' ds) (hn : n ≤ n') : Reading m l n' l' ds :=
  { h with length := by have := h.length; omega }

theorem digit_eval : digit.eval m l < 10 ↔ IsDigit (rd m .tx (l 40)) := by
  have := byte_lt m (l 40)
  simp only [digit, IN, P, Exp.eval, IsDigit]; omega

theorem digit_sub (h : IsDigit (rd m .tx (l 40))) : digit.eval m l = rd m .tx (l 40) - 48 := by
  have := byte_lt m (l 40); unfold IsDigit at h
  simp only [digit, IN, P, Exp.eval]; omega

theorem digit1_ok (h : Reading m l n l' ds) (hn : n ≤ 12) (hp : l 40 + (n + 1) < 2 ^ 32) (h0 : ds.head? ≠ some 48) :
    Ends Pr k digit1 (fun m' l'' => m' = m ∧ ∃ ds', Reading m l (n + 1) l'' ds' ∧ ds'.head? ≠ some 48 ∧
      l'' 42 ≤ 10 * l' 42 + digit.eval m l') m l' := by
  have hl := h.length; have hq := h.pos
  refine wp_ite (fun hd => ?_) fun _ => wp_skip ⟨rfl, ds, h.mono (by omega), h0, by omega⟩
  have hd := digit_eval.mp hd
  have e := digit_sub hd
  have lt := Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by decide) hn : 10 ^ n ≤ 10 ^ 12)
  have ev : (Exp.add (.mul (.var 42) (.lit 10)) digit).eval m l' = 10 * l' 42 + digit.eval m l' := by
    have : digit.eval m l' < 10 := digit_eval.mpr hd
    show (l' 42 * 10 % 2 ^ 64 + digit.eval m l') % 2 ^ 64 = _
    omega
  refine wp_seq (wp_set ?_)
  rw [ev]
  refine skip_ok (by rw [set_ne (by decide)]; omega) ⟨rfl, ds ++ [rd m .tx (l' 40)], ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by rw [List.length_append, List.length_singleton]; omega, at_append.mpr ⟨h.text, hq ▸ rfl, trivial⟩, ?_, ?_, fun y a b c => ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h.digit a ha
      · rw [List.mem_singleton.mp ha]; exact hd
    · cases ds with
      | nil => simp at hl
      | cons a ds => intro h1; exact absurd h1 h0
    · rw [set_same, set_ne (by decide), List.length_append, hq]; rfl
    · rw [set_ne (by decide), set_same, List.map_append, List.map_singleton, deci_snoc, h.val, e]
    · rw [set_ne a, set_ne b, h.loc y a b c]
  · cases ds with
    | nil => simp at hl
    | cons a ds => exact h0
  · rw [set_ne (by decide), set_same]

theorem digit10_ok (h : Reading m l 9 l' ds) (hp : l 40 + 10 < 2 ^ 32) (h0 : ds.head? ≠ some 48) :
    Ends Pr k digit10 (fun m' l'' => m' = m ∧ ∃ ds', Reading m l 10 l'' ds' ∧ ds'.head? ≠ some 48 ∧
      l'' 42 < 2 ^ 32) m l' := by
  refine wp_ite (fun hd => wp_seq (wp_need fun hv => ?_)) fun _ => wp_skip ⟨rfl, ds, h.mono (by decide), h0, by
    have := h.lt; omega⟩
  refine wp_mono (digit1_ok h (by decide) hp h0) fun m' l'' ⟨e, ds', R, h1, h2⟩ => ⟨e, ds', R, h1, ?_⟩
  have hd : digit.eval m l' < 10 := hd
  rcases hv with hv | ⟨hv, hv'⟩
  · have : l' 42 < 429496729 := hv
    omega
  · have : l' 42 = 429496729 := hv
    have : digit.eval m l' < 6 := hv'
    omega

theorem mod_and {a c : Nat} (hc : c < 2 ^ 64) : a % 2 ^ 64 &&& c = a &&& c := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases h : i < 64
  · simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ i)))]
    simp

theorem value_ok (h : ∀ l', l' 42 = eight (l 42) → (∀ y, y ≠ 42 → l' y = l y) → Q m l') :
    Ends Pr k value Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set (wp_set (h _ ?_ fun y hy => ?_)))))
  · simp only [set_same, Exp.eval, Nat.mod_add_mod, mod_and (show 0x00FF00FF00FF00FF < 2 ^ 64 by decide),
      mod_and (show 0x0000FFFF0000FFFF < 2 ^ 64 by decide), eight]
    omega
  · rw [set_ne hy, set_ne hy, set_ne hy]

theorem ctz_eq {a j u : Nat} (hj : j < 64) (h : a = 2 ^ j * (2 * u + 1)) : ctz a = j := by
  have t : ∀ i, a.testBit i = (decide (j ≤ i) && (2 * u + 1).testBit (i - j)) := fun i => by
    rw [h, Nat.testBit_two_pow_mul]
  have hb : a.testBit j := by rw [t]; simp
  have h0 : a % 2 ^ 64 ≠ 0 := by
    intro h0
    have := Nat.testBit_mod_two_pow a 64 j
    rw [h0, hb] at this; simp [hj] at this
  obtain ⟨c1, c2, c3⟩ := ctz_spec h0
  rcases Nat.lt_trichotomy (ctz a) j with h1 | h1 | h1
  · rw [t] at c1; simp at c1; omega
  · exact h1
  · exact absurd hb (c3 j h1)

theorem split_digits : ∀ s : List Nat, (∃ ds, s = ds ∧ ∀ a ∈ ds, IsDigit a) ∨
    ∃ ds b t, s = ds ++ b :: t ∧ (∀ a ∈ ds, IsDigit a) ∧ ¬ IsDigit b
  | [] => .inl ⟨[], rfl, by simp⟩
  | a :: s => by
    by_cases h : IsDigit a
    · rcases split_digits s with ⟨ds, rfl, h1⟩ | ⟨ds, b, t, rfl, h1, h2⟩
      · exact .inl ⟨_, rfl, by simpa [h] using h1⟩
      · exact .inr ⟨a :: ds, b, t, rfl, by simpa [h] using h1, h2⟩
    · exact .inr ⟨[], a, s, rfl, by simp, h⟩

theorem number_ok {last : Stmt} (hn : 9 ≤ n) (hr : Room (n + 1) l) {X : Nat → Prop}
    (hX : ∀ v < 10 ^ 9, X v) (hX' : ∀ v, X v → v < 2 ^ 32)
    (hlast : ∀ {l' ds}, Reading m l 9 l' ds → ds.head? ≠ some 48 →
      Ends Pr k last (fun m' l'' => m' = m ∧ ∃ ds', Reading m l n l'' ds' ∧ ds'.head? ≠ some 48 ∧ X (l'' 42)) m l') :
    Ends Pr k (number last) (fun m' l' => ∃ cs ws, (∃ v, ws = [v] ∧ natural cs = some (v, []) ∧ X v) ∧
      Step d (n + 1) m l m' l' cs ws) m l := by
  have hp := hr.pos
  have fin : ∀ {l' ds}, Reading m l n l' ds → X (l' 42) → Ends Pr k (push (.var 42)) (fun m' l' =>
      ∃ cs ws, (∃ v, ws = [v] ∧ natural cs = some (v, []) ∧ X v) ∧ Step d (n + 1) m l m' l' cs ws) m l' := by
    intro l' ds R hx
    obtain ⟨b1, b2, b3⟩ := bytes_digits R.digit
    have S : Step d n m l m l' (ds.map Char.ofNat) [] :=
      ⟨by rw [Has, b1]; exact R.text, by rw [b1]; exact R.pos, trivial, R.loc 41 (by decide) (by decide) (by decide),
        by rw [R.pos, R.loc 41 (by decide) (by decide) (by decide)]; have := R.length; omega,
        fun _ _ _ => rfl, fun y hy => R.loc y (by omega) (by omega) (by omega)⟩
    refine wp_push S hr (hX' _ hx) fun m' l'' S _ => ⟨_, _, ⟨_, rfl, ?_, hx⟩, S⟩
    show natural _ = some (l' 42, [])
    rw [R.val, ← b3]
    have hl := R.length; have hf := R.first
    cases ds with
    | nil => simp at hl
    | cons a ds =>
      by_cases ha : a = 48
      · subst ha
        have : ds = [] := by simpa using hf rfl
        subst this; decide
      · refine natural_digits b2 fun e => ha ?_
        have := R.digit a (by simp); unfold IsDigit at this
        rw [← ofNat_toNat (v := a) (.inl (by omega)), e]; rfl
  have e8 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  have r1 : rep 48 8 = 0x3030303030303030 := by decide
  have r2 : rep 6 8 = 0x0606060606060606 := by decide
  have r3 : rep 240 8 = 0xF0F0F0F0F0F0F0F0 := by decide
  have hw := word_taken (m := m) (p := l 40) (k := 8) (by omega)
  have hs := taken_at (m := m) (p := l 40) (k := 8)
  have hl := taken_length (m := m) (p := l 40) (k := 8)
  have hb := taken_lt (m := m) (p := l 40) (k := 8)
  generalize taken m (l 40) 8 = s at hw hs hl hb
  refine wp_seq (wp_set ?_)
  have v42 : (Exp.sub (.text 8 P) (.lit 0x3030303030303030)).eval m l = less 8 (lanes s) := by
    simp only [Exp.eval, P, hw, less, r1, e8]
  rw [v42]
  refine wp_seq (wp_set ?_)
  have v43 : (Exp.and (.or (.add (.var 42) (.lit 0x0606060606060606)) (.var 42))
      (.lit 0xF0F0F0F0F0F0F0F0)).eval m (set l 42 (less 8 (lanes s))) = marks 8 (less 8 (lanes s)) := by
    simp only [Exp.eval, set_same, marks, r2, r3, e8]
  rw [v43]
  refine wp_seq ?_
  have low : ∀ {ds : List Nat} {r : Nat}, (∀ a ∈ ds, IsDigit a) → 0 < ds.length →
      less 8 (lanes s) = lanes (ds.map (· - 48)) + 256 ^ ds.length * r →
      (less 8 (lanes s) % 2 ^ 8 = 0 ↔ ds.head? = some 48) := by
    intro ds r hd h0 e
    cases ds with
    | nil => simp at h0
    | cons a ds =>
      have := hd a (by simp); unfold IsDigit at this
      rw [e, List.length_cons, Nat.pow_succ, show 256 ^ ds.length * 256 * r = 256 * (256 ^ ds.length * r) by ring]
      simp only [List.map_cons, lanes, List.head?_cons, Option.some.injEq]; omega
  have small : ∀ {ds : List Nat}, (∀ a ∈ ds, IsDigit a) → ∀ a ∈ ds.map (· - 48), a < 10 := by
    intro ds hd a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := hd b hb; unfold IsDigit at this; omega
  rcases split_digits s with ⟨_, rfl, hd⟩ | ⟨ds, b, t, rfl, hd, hb'⟩
  · -- eight digits
    obtain ⟨ds, rfl⟩ : ∃ ds, ds = s := ⟨s, rfl⟩
    obtain ⟨q1, q2⟩ := scan_all hd
    rw [hl] at q1 q2
    refine wp_ite (fun _ => ?_) fun h => absurd (by simp only [Cnd.holds, Exp.eval, set_same, q1]) h
    refine wp_seq (wp_need fun h0 => wp_seq (value_ok fun l1 e1 f1 => ?_))
    have h0 : ds.head? ≠ some 48 := fun h => h0 (by
      simp only [first0, Cnd.holds, Exp.eval, set_same, set_ne (show 42 ≠ 43 by decide)]
      exact (low (r := 0) hd (by omega) (by simpa using q2)).mpr h)
    have p1 : l1 40 = l 40 := by rw [f1 _ (by decide), set_ne (by decide), set_ne (by decide)]
    refine wp_seq (skip_ok (by omega) ?_)
    have R8 : Reading m l 8 (set l1 40 (l1 40 + 8)) ds := by
      refine ⟨hd, fun h => absurd h h0, by omega, hs, by rw [set_same, p1, hl], ?_, fun y a b c => ?_⟩
      · rw [set_ne (by decide), e1, set_ne (by decide), set_same, q2]
        exact eight_deci (small hd) (by simpa using hl)
      · rw [set_ne a, f1 y b, set_ne c, set_ne b]
    refine wp_seq (wp_mono (digit1_ok R8 (by decide) (by omega) h0) ?_)
    rintro m1 l2 ⟨rfl, ds', R9, h9, -⟩
    refine wp_mono (hlast R9 h9) ?_
    rintro m1 l3 ⟨rfl, ds'', R, -, hx⟩
    exact fin R hx
  · -- fewer
    obtain ⟨⟨j, u, j1, j2, q1⟩, r, q2⟩ := scan_part hd (hb b (by simp)) hb' t
    have hl' : ds.length + 1 + t.length = 8 := by
      rw [← hl, List.length_append, List.length_cons]; omega
    rw [hl'] at q1 q2
    have hc : ctz (marks 8 (less 8 (lanes (ds ++ b :: t)))) = 8 * ds.length + j := ctz_eq (by omega) q1
    refine wp_ite (fun h => ?_) fun _ => ?_
    · simp only [Cnd.holds, Exp.eval, set_same, q1] at h
      exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)))
    refine wp_seq (wp_set ?_)
    have e3 : (Exp.shr 3 (.ctz (.var 43))).eval m (set (set l 42 (less 8 (lanes (ds ++ b :: t)))) 43
        (marks 8 (less 8 (lanes (ds ++ b :: t))))) = ds.length := by
      simp only [Exp.eval, set_same, hc]; omega
    rw [e3]
    refine wp_seq (wp_need fun h0 => wp_seq (wp_need fun h1 => wp_seq (wp_set (wp_seq (value_ok
      fun l1 e1 f1 => wp_set ?_)))))
    have h0 : ds.length ≠ 0 := by simpa only [Cnd.holds, Exp.eval, set_same] using h0
    have h1 : ds.head? = some 48 → ds.length = 1 := by
      intro h
      simp only [first0, Cnd.holds, Exp.eval, set_same, set_ne (show 42 ≠ 43 by decide)] at h1
      exact h1.resolve_left fun h1 => h1 ((low hd (by omega) q2).mpr h)
    have g : ∀ y, y ≠ 42 → y ≠ 43 → l1 y = l y := fun y a b => by
      rw [f1 y a, set_ne a, set_ne b, set_ne b, set_ne a]
    have g3 : l1 43 = ds.length := by rw [f1 _ (by decide), set_ne (by decide), set_same]
    have R7 : Reading m l 9 (set l1 40 (l 40 + ds.length)) ds := by
      refine ⟨hd, h1, by omega, (at_append.mp hs).1, set_same, ?_, fun y a b c => ?_⟩
      · rw [set_ne (by decide), e1, set_same]
        simp only [Exp.eval, set_same, set_ne (show 42 ≠ 43 by decide)]
        rw [show (64 + 2 ^ 64 - ds.length * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 % 64 = 64 - 8 * ds.length by omega, q2]
        have := eight_part (small hd) (by simp; omega) r
        rwa [List.length_map] at this
      · rw [set_ne a, g y b c]
    have e4 : (Exp.add P (.var 43)).eval m l1 = l 40 + ds.length := by
      simp only [Exp.eval, P, g3, g 40 (by decide) (by decide)]; omega
    rw [e4]
    exact fin (R7.mono hn) (hX _ (by simpa using R7.lt))

end Soulgem.Reader
