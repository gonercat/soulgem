module

public import Soulgem.Checker.Report.Tell
public import Soulgem.Statement.Claim

/-! What the text and the other cells are after the procedures that write. -/

@[expose] public section

namespace Soulgem.Report

open R

structure Procs (P : Fn → Stmt) : Prop where
  say : P .say = sayP
  digit : P .digit = digitP
  spell : P .spell = spellP
  typ : P .typ = typP
  fits : P .fits = fitsP
  same : P .same = sameP
  isword : P .isword = iswordP
  tell : P .tell = tellP
  can : P .can = canP

variable {P : Fn → Stmt} {n : Nat} {d : Nat} {m m' m'' M : Mem} {l : Loc} {Q : Mem → Loc → Prop} {bs cs : Bytes}

abbrev wp (P : Fn → Stmt) (n : Nat) (s : Stmt) (Q : Mem → Loc → Prop) (m : Mem) (l : Loc) : Prop := R.wp P (fun _ => True) n s Q m l

theorem wp_need {c : Cnd} (h : c.holds m l → Q m l) : wp P n (need c) Q m l :=
  wp_ite (fun h' => wp_skip (h h')) fun _ => wp_refuse trivial

theorem wp_when {c : Cnd} {s : Stmt} (h : c.holds m l → wp P n s Q m l) (h' : ¬ c.holds m l → Q m l) : wp P n (when c s) Q m l :=
  wp_ite h fun g => wp_skip (h' g)

def written (m : Mem) (k : Nat) : Bytes := (List.range k).map fun i => .ofNat (rd m .ou i)

/-- What the report leaves as it is, with the cells of `rs` for the first `d` binders. -/
structure Keeps (d : Nat) (m m' : Mem) : Prop where
  rest : ∀ c, c ≠ .rp → c ≠ .rs → c ≠ .ou → ∀ i, rd m' c i = rd m c i
  len : rd m .rp 0 ≤ rd m' .rp 0
  old : ∀ i < rd m .rp 0, rd m' .ou i = rd m .ou i
  free : rd m .rp 1 ≤ rd m' .rp 1
  types : ∀ t, 3 ≤ t → t < 2 ^ 32 → t < rd m .rp 1 → rd m' .rp t = rd m .rp t
  stack : ∀ i < 2 * d, rd m' .rs i = rd m .rs i

/-- The text grew by `bs`, unless it was cut. -/
structure Adds (d : Nat) (m m' : Mem) (bs : Bytes) : Prop extends Keeps d m m' where
  text : rd m' .rp 0 < CUT → written m' (rd m' .rp 0) = written m (rd m .rp 0) ++ bs

theorem Keeps.refl (d : Nat) (m : Mem) : Keeps d m m :=
  ⟨fun _ _ _ _ _ => rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem Keeps.trans (h : Keeps d m m') (h' : Keeps d m' m'') : Keeps d m m'' where
  rest c a b g i := (h'.rest c a b g i).trans (h.rest c a b g i)
  len := Nat.le_trans h.len h'.len
  old i hi := (h'.old i (Nat.lt_of_lt_of_le hi h.len)).trans (h.old i hi)
  free := Nat.le_trans h.free h'.free
  types t a c b := (h'.types t a c (Nat.lt_of_lt_of_le b h.free)).trans (h.types t a c b)
  stack i hi := (h'.stack i hi).trans (h.stack i hi)

theorem Keeps.le {d' : Nat} (h : Keeps d m m') (hd : d' ≤ d) : Keeps d' m m' := { h with stack := fun i hi => h.stack i (by omega) }

theorem Keeps.written (h : Keeps d m m') : written m' (rd m .rp 0) = written m (rd m .rp 0) :=
  List.map_congr_left fun i hi => by rw [h.old i (List.mem_range.mp hi)]

theorem Adds.trans (h : Adds d m m' bs) (h' : Adds d m' m'' cs) : Adds d m m'' (bs ++ cs) where
  toKeeps := h.toKeeps.trans h'.toKeeps
  text hc := by rw [h'.text hc, h.text (Nat.lt_of_le_of_lt h'.len hc), List.append_assoc]

/-- A step that writes no text. -/
theorem Keeps.adds (h : Keeps d m m') (e : rd m' .rp 0 = rd m .rp 0) : Adds d m m' [] := ⟨h, fun _ => by rw [e, h.written, List.append_nil]⟩

theorem Adds.refl (d : Nat) (m : Mem) : Adds d m m [] := (Keeps.refl d m).adds rfl

/-- What the report reads is as the gate saw it in `M`. -/
structure Src (M m : Mem) : Prop where
  cols : ∀ c ∈ [Col.nm, .nb, .gc, .ck, .co, .ct], ∀ i, rd m c i = rd M c i
  gl : ∀ i, 128 ≤ i → i ≤ 145 → rd m .gl i = rd M .gl i
  nd : ∀ i < 2 ^ 30, rd m .nd i = rd M .nd i

/-- `m` is a memory of the report below `d` binders. -/
structure Stage (M : Mem) (d : Nat) (m : Mem) : Prop extends Src M m where
  depth : d ≤ 2 ^ 30
  fine : 3 ≤ rd m .rp 1

theorem Src.next (h : Src M m) (k : Keeps d m m') : Src M m' where
  cols c hc i := (k.rest c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) i).trans (h.cols c hc i)
  gl i a b := (k.rest .gl (by decide) (by decide) (by decide) i).trans (h.gl i a b)
  nd i hi := (k.rest .nd (by decide) (by decide) (by decide) i).trans (h.nd i hi)

theorem Stage.next (h : Stage M d m) (k : Keeps d m m') : Stage M d m' := ⟨h.toSrc.next k, h.depth, Nat.le_trans h.fine k.free⟩

theorem rd_rp {i v j : Nat} (hv : v < 2 ^ 64) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) : rd (wr m .rp i v) .rp j = if j = i then v else rd m .rp j := by
  split
  · next e => rw [e, rd_wr_same]; exact Nat.mod_eq_of_lt hv
  · next e => exact rd_wr_ne _ _ _ (by omega)

theorem rd_rs {i v j : Nat} (hv : v < 2 ^ 32) (hi : i < 2 ^ 32) (hj : j < 2 ^ 32) : rd (wr m .rs i v) .rs j = if j = i then v else rd m .rs j := by
  split
  · next e => rw [e, rd_wr_same]; exact Nat.mod_eq_of_lt hv
  · next e => exact rd_wr_ne _ _ _ (by omega)

/-! Letters. -/

def Good (s : List Char) : Prop := s.length ≤ 8 ∧ ∀ c ∈ s, c.toNat ≠ 0 ∧ c.toNat < 256

instance (s : List Char) : Decidable (Good s) := inferInstanceAs (Decidable (_ ∧ _))

theorem pack_lt : ∀ {s : List Char} {k : Nat}, s.length ≤ k → (∀ c ∈ s, c.toNat ≠ 0 ∧ c.toNat < 256) → pack s < 256 ^ k
  | [], k, _, _ => Nat.pow_pos (by decide)
  | c :: s, k + 1, h, hc => by
    have := pack_lt (s := s) (k := k) (Nat.le_of_succ_le_succ h) fun c h => hc c (.tail _ h)
    have := hc c (.head _)
    rw [pack, Nat.pow_succ]; omega

theorem put_ok {v : Nat} (h : rd m .rp 0 < CUT) :
    Adds d m (wr (wr m .ou (rd m .rp 0) v) .rp 0 ((rd m .rp 0 + 1) % 2 ^ 64)) [.ofNat v] := by
  generalize hp : rd m .rp 0 = p at *
  generalize hm : wr (wr m .ou p v) .rp 0 _ = m'
  have : CUT = 2 ^ 31 - 1 := rfl
  have r0 : rd m' .rp 0 = p + 1 := by
    rw [← hm, rd_rp (Nat.mod_lt _ (by decide)) (by decide) (by decide), ite_eq_left rfl]; omega
  have rj : ∀ j, 0 < j → j < 2 ^ 32 → rd m' .rp j = rd m .rp j := fun j h1 h2 => by
    rw [← hm, rd_rp (Nat.mod_lt _ (by decide)) (by decide) h2, ite_eq_right (by omega)]; exact rd_wr_col (by decide) ..
  have o : ∀ i < p, rd m' .ou i = rd m .ou i := fun i hi => hm ▸ (rd_wr_col (by decide) ..).trans (rd_wr_ne _ _ _ (by omega))
  refine ⟨⟨fun c h1 _ h3 _ => hm ▸ (rd_wr_col h1 ..).trans (rd_wr_col h3 ..), by omega, fun i hi => o i (hp ▸ hi), Nat.le_of_eq (rj 1 (by decide) (by decide)).symm,
    fun t h1 h2 _ => rj t (by omega) h2, fun i _ => hm ▸ (rd_wr_col (by decide) ..).trans (rd_wr_col (by decide) ..)⟩, fun _ => ?_⟩
  rw [r0, hp, written, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · exact List.map_congr_left fun i hi => by rw [o i (List.mem_range.mp hi)]
  · rw [show rd m' .ou p = v % 2 ^ 8 from hm ▸ (rd_wr_col (by decide) ..).trans (rd_wr_same ..)]
    congr 1
    exact UInt8.toNat_inj.mp (by simp)

/-- `say`: writes the letters of `s`. -/
theorem sayP_ok {s : List Char} (h : l 0 = pack s) (hs : Good s) : wp P n sayP (fun m' _ => Adds d m m' (s.map byte)) m l := by
  refine wp_loop (fun m' l' => ∃ a b, s = a ++ b ∧ l' 0 = pack b ∧ Adds d m m' (a.map byte)) ⟨[], s, rfl, h, .refl d m⟩ ?_ ?_
  · rintro k _ m' l' ⟨a, b, rfl, h0, hA⟩ hc
    have hc : ¬ l' 0 = 0 := hc
    cases b with
    | nil => exact absurd h0 hc
    | cons c b =>
      have hb : (∀ x ∈ c :: b, x.toNat ≠ 0 ∧ x.toNat < 256) := fun x hx => hs.2 x (List.mem_append_right _ hx)
      have hl : (c :: b).length ≤ 8 := by have := hs.1; simp only [List.length_append] at this; omega
      have lt := pack_lt hl hb
      have c1 := hb c (.head _)
      rw [pack] at h0 lt
      have next : ∀ m'' l'', l'' 0 = l' 0 → Adds d m m'' ((a ++ [c]).map byte) →
          wp P k (0 ≔ .shr 8 &0) (fun m' l' => ∃ x y, a ++ c :: b = x ++ y ∧ l' 0 = pack y ∧ Adds d m m' (x.map byte)) m'' l'' :=
        fun m'' l'' e A => wp_set ⟨a ++ [c], b, by simp, by show l'' 0 / 2 ^ 8 = _; omega, A⟩
      refine wp_seq (wp_when (fun f => wp_seq (wp_set (wp_seq (wp_store (wp_store ?_))))) fun f => ?_)
      · refine next _ _ rfl ?_
        have e : UInt8.ofNat (l' 0) = byte c := UInt8.toNat_inj.mp (by simp only [byte, h0, UInt8.toNat_ofNat']; omega)
        rw [List.map_append, List.map_singleton, ← e]
        exact hA.trans (put_ok f)
      · exact next _ _ rfl ⟨hA.toKeeps, fun g => absurd g f⟩
  · rintro m' l' ⟨a, b, rfl, h0, hA⟩ hc
    have hc : ¬ ¬ l' 0 = 0 := hc
    cases b with
    | nil => rw [List.append_nil]; exact hA
    | cons c b =>
      have := hs.2 c (List.mem_append_right _ (.head _))
      rw [pack] at h0; omega

variable (hP : Procs P)
include hP

theorem wp_put {s : List Char} {e : Exp} {x : Nat} (_ : Stage M d m) (hs : Good s) (he : e.eval m l = pack s)
    (h : ∀ m' v, Adds d m m' (s.map byte) → Q m' (R.set l x v)) : wp P n (.call x .say [e]) Q m l :=
  wp_call fun k _ => by rw [hP.say]; exact wp_mono (sayP_ok he hs) fun m' l' a => h m' _ a

theorem wp_say {s : String} (H : Stage M d m) (h : ∀ m' v, Adds d m m' (s.toList.map byte) → Q m' (R.set l 15 v))
    (hs : Good s.toList := by decide) : wp P n (say s) Q m l := wp_put hP H hs rfl h

/-- One byte. -/
theorem wp_byte {v : Nat} {e : Exp} {x : Nat} (H : Stage M d m) (he : e.eval m l = v) (h0 : v ≠ 0) (h1 : v < 256)
    (h : ∀ m' w, Adds d m m' [.ofNat v] → Q m' (R.set l x w)) : wp P n (.call x .say [e]) Q m l := by
  have c : (Char.ofNat v).toNat = v := (by decide +kernel : ∀ v < 256, (Char.ofNat v).toNat = v) v h1
  refine wp_put hP (s := [Char.ofNat v]) H ⟨by simp, by simp [c, h0, h1]⟩ (by rw [he]; simp [pack, c]) fun m' w a => h m' w ?_
  simpa [byte, c] using a

/-! Numbers and names. -/

omit hP in
theorem digits_low {k : Nat} (h : k < 10) : digits k = [.ofNat (48 + k)] := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rw [digits, Nat.toList_repr, Nat.toDigits_of_lt_base h, List.map_singleton]
  congr 1
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [congrArg byte (Nat.digitChar_eq_zero.mpr rfl), congrArg byte (Nat.digitChar_eq_one.mpr rfl),
    congrArg byte (Nat.digitChar_eq_two.mpr rfl), congrArg byte (Nat.digitChar_eq_three.mpr rfl),
    congrArg byte (Nat.digitChar_eq_four.mpr rfl), congrArg byte (Nat.digitChar_eq_five.mpr rfl),
    congrArg byte (Nat.digitChar_eq_six.mpr rfl), congrArg byte (Nat.digitChar_eq_seven.mpr rfl),
    congrArg byte (Nat.digitChar_eq_eight.mpr rfl), congrArg byte (Nat.digitChar_eq_nine.mpr rfl)]

omit hP in
theorem digits_step {q d : Nat} (hq : 0 < q) (hd : d < 10) : digits (10 * q + d) = digits q ++ [.ofNat (48 + d)] := by
  rw [← digits_low hd]
  simp only [digits, Nat.toList_repr, ← List.map_append, Nat.toDigits_append_toDigits (b := 10) (by decide) hq hd]

theorem digitP_ok {p : Nat} (H : Stage M d m) (h1 : l 1 = p) (hp : 0 < p) (h0 : l 0 < 2 ^ 64) :
    wp P n digitP (fun m' l' => Adds d m m' (digits (l 0 / p)) ∧ l' 0 = l 0 % p) m l := by
  induction n using Nat.strongRecOn generalizing m l p with
  | _ n ih =>
  generalize hx : l 0 = x at *
  refine wp_seq (wp_need fun g => ?_)
  have g : l 1 < 2 ^ 60 := g
  have e10 : (Exp.mul #10 &1).eval m l = 10 * p := by show 10 * l 1 % 2 ^ 64 = _; omega
  have rest : ∀ m1 l1 y cs, l1 0 = y → l1 1 = p → y < 10 * p → y % p = x % p → Adds d m m1 cs →
      digits (x / p) = cs ++ [.ofNat (48 + y / p)] →
      wp P n (2 ≔ #48 ;; .loop (.not (&0 ≺ &1)) (0 ≔ &0 ⊟ &1 ;; 2 ≔ &2 ⊞ #1) ;; .call 15 .say [&2])
        (fun m' l' => Adds d m m' (digits (x / p)) ∧ l' 0 = x % p) m1 l1 := fun m1 l1 y cs a0 a1 hy hm A hd => by
    refine wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m1 ∧ l' 1 = p ∧ ∃ j, l' 0 + j * p = y ∧ l' 2 = 48 + j)
      ⟨rfl, a1, 0, by rw [Nat.zero_mul]; exact a0, rfl⟩ ?_ ?_)))
    · rintro k _ m' l' ⟨e1, b1, j, b2, b3⟩ hc
      have hc : ¬ l' 0 < l' 1 := hc
      have hj : j < 10 := Nat.lt_of_mul_lt_mul_right (a := p) (by omega)
      have hs : (j + 1) * p = j * p + p := Nat.succ_mul j p
      have e : (&0 ⊟ &1).eval m' l' = l' 0 - p := by simp only [Exp.eval]; omega
      refine wp_seq (wp_set (wp_set ⟨e1, b1, j + 1, ?_, ?_⟩))
      · rw [e]; show l' 0 - p + (j + 1) * p = y; omega
      · show (l' 2 + 1) % 2 ^ 64 = _; omega
    · rintro _ l' ⟨rfl, b1, j, b2, b3⟩ hc
      have hc : ¬ ¬ l' 0 < l' 1 := hc
      have hl : l' 0 < p := by omega
      have hj : y / p = j := by rw [← b2, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hl, Nat.zero_add]
      have hj' : j < 10 := hj ▸ Nat.div_lt_of_lt_mul (by omega)
      refine wp_byte hP (v := 48 + j) (H.next A.toKeeps) b3 (by omega) (by omega) fun m2 w B => ⟨?_, ?_⟩
      · rw [hd, hj]; exact A.trans B
      · show l' 0 = _
        rw [← hm, ← b2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  refine wp_seq (wp_when (fun c => wp_call fun k hk => ?_) fun c => ?_)
  · have c : ¬ l 0 < (Exp.mul #10 &1).eval m l := c
    rw [e10, hx] at c
    rw [hP.digit]
    refine wp_mono (ih k hk (l := R.args [l 0, (Exp.mul #10 &1).eval m l]) H e10 (by omega) (by show l 0 < _; omega)) fun m1 l1 ⟨A, e⟩ => ?_
    have e : l1 0 = l 0 % (10 * p) := e
    have A : Adds d m m1 (digits (l 0 / (10 * p))) := A
    rw [hx] at e A
    refine rest m1 (R.set l 0 (l1 0)) (l1 0) _ rfl h1 (by rw [e]; exact Nat.mod_lt _ (by omega)) (by rw [e, Nat.mod_mul_left_mod]) A ?_
    have q : x / (10 * p) = x / p / 10 := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    have r : x % (10 * p) / p = x / p % 10 := by rw [Nat.mul_comm, Nat.mod_mul_right_div_self]
    have t : 10 ≤ x / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
    rw [e, r, q, ← digits_step (by omega) (Nat.mod_lt _ (by decide))]
    congr 1; omega
  · have c : ¬ ¬ l 0 < (Exp.mul #10 &1).eval m l := c
    rw [e10, hx] at c
    exact rest m l x [] hx h1 (by omega) rfl (.refl d m) (digits_low (Nat.div_lt_of_lt_mul (by omega)))

theorem wp_num {e : Exp} (H : Stage M d m) (he : e.eval m l < 2 ^ 64)
    (h : ∀ m' v, Adds d m m' (digits (e.eval m l)) → Q m' (R.set l 15 v)) : wp P n (num e) Q m l :=
  wp_call fun k _ => by
    rw [hP.digit]
    refine wp_mono (digitP_ok hP (p := 1) (l := R.args [e.eval m l, 1]) H rfl (by decide) he) fun m' l' ⟨a, _⟩ => h m' _ ?_
    simpa [R.args] using a

def bytesAt (m : Mem) (a k : Nat) : Bytes := (List.range k).map fun i => .ofNat (rd m .nb (a + i))

/-- The row `w` of `nm` holds the name. -/
inductive Spelled (m : Mem) : Nat → Name → Prop
  | anonymous {w} : rd m .nm (4 * w) = 0 → Spelled m w .anonymous
  | str {w p} {s : String} : rd m .nm (4 * w) = 1 → Spelled m (rd m .nm (4 * w + 1)) p →
      s.toByteArray.data.toList = bytesAt m (rd m .nm (4 * w + 2)) (rd m .nm (4 * w + 3)) → Spelled m w (.str p s)
  | num {w p} : rd m .nm (4 * w) = 2 → Spelled m (rd m .nm (4 * w + 1)) p → Spelled m w (.num p (rd m .nm (4 * w + 2)))

omit hP in
theorem rd_congr (m : Mem) (c : Col) {i j : Nat} (h : i % 2 ^ 32 = j % 2 ^ 32) : rd m c i = rd m c j := by unfold rd; rw [h]

omit hP in
theorem nameCell_eval {k : Nat} (hk : k < 4) : (nameCell k).eval m l = rd m .nm (4 * l 0 + k) :=
  rd_congr _ _ (by show ((l 0 * 2 ^ 2 % 2 ^ 64 + k) % 2 ^ 64) % 2 ^ 32 = _; omega)

omit hP in
theorem wp_hexE {x : Nat} {d : Exp} (hd : d.eval m l < 16) (h : Q m (R.set l x (if d.eval m l < 10 then 48 + d.eval m l else 55 + d.eval m l))) :
    wp P n (hexE x d) Q m l := by
  refine wp_ite (fun c => wp_set ?_) fun c => wp_set ?_
  · have c : d.eval m l < 10 := c
    rw [ite_eq_left c] at h
    rwa [show (d ⊞ #48).eval m l = 48 + d.eval m l by show (d.eval m l + 48) % 2 ^ 64 = _; omega]
  · have c : ¬ d.eval m l < 10 := c
    rw [ite_eq_right c] at h
    rwa [show (d ⊞ #55).eval m l = 55 + d.eval m l by show (d.eval m l + 55) % 2 ^ 64 = _; omega]

theorem spellP_ok {M : Mem} {a : Name} (h : Spelled M (l 0) a) (H : Stage M d m) :
    wp P n spellP (fun m' _ => Adds d m m' (shownName a)) m l := by
  induction n using Nat.strongRecOn generalizing m l a with
  | _ n ih =>
  have nm : ∀ {m'}, Stage M d m' → ∀ i, rd m' .nm i = rd M .nm i := fun h i => h.cols .nm (by decide) i
  have cell : ∀ {m' : Mem} {l' : Loc} {k : Nat}, Stage M d m' → k < 4 → l' 0 = l 0 → (nameCell k).eval m' l' = rd M .nm (4 * l 0 + k) :=
    fun a b c => by rw [nameCell_eval b, nm a, c]
  refine wp_when (fun c => ?_) fun c => ?_
  · have c : ¬ (nameCell 0).eval m l = 0 := c
    rw [cell H (by decide) rfl] at c
    have up : ∀ {p} {Q : Mem → Loc → Prop}, Spelled M (rd M .nm (4 * l 0 + 1)) p → (∀ m' v, Adds d m m' (shownName p) → Q m' (R.set l 15 v)) →
        wp P n (.call 15 .spell [nameCell 1]) Q m l := fun hp h => wp_call fun k hk => by
      rw [hP.spell]
      refine wp_mono (ih k hk (l := R.args [(nameCell 1).eval m l]) (by rw [← cell H (by decide) rfl] at hp; exact hp) H) fun m' l' a => h m' _ a
    cases h with
    | anonymous h => exact absurd h c
    | num h hp =>
      refine wp_seq (up hp fun m1 v A => wp_ite (fun g => ?_) fun _ => ?_)
      · have g : (nameCell 0).eval m1 _ = 1 := g
        rw [cell (l' := R.set l 15 v) (H.next A.toKeeps) (by decide) rfl] at g; exact absurd (h.symm.trans g) (by decide)
      · refine wp_seq (wp_say hP (H.next A.toKeeps) fun m2 v2 B => ?_)
        have e : (nameCell 2).eval m2 (R.set (R.set l 15 v) 15 v2) = rd M .nm (4 * l 0 + 2) := cell ((H.next A.toKeeps).next B.toKeeps) (by decide) rfl
        refine wp_num hP ((H.next A.toKeeps).next B.toKeeps) (by rw [e]; exact Nat.lt_of_lt_of_le (rd_lt M .nm _) (by decide)) fun m3 v3 C => ?_
        rw [e] at C
        rw [shownName, show ∀ x : Bytes, 35 :: x = [35] ++ x from fun _ => rfl, ← List.append_assoc]
        exact (A.trans B).trans C
    | @str _ p s h hp hs =>
      refine wp_seq (up hp fun m1 v A => wp_ite (fun _ => ?_) fun g => ?_)
      · refine wp_seq (wp_say hP (H.next A.toKeeps) fun m2 v2 B => wp_seq (wp_set (wp_seq (wp_set ?_))))
        have M2 := (H.next A.toKeeps).next B.toKeeps
        have K2 := A.trans B
        rw [cell (l' := R.set (R.set l 15 v) 15 v2) M2 (by decide) rfl]
        rw [shownName, show ∀ x : Bytes, 46 :: x = [46] ++ x from fun _ => rfl, ← List.append_assoc, hs]
        generalize ha : rd M .nm (4 * l 0 + 2) = a at *
        generalize hk : rd M .nm (4 * l 0 + 3) = k at *
        have la : a < 2 ^ 32 := ha ▸ rd_lt ..
        have lk : k < 2 ^ 32 := hk ▸ rd_lt ..
        refine wp_loop (fun m' l' => l' 0 = l 0 ∧ l' 1 = a ∧ l' 2 ≤ k ∧ Adds d m m' ((shownName p ++ [46]) ++ (bytesAt M a (l' 2)).flatMap shownByte))
          ⟨rfl, rfl, Nat.zero_le _, by rw [← List.append_nil (shownName p ++ _)] at K2; exact K2⟩ ?_ ?_
        · rintro j _ m' l' ⟨b0, b1, b2, D⟩ hc
          have M' := H.next D.toKeeps
          have hc : l' 2 < (nameCell 3).eval m' l' := hc
          rw [cell M' (by decide) b0, hk] at hc
          refine wp_seq (wp_set ?_)
          have ev : (L .nb (&1 ⊞ &2)).eval m' l' = rd M .nb (a + l' 2) :=
            (M'.cols .nb (by decide) _).trans (rd_congr _ _ (by show (l' 1 + l' 2) % 2 ^ 64 % 2 ^ 32 = _; omega))
          rw [ev]
          have lc : rd M .nb (a + l' 2) < 2 ^ 8 := rd_lt ..
          have next : ∀ m'' l'', l'' 0 = l' 0 → l'' 1 = l' 1 → l'' 2 = l' 2 → Adds d m' m'' (shownByte (.ofNat (rd M .nb (a + l' 2)))) →
              wp P j (2 ≔ &2 ⊞ #1) (fun m' l' => l' 0 = l 0 ∧ l' 1 = a ∧ l' 2 ≤ k ∧ Adds d m m' ((shownName p ++ [46]) ++ (bytesAt M a (l' 2)).flatMap shownByte)) m'' l'' :=
            fun m'' l'' e0 e1 e2 A => wp_set (by
              have e : (&2 ⊞ #1).eval m'' l'' = l' 2 + 1 := by show (l'' 2 + 1) % 2 ^ 64 = _; omega
              rw [e]
              refine ⟨e0.trans b0, e1.trans b1, hc, ?_⟩
              show Adds d m m'' ((shownName p ++ [46]) ++ (bytesAt M a (l' 2 + 1)).flatMap shownByte)
              rw [bytesAt, List.range_succ, List.map_append, List.flatMap_append, ← List.append_assoc]
              exact D.trans (by simpa using A))
          generalize rd M .nb (a + l' 2) = c at *
          have hu : (UInt8.ofNat c).toNat = c := by simp only [UInt8.toNat_ofNat']; omega
          refine wp_seq (wp_ite (fun g => ?_) fun g => ?_)
          · have g : ¬ c < 33 ∧ c < 127 ∧ ¬ c = 35 ∧ ¬ c = 37 ∧ ¬ c = 46 := g
            refine wp_byte hP (v := c) M' rfl (by omega) (by omega) fun m3 w E => next _ _ rfl rfl rfl ?_
            rwa [shownByte, hu, ite_eq_left (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
          · have g : ¬ (¬ c < 33 ∧ c < 127 ∧ ¬ c = 35 ∧ ¬ c = 37 ∧ ¬ c = 46) := g
            refine wp_seq (wp_hexE (by show c / 2 ^ 4 < 16; omega) (wp_seq (wp_hexE (by show c % 2 ^ 4 < 16; omega) ?_)))
            refine wp_seq (wp_say hP M' fun m3 v3 E1 => ?_)
            have F := M'.next E1.toKeeps
            refine wp_seq (wp_byte hP (v := if c / 16 < 10 then 48 + c / 16 else 55 + c / 16) F rfl (by split <;> omega) (by split <;> omega) fun m4 v4 E2 => ?_)
            have F := F.next E2.toKeeps
            refine wp_byte hP (v := if c % 16 < 10 then 48 + c % 16 else 55 + c % 16) F rfl (by split <;> omega) (by split <;> omega) fun m5 v5 E3 =>
              next _ _ rfl rfl rfl ?_
            rw [shownByte, hu, ite_eq_right (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
            exact (E1.trans E2).trans E3
        · rintro m' l' ⟨b0, b1, b2, D⟩ hc
          have hc : ¬ l' 2 < (nameCell 3).eval m' l' := hc
          rw [cell (H.next D.toKeeps) (by decide) b0, hk] at hc
          rw [show l' 2 = k by omega] at D
          exact D
      · have g : ¬ (nameCell 0).eval m1 _ = 1 := g
        rw [cell (l' := R.set l 15 v) (H.next A.toKeeps) (by decide) rfl] at g; exact absurd h g
  · have c : ¬ ¬ (nameCell 0).eval m l = 0 := c
    rw [cell H (by decide) rfl] at c
    cases h with
    | anonymous => exact .refl d m
    | str h | num h => exact absurd (fun e => by rw [Nat.add_zero, h] at e; cases e) c

end Soulgem.Report
