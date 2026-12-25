module

public import Soulgem.Checker.Read.Texts

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m m0 m' : Mem} {l l' : Loc} {F n0 : Nat} {τ : State} {f : Nat → Nat} {ws : List Nat} {M : Mem}
  {Q : Mem → Loc → Prop}

def nmCell (j : Nat) : Exp := .load .nm (.add (.shl 2 (nameRow (x 33))) (c j))

def nameHead (kind p : Nat) : Cnd :=
  .and (.and (.eq (nameRow (.add (x 33) (c 1))) (.add (nameRow (x 33)) (c 1))) (.not (.lt (.load .gl (c 144)) (nameRow (x 33)))))
    (.and (.eq (nmCell 0) (c kind)) (.and (frozen (nameNo (out p))) (.eq (nmCell 1) (nameRow (out p)))))

def nameLine (kind p : Nat) (s : Stmt) : Stmt :=
  need (.and (.eq (out 0) (x 33)) (.lt (out p) (x 33))) ;;
  .ite (frozen (nameNo (x 33))) (need (nameHead kind p) ;; s) (need (.eq (nameRow (.add (x 33) (c 1))) (nameRow (x 33)))) ;;
  .set 33 (.add (x 33) (c 1))

theorem nameLine_ok {kind p i u : Nat} {s : Stmt} {T : Name} {key : String} {v : Json} (G : Good M m0 F n0 τ m l) (a0 : rd m .dg 0 = i)
    (hi : i < 10 ^ 9) (ap : rd m .dg p = u)
    (hs : i = l 33 → u < i → HasRow m u → nameAt m i < 2 ^ 31 → rd m .nm (4 * nameAt m i) = kind →
      rd m .nm (4 * nameAt m i + 1) = nameAt m u → nameAt m u < nameAt m i →
      (∀ j < 4, (nmCell j).eval m l = rd m .nm (4 * nameAt m i + j)) →
      Ends Pr k s (fun m' l' => m' = m ∧ (∀ y < 43, l' y = l y) ∧ nameOf m (nameAt m i) = T ∧ NameOk m (nameAt m i)) m l)
    (hr : ∀ U, τ.names[u]? = some U → ∃ T', τ.readName key v = some T' ∧ (HasRow m u → U = nameOf m (nameAt m u) → HasRow m i → T' = T)) :
    Ends Pr k (nameLine kind p s) (fun m' l' => ∃ τ', τ.line (.obj [("in", .num i), (key, v)]) = some τ' ∧
      Good M m0 F n0 τ' m' l' ∧ Same l l') m l := by
  refine wp_seq (wp_need fun ⟨g1, g2⟩ => ?_)
  have g1 : rd m .dg 0 = l 33 := g1
  have g2 : rd m .dg p < l 33 := g2
  have e : i = l 33 := a0.symm.trans g1
  rw [ap, ← e] at g2
  have H := G.names.like G.nodes.like
  have few := H.few
  rw [← e] at H few
  have L := G.nodes.like
  have hn : i ∉ τ.names := fun h => by
    have := (H.some_ i).mp (Std.HashMap.isSome_getElem?_iff_mem.mpr h); omega
  have ev := nameNo_eval (m := m) (l := l) (e := x 33) e.symm (by omega)
  have ew := (nameNo_eval (m := m) (l := l) (e := .add (x 33) (c 1)) (v := i + 1) (by simp only [x, c, Exp.eval]; omega) (by omega)).2
  have cells : nameAt m i < 2 ^ 31 → ∀ j < 4, (nmCell j).eval m l = rd m .nm (4 * nameAt m i + j) := fun lt j hj => by
    show rd m .nm (((nameRow (x 33)).eval m l * 2 ^ 2 % 2 ^ 64 + j) % 2 ^ 64) = _
    rw [ev.2]; congr 1; omega
  obtain ⟨U, hU⟩ := Option.isSome_iff_exists.mp ((H.some_ u).mpr g2)
  obtain ⟨T', r1, r2⟩ := hr U hU
  have fin : ∀ l1, (∀ y < 43, l1 y = l y) → Names m (τ.names.insert i T') (i + 1) →
      Ends Pr k (.set 33 (.add (x 33) (c 1))) (fun m' l' => ∃ τ', τ.line (.obj [("in", .num i), (key, v)]) = some τ' ∧
        Good M m0 F n0 τ' m' l' ∧ Same l l') m l1 := by
    intro l1 o1 H'
    refine wp_set ?_
    have q : (Exp.add (x 33) (c 1)).eval m l1 = i + 1 := by simp only [x, c, Exp.eval, o1 33 (by decide)]; omega
    rw [q]
    have o : ∀ y, y ≠ 33 → y < 43 → set l1 33 (i + 1) y = l y := fun y h h' => (set_ne h).trans (o1 y h')
    refine ⟨{ τ with names := τ.names.insert i T' }, by simp [State.line, State.entry, r1, Json.nat?, hn],
      ⟨?_, by rw [set_same]; exact H'.like L.symm, by rw [o _ (by decide) (by decide)]; exact G.levels, by rw [o _ (by decide) (by decide)]; exact G.bounds,
        by rw [o _ (by decide) (by decide)]; exact G.levelsOk, by rw [o _ (by decide) (by decide)]; exact G.decls, G.like⟩, fun y hy => o y (by omega) (by omega)⟩
    have := G.nodes.frame (m' := m) (l' := set l1 33 (i + 1)) (fun _ _ _ => rfl)
      ⟨o _ (by decide) (by decide), o _ (by decide) (by decide), o _ (by decide) (by decide)⟩
    exact ⟨this.first, this.few, this.dense, this.kept, this.low, this.own, this.blank, this.ids, this.old, this.next⟩
  refine wp_seq (wp_ite (fun g => ?_) fun g => wp_need fun h => ?_)
  · have hrow := ev.1.mp g
    refine wp_seq (wp_need fun ⟨⟨h1, h2⟩, h3, h4, h5⟩ => ?_)
    have eu := nameNo_eval (m := m) (l := l) (e := out p) ap (by omega)
    have h4 := eu.1.mp h4
    have lt : nameAt m i < 2 ^ 31 := by omega
    have h1 : (nameRow (.add (x 33) (c 1))).eval m l = ((nameRow (x 33)).eval m l + 1) % 2 ^ 64 := h1
    rw [ew, ev.2, Nat.mod_eq_of_lt (by omega)] at h1
    have h2 : ¬ lastName m < (nameRow (x 33)).eval m l := h2
    rw [ev.2] at h2
    have h3 : (nmCell 0).eval m l = kind := h3
    have h5 : (nmCell 1).eval m l = (nameRow (out p)).eval m l := h5
    rw [cells lt 0 (by decide)] at h3
    rw [cells lt 1 (by decide), eu.2] at h5
    refine wp_mono (hs e g2 h4 lt h3 h5 (H.row u g2 h4).1 (cells lt)) ?_
    have same := r2 h4 (Option.some.inj (hU.symm.trans (H.row u g2 h4).2)) hrow
    rintro m' l1 ⟨e', o1, h6, h7⟩
    subst e'
    exact fin l1 o1 (H.next hi (.inl ⟨hrow, h1, by omega, same ▸ h6, h7⟩))
  · have h : (nameRow (.add (x 33) (c 1))).eval m l = (nameRow (x 33)).eval m l := h
    rw [ew, ev.2] at h
    exact fin l (fun _ _ => rfl) (H.next hi (.inr ⟨fun q => g (ev.1.mpr q), h⟩))

def numNameT : Tm := .obj (.more "in".toList .num (.last "num".toList (.obj (.more "i".toList .wide
  (.last "pre".toList .num)))))
def numNameB : Stmt := nameLine 2 2 (need (.eq (nmCell 2) (out 1)))

theorem Enc.wide_iff {j} (h : Enc f .wide ws j) : ∃ w : Nat, ws = [w] ∧ j = .num w := by
  cases h with | wide h => exact ⟨_, rfl, rfl⟩

theorem numName_body : Body numNameT numNameB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, hE, rfl⟩ := h2.last_iff
  obtain ⟨_, rfl, u1⟩ := hE.obj_iff
  obtain ⟨_, _, _, _, rfl, h3, u2, rfl⟩ := u1.more_iff
  obtain ⟨_, h4, rfl⟩ := u2.last_iff
  obtain ⟨v, rfl, rfl⟩ := h3.wide_iff
  obtain ⟨p, rfl, rfl, hp⟩ := h4.num_iff
  obtain ⟨a0, a1, a2, _⟩ := A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2
  simp only [String.ofList_toList]
  refine nameLine_ok (T := .num (nameOf m (nameAt m p)) v) G a0 hi a2 (fun e _ _ _ h6 h7 h8 cs => wp_need fun g => ?_) fun U hU => ?_
  · have w2 : (nmCell 2).eval m l = rd m .dg 1 := g
    rw [cs 2 (by decide), a1] at w2
    refine ⟨rfl, fun _ _ => rfl, ?_, .inr h6, by rw [h7]; exact h8⟩
    rw [nameOf]; simp only [h6, h7, w2, ite_eq_left h8]; rfl
  · have e : Json.fields ["pre", "i"] (.obj [("i", .num v), ("pre", .num p)]) = some [.num p, .num v] := rfl
    exact ⟨.num U v, by simp [State.readName, e, State.name, Json.nat?, hU], fun _ h _ => by rw [h]⟩

theorem Enc.str_iff {j} (h : Enc f .str ws j) :
    ∃ (a n : Nat) (s : String), ws = [a, n] ∧ j = .str s ∧ IsStr f a n s := by
  cases h with | str h => exact ⟨_, _, _, rfl, rfl, h⟩

theorem bytesOf_eq : ∀ (R : List Nat) b, At (rd m .nb) b R → bytesOf m b R.length = R.map UInt8.ofNat
  | [], _, _ => rfl
  | r :: R, b, ⟨h1, h2⟩ => by
    rw [List.map_cons, ← bytesOf_eq R _ h2]
    simp only [bytesOf, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero, h1]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 i]

theorem text_of {b n : Nat} {R : List Nat} {s : String} (h : At (rd m .nb) b R)
    (hs : R.map UInt8.ofNat = s.toByteArray.data.toList) (hn : n = R.length) :
    String.fromUTF8? ⟨(bytesOf m b n).toArray⟩ = some s ∧ textOf m b n = s := by
  subst hn
  have q : String.fromUTF8? ⟨(bytesOf m b R.length).toArray⟩ = some s := by
    rw [bytesOf_eq R b h, hs, Array.toArray_toList]
    show String.fromUTF8? s.toByteArray = some s
    rw [String.fromUTF8?, dite_eq_left s.isValidUTF8]
    rfl
  exact ⟨q, by rw [textOf, q]; rfl⟩

def textIs (C : Col) (a n : Exp) : Stmt :=
  .set 43 a ;; .set 44 (.add a n) ;; .set 45 (x 47) ;; sameText C ;;
  need (.eq (x 45) (.add (x 47) (x 48)))

structure TextAt (C : Col) (ea en : Exp) (m : Mem) (s : String) : Prop where
  size : ∀ m i, rd m C i < 2 ^ 32
  at_ : ∃ u n, (∀ l, ea.eval m l = u ∧ en.eval m l = n) ∧ u < 2 ^ 32 ∧ n < 2 ^ 32 ∧ IsStr (rd m C) u n s

theorem textIs_ok {C : Col} {ea en : Exp} {b d : Nat} {s : String} (T : TextAt C ea en m s) (hb : l 47 = b) (hd : l 48 = d) (h1 : b < 2 ^ 32) (h2 : d < 2 ^ 32)
    (h : ∀ l', (∀ y, y < 43 ∨ 46 < y → l' y = l y) →
      String.fromUTF8? ⟨(bytesOf m b d).toArray⟩ = some s ∧ textOf m b d = s → Q m l') :
    Ends Pr k (textIs C ea en) Q m l := by
  obtain ⟨hC, u, n, he, b1, b2, hs⟩ := T
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))
  simp only [x, Exp.eval, (he _).1, (he _).2, set_ne (show 47 ≠ 44 by decide), set_ne (show 47 ≠ 43 by decide), hb]
  rw [Nat.mod_eq_of_lt (a := u + n) (by omega)]
  refine sameText_ok hC (b := b) hs (by simp [R.set]) (by simp [R.set]) (by simp [R.set]) (by omega) h1
    fun l' R o e1 e0 e2 e3 => wp_need fun g => ?_
  have o' : ∀ y, y < 43 ∨ 46 < y → l' y = l y := fun y hy => by
    rw [o y (by omega), set_ne (by omega), set_ne (by omega), set_ne (by omega)]
  have g : l' 45 = (l' 47 + l' 48) % 2 ^ 64 := g
  rw [o' 47 (by decide), o' 48 (by decide), hb, hd, e1] at g
  exact h l' o' (text_of e2 e3 (by omega))

def strNameT : Tm := .obj (.more "in".toList .num (.last "str".toList (.obj (.more "pre".toList .num
  (.last "str".toList .str)))))
def strNameB (C : Col) (a n : Exp) : Stmt := nameLine 1 1 (.set 47 (nmCell 2) ;; .set 48 (nmCell 3) ;; textIs C a n)

theorem strName_ok {C : Col} {ea en : Exp} {i p : Nat} {s : String} (a0 : rd m .dg 0 = i) (a1 : rd m .dg 1 = p) (hi : i < 10 ^ 9)
    (T : TextAt C ea en m s) (G : Good M m0 F n0 τ m l) : Ends Pr k (strNameB C ea en) (fun m' l' =>
      ∃ τ', τ.line (.obj [("in", .num i), ("str", .obj [("pre", .num p), ("str", .str s)])]) = some τ' ∧ Good M m0 F n0 τ' m' l' ∧ Same l l') m l := by
  refine nameLine_ok (T := .str (nameOf m (nameAt m p)) s) G a0 hi a1 (fun e _ _ lt h6 h7 h8 cs => wp_seq (wp_set (wp_seq (wp_set ?_)))) fun U hU => ?_
  · have q3 : (nmCell 3).eval m (set l 47 ((nmCell 2).eval m l)) = rd m .nm (4 * nameAt m i + 3) := by
      rw [← cs 3 (by decide)]
      simp only [nmCell, nameRow, nameNo, place, x, c, Exp.eval, set_ne (show 33 ≠ 47 by decide)]
    rw [q3, cs 2 (by decide)]
    refine textIs_ok (b := rd m .nm (4 * nameAt m i + 2)) (d := rd m .nm (4 * nameAt m i + 3)) T (by simp [R.set]) set_same
      (rd_lt m .nm _) (rd_lt m .nm _) fun l1 o1 ⟨t1, t2⟩ => ?_
    refine ⟨rfl, fun y hy => by rw [o1 y (by omega), set_ne (by omega), set_ne (by omega)], ?_, .inl ⟨h6, by rw [t1]; rfl⟩, by rw [h7]; exact h8⟩
    rw [nameOf]; simp only [h6, h7, t2, ite_eq_left h8]; rfl
  · have e : Json.fields ["pre", "str"] (.obj [("pre", .num p), ("str", .str s)]) = some [.num p, .str s] := rfl
    exact ⟨.str U s, by simp [State.readName, e, State.name, Json.nat?, Json.str?, hU], fun _ h _ => by rw [h]⟩

theorem TextAt.tx {a u n : Nat} {s : String} (ha : rd m .dg a = u) (hn : rd m .dg (a + 1) = n) (hs : IsStr (rd m .tx) u n s) :
    TextAt .tx (out a) (out (a + 1)) m s :=
  ⟨fun m i => Nat.lt_trans (byte_lt m i) (by decide), u, n, fun _ => ⟨ha, hn⟩, ha ▸ rd_lt m .dg _, hn ▸ rd_lt m .dg _, hs⟩

theorem TextAt.dg {a : Nat} {ds : List Char} (ha : a + 1 < 2 ^ 32) (h : At (rd m .dg) a ((bytes (spell ds)).length :: bytes (spell ds))) :
    TextAt .dg (c (a + 1)) (out a) m (.ofList ds) :=
  ⟨fun m i => rd_lt m .dg i, a + 1, _, fun _ => ⟨rfl, h.1⟩, ha, by rw [← h.1]; exact rd_lt m .dg _, ds, h.2, rfl, rfl⟩

theorem Enc.text_iff {f ws j} (h : Enc f .text ws j) : ∃ ds, ws = (bytes (spell ds)).length :: bytes (spell ds) ∧ j = .str (.ofList ds) := by
  cases h with | text => exact ⟨_, rfl, rfl⟩

theorem strName_body : Body strNameT (strNameB .tx (out 2) (out 3)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, hE, rfl⟩ := h2.last_iff
  obtain ⟨_, rfl, u1⟩ := hE.obj_iff
  obtain ⟨_, _, _, _, rfl, h3, u2, rfl⟩ := u1.more_iff
  obtain ⟨_, h4, rfl⟩ := u2.last_iff
  obtain ⟨p, rfl, rfl, hp⟩ := h3.num_iff
  obtain ⟨a, n, s, rfl, rfl, hs⟩ := h4.str_iff
  obtain ⟨a0, a1, a2, a3, _⟩ := A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2 a3
  simp only [String.ofList_toList]
  exact strName_ok a0 a1 hi (.tx a2 a3 hs) G

def strNameT' : Tm := .obj (.more "in".toList .num (.last "str".toList (.obj (.more "pre".toList .num
  (.last "str".toList .text)))))

theorem strName_body' : Body strNameT' (strNameB .dg (c 3) (out 2)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, hE, rfl⟩ := h2.last_iff
  obtain ⟨_, rfl, u1⟩ := hE.obj_iff
  obtain ⟨_, _, _, _, rfl, h3, u2, rfl⟩ := u1.more_iff
  obtain ⟨_, h4, rfl⟩ := u2.last_iff
  obtain ⟨p, rfl, rfl, hp⟩ := h3.num_iff
  obtain ⟨ds, rfl, rfl⟩ := h4.text_iff
  obtain ⟨a0, a1, a2⟩ := A
  simp only [String.ofList_toList]
  exact strName_ok a0 a1 hi (.dg (by decide) a2) G

def strT : Tm := .obj (.more "ie".toList .num (.last "strVal".toList .str))
def strB (C : Col) (a n : Exp) : Stmt :=
  need (isNext 0) ;; .set 49 (.load .nd (x 32)) ;; need (.eq (.shr 58 (x 49)) (c 54)) ;;
  .set 47 (.low 31 (.shr 27 (x 49))) ;; .set 48 (.low 27 (x 49)) ;; textIs C a n ;; .set 43 (c 0) ;; leaf (x 49)

theorem str_ok {C : Col} {ea en : Exp} {i : Nat} {s : String} (a0 : rd m .dg 0 = i) (hi : i < 10 ^ 9)
    (T : TextAt C ea en m s) (G : Good M m0 F n0 τ m l) : Ends Pr k (strB C ea en) (fun m' l' =>
      ∃ τ', τ.line (.obj [("ie", .num i), ("strVal", .str s)]) = some τ' ∧ Good M m0 F n0 τ' m' l' ∧ Same l l') m l := by
  refine wp_seq (wp_need fun g => wp_seq (wp_set (wp_seq (wp_need fun g1 => wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))))
  have e := (isNext_iff G.nodes g).symm.trans a0
  generalize hW : (Exp.load .nd (x 32)).eval m l = W at g1 ⊢
  have hW' : W < 2 ^ 64 := hW ▸ rd_lt m .nd _
  have w1 : W / 2 ^ 58 = 54 := by simpa [Cnd.holds, x, c, Exp.eval, set_same] using g1
  refine textIs_ok (b := row W) (d := W % 2 ^ 27) T (by simp [R.set, x, Exp.eval, row])
    (by simp [R.set, x, Exp.eval]) (by simp only [row]; omega) (by omega) fun l1 o1 ⟨t1, t2⟩ => wp_seq (wp_set ?_)
  have o2 : ∀ y, y < 43 → l1 y = l y := fun y hy => by
    rw [o1 y (by omega), set_ne (by omega), set_ne (by omega), set_ne (by omega)]
  have o3 : ∀ y, y < 43 → set l1 43 ((c 0).eval m l1) y = l y := fun y hy => by rw [set_ne (by omega), o2 y hy]
  have h49 : l1 49 = W := by rw [o1 49 (by decide)]; simp [R.set]
  refine wp_mono (leaf_ok (key := "strVal") (v := .str s) (T := .lit (.str s)) (W := W)
    (G.locals fun y hy => o3 y (by omega)) (by rw [o3 31 (by decide)]; exact e.symm) (by decide) hi
    (fun l' h => by show l' 49 = W; rw [h 49 (by decide) (by decide) (by decide), set_ne (by decide), h49])
    (by rw [set_same]; exact .closed (fun _ => id) (.inl ⟨rfl, fun _ _ => rfl⟩)) (by omega) (by omega)
    ⟨by omega, by omega, by omega, fun _ => by rw [t1]; rfl⟩ ?_ (by simp [State.readTerm])) ?_
  · rw [leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left w1, t2]
  · rintro m' l' ⟨τ', h, G', o'⟩
    exact ⟨τ', h.1, G', fun y hy => (o' y (by simp; omega)).trans (o3 y (by omega))⟩

theorem str_body : Body strT (strB .tx (out 1) (out 2)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨a, n, s, rfl, rfl, hs⟩ := h3.str_iff
  obtain ⟨a0, a1, a2, _⟩ := A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2
  simp only [String.ofList_toList]
  exact str_ok a0 hi (.tx a1 a2 hs) G

def strT' : Tm := .obj (.more "ie".toList .num (.last "strVal".toList .text))

theorem str_body' : Body strT' (strB .dg (c 2) (out 1)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨ds, rfl, rfl⟩ := h3.text_iff
  obtain ⟨a0, a1⟩ := A
  simp only [String.ofList_toList]
  exact str_ok a0 hi (.dg (by decide) a1) G

end Soulgem.Reader
