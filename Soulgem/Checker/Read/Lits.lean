module

public import Soulgem.Checker.Read.NameLines

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m m0 m' : Mem} {l l' : Loc} {F n0 : Nat} {τ : State} {f g : Nat → Nat} {ws : List Nat} {M : Mem}
  {Q : Mem → Loc → Prop}

theorem spellChar_or (ch : Char) : spellChar ch = [ch] ∨ ∃ t, spellChar ch = '\\' :: t := by
  unfold spellChar
  repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨_, rfl⟩

theorem bytes_cons (ch : Char) (s : List Char) : bytes (ch :: s) = bytes [ch] ++ bytes s := by
  rw [← bytes_append]; rfl

theorem spell_low : ∀ {ds : List Char}, (∀ b ∈ bytes (spell ds), b < 128 ∧ b ≠ 92) →
    bytes (spell ds) = ds.map Char.toNat ∧ ∀ ch ∈ ds, ch.toNat < 128
  | [], _ => ⟨rfl, by simp⟩
  | ch :: ds, h => by
    have e : bytes (spell (ch :: ds)) = bytes (spellChar ch) ++ bytes (spell ds) := by simp [spell, bytes_append]
    rw [e] at h ⊢
    obtain ⟨h1, h2⟩ := spell_low fun b hb => h b (List.mem_append_right _ hb)
    rcases spellChar_or ch with q | ⟨t, q⟩ <;> rw [q] at h ⊢
    · have low : ch.toNat < 128 := by
        by_contra hc
        obtain ⟨a1, a2⟩ := bytes_high (ch := ch) (by omega)
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ a2
        have := a1 b hb; have := (h b (List.mem_append_left _ hb)).1; omega
      rw [bytes_ascii low, h1]
      exact ⟨rfl, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exacts [low, h2 a ha]⟩
    · refine absurd rfl (h 92 (List.mem_append_left _ ?_)).2
      rw [bytes_cons, bytes_ascii (by decide)]; exact List.mem_append_left _ (List.mem_singleton.mpr rfl)

theorem at_get : ∀ {ws : List Nat} {p}, At f p ws → ∀ j (h : j < ws.length), ws[j] = f (p + j)
  | w :: ws, p, h, 0, _ => h.1.symm
  | w :: ws, p, h, j + 1, hj => by
    rw [List.getElem_cons_succ, at_get h.2 j (by simpa using hj)]; congr 1; omega

theorem plain_text {a n : Nat} {s : String} (h : IsStr f a n s) (hp : ∀ j < n, f (a + j) < 128 ∧ f (a + j) ≠ 92) :
    ∃ ds : List Char, s = .ofList ds ∧ ds.length = n ∧ ∀ j (hj : j < ds.length), ds[j].toNat = f (a + j) := by
  obtain ⟨ds, h1, h2, h3⟩ := h
  have e := (spell_low fun b hb => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rw [at_get h1 j hj]; exact hp j (by omega)).1
  have len : ds.length = n := by rw [h2, e, List.length_map]
  refine ⟨ds, h3, len, fun j hj => ?_⟩
  rw [← at_get h1 j (by omega)]
  simp only [e, List.getElem_map]

def Hex (h : Nat) : Prop := 48 ≤ h ∧ h < 58 ∨ 97 ≤ h ∧ h < 103
def hexOf (h : Nat) : Nat := h % 16 + 9 * (h / 64)

theorem hexDigit_low : ∀ h < 128, (48 ≤ h ∧ h < 58 ∨ 97 ≤ h ∧ h < 103) → Json.hexDigit (.ofNat h) = some (hexOf h) := by decide

theorem hexDigit_ok {ch : Char} (h : Hex ch.toNat) : Json.hexDigit ch = some (hexOf ch.toNat) := by
  have := hexDigit_low ch.toNat (by unfold Hex at h; omega) h
  rwa [Char.ofNat_toNat] at this

theorem readHex_ok : ∀ (d : Nat) {g : Nat → Nat} {ds : List Char} {v : Nat → Nat}, ds.length = 2 * d →
    (∀ j (h : j < ds.length), ds[j].toNat = g j) →
    (∀ j < d, Hex (g (2 * j)) ∧ Hex (g (2 * j + 1)) ∧ v j = 16 * hexOf (g (2 * j)) + hexOf (g (2 * j + 1))) →
    State.readHex ds = some ((List.range d).map fun j => .ofNat (v j))
  | 0, _, ds, v, h, _, _ => by obtain rfl := List.eq_nil_of_length_eq_zero h; rfl
  | d + 1, g, a :: b :: ds, v, h, hg, hv => by
    obtain ⟨h1, h2, h3⟩ := hv 0 (by omega)
    have ga : a.toNat = g 0 := hg 0 (by simp)
    have gb : b.toNat = g 1 := hg 1 (by simp)
    have ih := readHex_ok d (g := fun j => g (j + 2)) (ds := ds) (v := fun j => v (j + 1)) (by simp at h; omega)
      (fun j hj => hg (j + 2) (by simpa using hj)) fun j hj => by
        have := hv (j + 1) (by omega)
        rwa [show 2 * (j + 1) = 2 * j + 2 by omega] at this
    rw [State.readHex, hexDigit_ok (ga ▸ h1), hexDigit_ok (gb ▸ h2), ih, List.range_succ_eq_map, List.map_cons, h3, ga, gb]
    simp [Function.comp_def]
  | d + 1, _, [], _, h, _, _ => by simp at h
  | d + 1, _, [_], _, h, _, _ => by simp at h; omega

def hexC (r : Nat) : Cnd := .or (among (x r) 48 10) (among (x r) 97 6)
def hexE (r : Nat) : Exp := .add (.low 4 (x r)) (.mul (c 9) (.shr 6 (x r)))

theorem hexC_iff {r : Nat} (h : (hexC r).holds m l) (hr : l r < 2 ^ 32) : Hex (l r) := by
  have h : (l r + 2 ^ 64 - 48) % 2 ^ 64 < 10 ∨ (l r + 2 ^ 64 - 97) % 2 ^ 64 < 6 := h
  unfold Hex; omega

def bytesT : Tm := .obj (.more "byteArrayVal".toList .str (.last "ie".toList .num))
/-- Locals: 47 48 cells and count in the store, 44 byte, 45 46 its digits. -/
def bytesB (C : Col) (iel : Nat) (a n : Exp) : Stmt :=
  need (isNext iel) ;; .set 49 (.load .nd (x 32)) ;; need (.eq (.shr 58 (x 49)) (c 55)) ;;
  .set 47 (.low 31 (.shr 27 (x 49))) ;; .set 48 (.low 27 (x 49)) ;; need (.eq n (.shl 1 (x 48))) ;; .set 44 (c 0) ;;
  .loop (.lt (x 44) (x 48)) (.set 45 (.load C (.add a (.shl 1 (x 44)))) ;; .set 46 (.load C (.add (.add a (.shl 1 (x 44))) (c 1))) ;;
    need (.and (hexC 45) (.and (hexC 46) (.eq (.load .nb (.add (x 47) (x 44))) (.add (.shl 4 (hexE 45)) (hexE 46))))) ;;
    .set 44 (.add (x 44) (c 1))) ;;
  .set 43 (c 0) ;; leaf (x 49)

theorem bytes_ok {C : Col} {ea en : Exp} {iel i : Nat} {s : String} (a2 : rd m .dg iel = i) (hi : i < 10 ^ 9)
    (T : TextAt C ea en m s) (G : Good M m0 F n0 τ m l) : Ends Pr k (bytesB C iel ea en) (fun m' l' =>
      ∃ τ', (τ.line (.obj [("ie", .num i), ("byteArrayVal", .str s)]) = some τ' ∧ τ.line (.obj [("byteArrayVal", .str s), ("ie", .num i)]) = some τ') ∧
        Good M m0 F n0 τ' m' l' ∧ Same l l') m l := by
  obtain ⟨hC, a, n, he, b0, _, hs⟩ := T
  refine wp_seq (wp_need fun g => wp_seq (wp_set (wp_seq (wp_need fun g1 => wp_seq (wp_set (wp_seq (wp_set (wp_seq
    (wp_need fun g2 => wp_seq (wp_set (wp_seq ?_)))))))))))
  have e := (isNext_iff G.nodes g).symm.trans a2
  generalize hW : (Exp.load .nd (x 32)).eval m l = W at g1 g2 ⊢
  have hW' : W < 2 ^ 64 := hW ▸ rd_lt m .nd _
  have w1 : W / 2 ^ 58 = 55 := by simpa [Cnd.holds, x, c, Exp.eval, set_same] using g1
  have g2 : n = W % 2 ^ 27 * 2 ^ 1 % 2 ^ 64 := by simpa [Cnd.holds, x, Exp.eval, R.set, (he _).2] using g2
  have hn : n = 2 * (W % 2 ^ 27) := by omega
  let l1 : Loc := set (set (set (set l 49 W) 47 (row W)) 48 (W % 2 ^ 27)) 44 0
  refine wp_loop (fun m' l' => m' = m ∧ (∀ y, y ∉ [44, 45, 46] → l' y = l1 y) ∧ l' 44 ≤ W % 2 ^ 27 ∧ ∀ j < l' 44,
    Hex (rd m C (a + 2 * j)) ∧ Hex (rd m C (a + (2 * j + 1))) ∧
      rd m .nb (row W + j) = 16 * hexOf (rd m C (a + 2 * j)) + hexOf (rd m C (a + (2 * j + 1)))) ?_ ?_ ?_
  · refine ⟨rfl, fun y hy => ?_, ?_, ?_⟩
    · simp [l1, R.set, x, c, Exp.eval, row]
    · simp [R.set, c, Exp.eval]
    · intro j hj; simp [R.set, c, Exp.eval] at hj
  · rintro k - m' l' ⟨rfl, o, h44, inv⟩ hc
    have e48 : l' 48 = W % 2 ^ 27 := (o 48 (by decide)).trans (by simp [l1, R.set])
    have e47 : l' 47 = row W := (o 47 (by decide)).trans (by simp [l1, R.set])
    have hr : row W < 2 ^ 31 := by simp only [row]; omega
    have hc : l' 44 < W % 2 ^ 27 := e48 ▸ hc
    have b27 : W % 2 ^ 27 < 2 ^ 27 := Nat.mod_lt _ (by decide)
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun g => wp_set ?_)))))
    have v1 : (Exp.load C (.add ea (.shl 1 (x 44)))).eval m' l' = rd m' C (a + 2 * l' 44) := by
      simp only [x, c, Exp.eval, (he _).1]; congr 1; omega
    have v2 : ∀ v, (Exp.load C (.add (.add ea (.shl 1 (x 44))) (c 1))).eval m' (set l' 45 v) = rd m' C (a + (2 * l' 44 + 1)) := fun v => by
      simp only [x, c, Exp.eval, (he _).1, set_ne (show 44 ≠ 45 by decide)]; congr 1; omega
    rw [v1, v2] at g ⊢
    have b1 := hC m' (a + 2 * l' 44)
    have b2 := hC m' (a + (2 * l' 44 + 1))
    generalize hu : rd m' C (a + 2 * l' 44) = u at *
    generalize hv : rd m' C (a + (2 * l' 44 + 1)) = v at *
    obtain ⟨c1, c2, c3⟩ := g
    have c1 : Hex u := by simpa [R.set] using hexC_iff c1 (by simpa [R.set] using b1)
    have c2 : Hex v := by simpa [R.set] using hexC_iff c2 (by simpa [R.set] using b2)
    simp only [Cnd.holds, hexE, x, c, Exp.eval, R.set, Nat.reduceEqDiff, ite_true, ite_false, e47] at c3
    simp only [Exp.eval, x, c, R.set, Nat.reduceEqDiff, ite_true, ite_false]
    rw [Nat.mod_eq_of_lt (a := row W + l' 44) (by omega)] at c3
    have e44 : (l' 44 + 1) % 2 ^ 64 = l' 44 + 1 := by omega
    rw [e44]
    refine ⟨trivial, fun y hy => ?_, hc, fun j hj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [ite_eq_right hy.1, ite_eq_right hy.2.2, ite_eq_right hy.2.1]
      exact o y (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hy)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact inv j hj
      · rw [hu, hv, c3]
        refine ⟨c1, c2, ?_⟩
        unfold hexOf; omega
  · rintro m' l' ⟨rfl, o, h44, inv⟩ hc
    have hc : ¬ l' 44 < l' 48 := hc
    have e48 : l' 48 = W % 2 ^ 27 := (o 48 (by decide)).trans (by simp [l1, R.set])
    have e44 : l' 44 = W % 2 ^ 27 := by omega
    rw [e44] at inv
    refine wp_seq (wp_set ?_)
    have o3 : ∀ y, y < 43 → set l' 43 ((c 0).eval m' l') y = l y := fun y hy => by
      rw [set_ne (by omega), o y (by simp; omega)]
      simp only [l1]
      rw [set_ne (by omega), set_ne (by omega), set_ne (by omega), set_ne (by omega)]
    have h49 : l' 49 = W := (o 49 (by decide)).trans (by simp [l1, R.set])
    have hx : ∀ j < n, Hex (rd m' C (a + j)) := fun j hj => by
      obtain ⟨q, r | r⟩ : ∃ q, j = 2 * q ∨ j = 2 * q + 1 := ⟨j / 2, by omega⟩ <;> subst r
      · exact (inv q (by omega)).1
      · exact (inv q (by omega)).2.1
    obtain ⟨ds, rfl, len, hd⟩ := plain_text hs fun j hj => by have := hx j hj; unfold Hex at this; omega
    have rh : State.readHex ds = some (bytesOf m' (row W) (W % 2 ^ 27)) :=
      readHex_ok (g := fun j => rd m' C (a + j)) _ (len.trans hn) hd inv
    refine wp_mono (leaf_ok (key := "byteArrayVal") (v := .str (.ofList ds)) (T := .lit (.bytes (bytesOf m' (row W) (W % 2 ^ 27)))) (W := W)
      (G.locals fun y hy => o3 y (by omega)) (by rw [o3 31 (by decide)]; exact e.symm) (by decide) hi
      (fun l2 h => by show l2 49 = W; rw [h 49 (by decide) (by decide) (by decide), set_ne (by decide), h49])
      (by rw [set_same]; exact .closed (fun _ => id) (.inl ⟨rfl, fun _ _ => rfl⟩)) (by omega) (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ?_ (by simp [State.readTerm, rh])) ?_
    · rw [leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
    · rintro m2 l2 ⟨τ', h, G', o'⟩
      exact ⟨τ', h, G', fun y hy => (o' y (by simp; omega)).trans (o3 y (by omega))⟩

theorem bytes_body : Body bytesT (bytesB .tx 2 (out 0) (out 1)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨a, n, s, rfl, rfl, hs⟩ := h1.str_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h3.num_iff
  obtain ⟨a0, a1, a2, _⟩ := A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2
  simp only [String.ofList_toList]
  exact wp_mono (bytes_ok a2 hi (.tx a0 a1 hs) G) fun _ _ ⟨τ', h, r⟩ => ⟨τ', h.2, r⟩

def bytesT' : Tm := .obj (.more "ie".toList .num (.last "byteArrayVal".toList .text))

theorem bytes_body' : Body bytesT' (bytesB .dg 0 (c 2) (out 1)) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨ds, rfl, rfl⟩ := h3.text_iff
  obtain ⟨a0, a1⟩ := A
  simp only [String.ofList_toList]
  exact wp_mono (bytes_ok a0 hi (.dg (by decide) a1) G) fun _ _ ⟨τ', h, r⟩ => ⟨τ', h.1, r⟩

def digs (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => digs f n + f n * (2 ^ 32) ^ n

theorem digs_congr {n : Nat} (h : ∀ i < n, f i = g i) : digs f n = digs g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [digs, digs, ih fun i hi => h i (by omega), h n (by omega)]

theorem digs_head (n : Nat) : digs f (n + 1) = f 0 + 2 ^ 32 * digs (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [digs]
  | succ n ih => rw [digs, ih, digs]; ring

theorem longOf_eq : ∀ (n a : Nat), longOf m a n = digs (fun i => rd m .ld (a + i)) n
  | 0, _ => rfl
  | n + 1, a => by
    rw [longOf, digs_head, longOf_eq n (a + 1)]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

def dec (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 10 * dec f n + (f n - 48)

theorem decimal_ok {ds : List Char} (hg : ∀ j (h : j < ds.length), ds[j].toNat = g j) : Json.decimal ds = dec g ds.length := by
  have : ∀ n ≤ ds.length, Json.decimal (ds.take n) = dec g n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro h
      rw [← List.take_append_getElem (by omega), Json.decimal, List.foldl_append, ← Json.decimal, ih (by omega)]
      show 10 * dec g n + (ds[n].toNat - 48) = _
      rw [hg]; rfl
  simpa using this _ (Nat.le_refl _)

def stepB : Stmt :=
  .set 48 (c 0) ;; .loop (.lt (x 48) (x 47)) (.set 100 (.add (.mul (.load .dg (x 48)) (c 10)) (x 46)) ;;
    .store .dg (x 48) (x 100) ;; .set 46 (.shr 32 (x 100)) ;; .set 48 (.add (x 48) (c 1))) ;;
  .ite (.eq (x 46) (c 0)) .skip (.store .dg (x 47) (x 46) ;; .set 47 (.add (x 47) (c 1)))

theorem split_word (t i : Nat) : t % 2 ^ 32 * (2 ^ 32) ^ i + t / 2 ^ 32 * (2 ^ 32) ^ (i + 1) = t * (2 ^ 32) ^ i := by
  rw [Nat.pow_succ (m := i), Nat.mul_comm ((2 ^ 32) ^ i), ← Nat.mul_assoc, ← Nat.add_mul]
  congr 1; omega

theorem stepB_ok {d K : Nat} (hd : l 46 = d) (hd' : d < 10) (hK : l 47 = K) (hK' : K < 2 ^ 27)
    (h : ∀ m' l', (∀ c i, c ≠ .dg → rd m' c i = rd m c i) → (∀ y, y ∉ [46, 47, 48, 100] → l' y = l y) →
      digs (rd m' .dg) (l' 47) = 10 * digs (rd m .dg) K + d → K ≤ l' 47 → l' 47 ≤ K + 1 → Q m' l') : Ends Pr k stepB Q m l := by
  have wr1 (m' : Mem) (i v : Nat) (hi : i < 2 ^ 32) : rd (wr m' .dg i v) .dg i = v % 2 ^ 32 ∧
      ∀ c j, (c = .dg → j % 2 ^ 32 ≠ i) → rd (wr m' .dg i v) c j = rd m' c j := by
    refine ⟨rd_wr_same _ _ _ _, fun c j h => ?_⟩
    rcases Decidable.em (c = .dg) with rfl | hc
    · exact rd_wr_ne _ _ _ (by have := h rfl; omega)
    · exact rd_wr_col hc _ _ _ _
  refine wp_seq (wp_set (wp_seq ?_))
  refine wp_loop (fun m' l' => (∀ y, y ∉ [46, 47, 48, 100] → l' y = l y) ∧ l' 47 = K ∧ l' 46 < 10 ∧ l' 48 ≤ K ∧
    digs (rd m' .dg) (l' 48) + l' 46 * (2 ^ 32) ^ l' 48 = 10 * digs (rd m .dg) (l' 48) + d ∧
    (∀ c i, c ≠ .dg → rd m' c i = rd m c i) ∧ ∀ i, l' 48 ≤ i → i < 2 ^ 32 → rd m' .dg i = rd m .dg i) ?_ ?_ ?_
  · simp only [c, Exp.eval]
    refine ⟨fun y hy => set_ne (by rintro rfl; simp at hy), by rw [set_ne (by decide)]; exact hK, by rw [set_ne (by decide)]; omega,
      by rw [set_same]; omega, ?_, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    rw [set_same, set_ne (by decide), hd]; simp [digs]
  · rintro k - m' l' ⟨o, h47, h46, h48, inv, q, hi⟩ hc
    have hc : l' 48 < K := h47 ▸ hc
    generalize hj : l' 48 = j at *
    refine wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_set (wp_set ?_))))))
    have hx := rd_lt m' .dg j
    have hx : rd m' .dg j < 2 ^ 32 := hx
    have et : (Exp.add (.mul (.load .dg (x 48)) (c 10)) (x 46)).eval m' l' = rd m' .dg j * 10 + l' 46 := by
      simp only [x, c, Exp.eval, hj]; omega
    rw [et]
    generalize ht : rd m' .dg j * 10 + l' 46 = t
    simp only [x, c, Exp.eval, R.set, Nat.reduceEqDiff, ite_true, ite_false, hj]
    obtain ⟨w1, w2⟩ := wr1 m' j t (by omega)
    have ej : (j + 1) % 2 ^ 64 = j + 1 := by omega
    rw [ej]
    refine ⟨fun y hy => ?_, h47, by omega, hc, ?_, fun c' i hc' => (w2 c' i fun h => absurd h hc').trans (q c' i hc'),
      fun i h1 h2 => (w2 _ i fun _ => by omega).trans (hi i (by omega) h2)⟩
    · have hy' := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp only [ite_eq_right hy.1, ite_eq_right hy.2.2.1, ite_eq_right hy.2.2.2]
      exact o y hy'
    · have e1 : digs (rd (wr m' .dg j t) .dg) j = digs (rd m' .dg) j := digs_congr fun i hi => w2 _ i fun _ => by omega
      rw [digs, e1, w1, digs, ← hi j (Nat.le_refl _) (by omega), Nat.add_assoc, split_word, ← ht, Nat.add_mul]
      have : rd m' .dg j * 10 * (2 ^ 32) ^ j = 10 * (rd m' .dg j * (2 ^ 32) ^ j) := by ring
      omega
  · rintro m' l' ⟨o, h47, h46, h48, inv, q, hi⟩ hc
    have hc : ¬ l' 48 < l' 47 := hc
    have e : l' 48 = K := by omega
    rw [e] at inv
    refine wp_ite (fun h0 => wp_skip ?_) fun h0 => wp_seq (wp_store (wp_set ?_))
    · have h0 : l' 46 = 0 := h0
      rw [h0, Nat.zero_mul, Nat.add_zero] at inv
      exact h m' l' q o (by rw [h47]; exact inv) (by omega) (by omega)
    · obtain ⟨w1, w2⟩ := wr1 m' K (l' 46) (by omega)
      have e2 : (Exp.add (x 47) (c 1)).eval (wr m' .dg ((x 47).eval m' l') ((x 46).eval m' l')) l' = K + 1 := by
        simp only [x, c, Exp.eval, h47]; omega
      rw [e2]
      simp only [x, Exp.eval, h47]
      refine h _ _ (fun c' i hc' => (w2 c' i fun h => absurd h hc').trans (q c' i hc'))
        (fun y hy => (set_ne (by rintro rfl; simp at hy)).trans (o y hy)) ?_ (by rw [set_same]; omega) (by rw [set_same])
      rw [set_same, digs, w1, digs_congr fun i hi => w2 _ i fun _ => by omega, Nat.mod_eq_of_lt (by omega)]
      exact inv

def natT : Tm := .obj (.more "ie".toList .num (.last "natVal".toList .str))
/-- Locals: 49 node, 44 45 position and end in the text, 47 length of the number so far. -/
def natB : Stmt :=
  need (isNext 0) ;; .set 49 (.load .nd (x 32)) ;; need (.and (.eq (.shr 58 (x 49)) (c 53)) (.not (.eq (out 2) (c 0)))) ;;
  .set 44 (out 1) ;; .set 45 (.add (out 1) (out 2)) ;; .set 47 (c 1) ;; .store .dg (c 0) (c 0) ;;
  .loop (.lt (x 44) (x 45)) (.set 46 (.sub (IN (x 44)) (c 48)) ;; need (.and (.lt (x 46) (c 10)) (.lt (x 47) (c (2 ^ 27)))) ;; stepB ;;
    .set 44 (.add (x 44) (c 1))) ;;
  .ite (.eq (.low 27 (x 49)) (c 0)) (need (.and (.eq (x 47) (c 1)) (.eq (out 0) (.low 31 (.shr 27 (x 49))))))
    (need (.eq (x 47) (.low 27 (x 49))) ;; .set 48 (c 0) ;;
      .loop (.lt (x 48) (x 47)) (need (.eq (.load .ld (.add (.low 31 (.shr 27 (x 49))) (x 48))) (.load .dg (x 48))) ;; .set 48 (.add (x 48) (c 1)))) ;;
  .set 43 (c 0) ;; leaf (x 49)

theorem nat_body : Body natT natB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨a, n, s, rfl, rfl, hs⟩ := h3.str_iff
  obtain ⟨a0, a1, a2, _⟩ := A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2
  have b1 : a < 2 ^ 32 := a1 ▸ rd_lt m .dg 1
  have b2 : n < 2 ^ 32 := a2 ▸ rd_lt m .dg 2
  refine wp_seq (wp_need fun g => wp_seq (wp_set (wp_seq (wp_need fun ⟨g1, g2⟩ => ?_))))
  have e := (isNext_iff G.nodes g).symm.trans a0
  generalize hW : (Exp.load .nd (x 32)).eval m l = W at g1 g2 ⊢
  have hW' : W < 2 ^ 64 := hW ▸ rd_lt m .nd _
  have w1 : W / 2 ^ 58 = 53 := by simpa [Cnd.holds, x, c, Exp.eval, set_same] using g1
  have pos : n ≠ 0 := by
    have g2 : ¬ rd m .dg 2 = 0 := g2
    rwa [a2] at g2
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_store (wp_seq ?_))))))))
  let g : Nat → Nat := fun j => rd m .tx (a + j)
  refine wp_loop (fun m' l' => (∀ c i, c ≠ .dg → rd m' c i = rd m c i) ∧ (∀ y, y < 43 → l' y = l y) ∧ l' 49 = W ∧ l' 45 = a + n ∧
    1 ≤ l' 47 ∧ ∃ q ≤ n, l' 44 = a + q ∧ (∀ j < q, 48 ≤ g j ∧ g j < 58) ∧ digs (rd m' .dg) (l' 47) = dec g q) ?_ ?_ ?_
  · refine ⟨fun c i h => rd_wr_col h _ _ _ _, fun y hy => ?_, ?_, ?_, ?_, 0, Nat.zero_le _, ?_, by simp, ?_⟩
    · rw [set_ne (by omega), set_ne (by omega), set_ne (by omega), set_ne (by omega)]
    · simp [R.set]
    · simp only [R.set, out, c, Exp.eval, a1, a2, Nat.reduceEqDiff, ite_true, ite_false]; omega
    · simp [R.set, c, Exp.eval]
    · simp [R.set, out, c, Exp.eval, a1]
    · simp only [R.set, c, Exp.eval, ite_true, digs, dec]
      rw [rd_wr_same]; simp
  · rintro k - m' l' ⟨q, o, h49, h45, h47, v, hv, h44, hd, inv⟩ hc
    have hc : l' 44 < l' 45 := hc
    have bv := byte_lt m (a + v)
    have ev : (Exp.sub (IN (x 44)) (c 48)).eval m' l' = (g v + 2 ^ 64 - 48) % 2 ^ 64 := by
      simp only [IN, x, c, Exp.eval, h44]; rw [q .tx _ (by decide)]
    refine wp_seq (wp_set (wp_seq (wp_need fun ⟨c1, c2⟩ => wp_seq ?_)))
    rw [ev] at c1 c2 ⊢
    simp only [Cnd.holds, x, c, Exp.eval, R.set, Nat.reduceEqDiff, ite_true, ite_false] at c1 c2
    have bv : g v < 256 := bv
    have dv : 48 ≤ g v ∧ g v < 58 := by omega
    refine stepB_ok (d := g v - 48) (K := l' 47) (by rw [set_same]; omega) (by omega) (set_ne (by decide)) c2
      fun m2 l2 q2 o2 e2 k1 _ => wp_set ?_
    have o3 : ∀ y, y ∉ [46, 47, 48, 100] → l2 y = l' y := fun y hy => (o2 y hy).trans (set_ne (by rintro rfl; simp at hy))
    have e44 : (Exp.add (x 44) (c 1)).eval m2 l2 = a + (v + 1) := by
      simp only [x, c, Exp.eval, o3 44 (by decide), h44]; omega
    rw [e44]
    refine ⟨fun c i h => (q2 c i h).trans (q c i h), fun y hy => ?_, ?_, ?_, ?_, v + 1, by omega, set_same, fun j hj => ?_, ?_⟩
    · rw [set_ne (by omega), o3 y (by simp; omega)]; exact o y hy
    · rw [set_ne (by decide), o3 49 (by decide)]; exact h49
    · rw [set_ne (by decide), o3 45 (by decide)]; exact h45
    · rw [set_ne (by decide)]; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      exacts [hd j hj, dv]
    · rw [set_ne (by decide), e2, inv]; rfl
  · rintro m' l' ⟨q, o, h49, h45, h47, v, hv, h44, hd, inv⟩ hc
    have hc : ¬ l' 44 < l' 45 := hc
    obtain rfl : v = n := by omega
    obtain ⟨ds, rfl, len, hds⟩ := plain_text hs fun j hj => by have : 48 ≤ g j ∧ g j < 58 := hd j hj; simp only [g] at this; omega
    have dval : Json.decimal ds = digs (rd m' .dg) (l' 47) := by rw [inv, decimal_ok (g := g) hds, len]
    have G' : Good M m0 F n0 τ m' l' := ⟨G.nodes.frame q ⟨o _ (by decide), o _ (by decide), o _ (by decide)⟩,
      by rw [o 33 (by decide)]; exact G.names, by rw [o 26 (by decide)]; exact G.levels,
      by rw [o 26 (by decide)]; exact G.bounds,
      by rw [o 26 (by decide)]; exact G.levelsOk,
      by rw [o 25 (by decide)]; exact G.decls, G.like⟩
    have fin : ∀ l2, (∀ y, y ≠ 48 → l2 y = l' y) → (if W % 2 ^ 27 = 0 then row W else longOf m' (row W) (W % 2 ^ 27)) = Json.decimal ds →
        Ends Pr k (.set 43 (c 0) ;; leaf (x 49)) (fun m' l' => ∃ τ', τ.line (.obj [(.ofList "ie".toList, .num i),
          (.ofList "natVal".toList, .str (.ofList ds))]) = some τ' ∧ Good M m0 F n0 τ' m' l' ∧
          ∀ y, y < 26 ∨ 26 < y ∧ y < 30 ∨ y = 34 ∨ y = 35 ∨ y = 40 → l' y = l y) m' l2 := fun l2 o2 hv => by
      refine wp_seq (wp_set ?_)
      have o3 : ∀ y, y < 43 → set l2 43 ((c 0).eval m' l2) y = l' y := fun y hy => by rw [set_ne (by omega), o2 y (by omega)]
      have ne : ds ≠ [] := by rintro rfl; exact pos len.symm
      have all : ds.all Char.isDigit := List.all_eq_true.mpr fun ch hch => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hch
        have h1 : ds[j].toNat = g j := hds j hj
        have h2 := hd j (by omega)
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
        show 48 ≤ ds[j].toNat ∧ ds[j].toNat ≤ 57
        omega
      refine wp_mono (leaf_ok (key := "natVal") (v := .str (.ofList ds)) (T := .lit (.nat (Json.decimal ds))) (W := W)
        (G'.locals fun y hy => o3 y (by omega)) (by rw [o3 31 (by decide), o 31 (by decide)]; exact e.symm) (by decide) hi
        (fun l3 h => by show l3 49 = W; rw [h 49 (by decide) (by decide) (by decide), set_ne (by decide), o2 49 (by decide), h49])
        (by rw [set_same]; exact .closed (fun _ => id) (.inl ⟨rfl, fun _ _ => rfl⟩)) (by omega) (by omega)
        ⟨by omega, by omega, by omega, by omega⟩ ?_ (by simp [State.readTerm, ne, all])) ?_
      · rw [leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left w1, hv]
      · rintro m2 l2 ⟨τ', h, G', o'⟩
        simp only [String.ofList_toList]
        exact ⟨τ', h.1, G', fun y hy => (o' y (by simp; omega)).trans ((o3 y (by omega)).trans (o y (by omega)))⟩
    refine wp_seq (wp_ite (fun h0 => wp_need fun ⟨h1, h2⟩ => ?_) fun h0 => wp_seq (wp_need fun h1 => wp_seq (wp_set ?_)))
    · have h0 : l' 49 % 2 ^ 27 = 0 := h0
      have h1 : l' 47 = 1 := h1
      have h2 : rd m' .dg 0 = l' 49 / 2 ^ 27 % 2 ^ 31 := h2
      rw [h49] at h0 h2
      refine fin l' (fun _ _ => rfl) ?_
      rw [ite_eq_left h0, dval, h1]; simp [digs, h2, row]
    · have z : ¬ l' 49 % 2 ^ 27 = 0 := h0
      have k1 : l' 47 = l' 49 % 2 ^ 27 := h1
      rw [h49] at z k1
      refine wp_loop (fun m2 l2 => m2 = m' ∧ (∀ y, y ≠ 48 → l2 y = l' y) ∧ l2 48 ≤ l' 47 ∧
        ∀ j < l2 48, rd m' .ld (row W + j) = rd m' .dg j) ⟨rfl, fun y hy => set_ne hy, by simp [R.set, c, Exp.eval], by simp [R.set, c, Exp.eval]⟩ ?_ ?_
      · rintro k - m2 l2 ⟨rfl, o2, h48, same⟩ hc
        have hc : l2 48 < l2 47 := hc
        rw [o2 47 (by decide)] at hc
        refine wp_seq (wp_need fun h3 => wp_set ?_)
        have h3 : rd m2 .ld ((l2 49 / 2 ^ 27 % 2 ^ 31 + l2 48) % 2 ^ 64) = rd m2 .dg (l2 48) := h3
        rw [o2 49 (by decide), h49, Nat.mod_eq_of_lt (by omega)] at h3
        have e1 : (Exp.add (x 48) (c 1)).eval m2 l2 = l2 48 + 1 := by simp only [x, c, Exp.eval]; omega
        rw [e1]
        refine ⟨rfl, fun y hy => (set_ne hy).trans (o2 y hy), by rw [set_same]; omega, fun j hj => ?_⟩
        rw [set_same] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        exacts [same j hj, h3]
      · rintro m2 l2 ⟨rfl, o2, h48, same⟩ hc
        have hc : ¬ l2 48 < l2 47 := hc
        rw [o2 47 (by decide)] at hc
        refine fin l2 o2 ?_
        rw [ite_eq_right z, dval, longOf_eq, ← k1]
        exact digs_congr fun j hj => same j (by omega)

end Soulgem.Reader
