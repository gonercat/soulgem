module

public import Soulgem.Checker.Read.Parts

/-! Lines of variables, sorts, constants, levels and numbered names are only compared: all of them are in the frozen
part. -/

@[expose] public section

namespace Soulgem.Reader

open R Json

variable {Pr : Fn → Stmt} {k : Nat} {m m0 m' : Mem} {l l' : Loc} {F n0 : Nat} {τ : State} {f : Nat → Nat} {ws : List Nat} {M : Mem}
  {Q : Mem → Loc → Prop}

def Same (l l' : Loc) : Prop := ∀ y, y < 26 ∨ 26 < y ∧ y < 30 ∨ y = 34 ∨ y = 35 ∨ y = 40 → l' y = l y

/-- Compares the next frozen node with a word; local 43 is the mask. -/
def leaf (w : Exp) : Stmt := settle (.eq nd w) .refuse (x 43)

theorem leaf_ok {w : Exp} {W i : Nat} {T : Tree} {key : String} {v : Json} (G : Good M m0 F n0 τ m l) (hi : i = F + l 31)
    (hk : key ∉ ["in", "il", "ie"]) (few : i < 2 ^ 32)
    (hw : ∀ l', (∀ y, y ≠ 32 → y ≠ 39 → y ≠ 42 → l' y = l y) → w.eval m l' = W) (note : Noted (l 43) T)
    (h1 : W / 2 ^ 62 = 3) (h2 : W / 2 ^ 58 ≠ 51 ∧ W / 2 ^ 58 ≠ 52) (hl : LeafOk m W) (hT : leafOf m W = T)
    (hr : Short.readTerm τ key v = some T) :
    Ends Pr k (leaf w) (fun m' l' => ∃ τ', (Short.readLine τ (.obj [("ie", .num i), (key, v)]) = some τ' ∧
      Short.readLine τ (.obj [(key, v), ("ie", .num i)]) = some τ') ∧ Good M m0 F n0 τ' m' l' ∧ ∀ y, y ∉ [31, 32, 39, 42] → l' y = l y) m l := by
  subst hi
  refine settle_ok G.nodes few note (fun l1 o1 => o1 43 (by decide) (by decide) (by decide)) (fun l1 o1 _ note g => ?_)
    (fun m1 l1 _ _ _ _ _ => wp_refuse trivial) fun m' l' N' o' _ => ?_
  · have g : rd m .nd (l1 39) = W := by rw [← hw l1 o1]; exact g
    rw [← g] at h1 h2 hl hT
    have t : treeOf m (l1 39) = T := by rw [tree_leaf h1 h2.1 h2.2, hT]
    exact ⟨t, .leaf (t ▸ note) h1 h2.1 h2.2 hl⟩
  · exact ⟨_, line_put hk hr G.nodes.free, G.put N' G.nodes.free ⟨o' _ (by decide), o' _ (by decide), o' _ (by decide)⟩, o'⟩

def bvarT : Tm := .obj (.more "bvar".toList .num (.last "ie".toList .num))
def bvarB : Stmt :=
  need (isNext 1) ;; .ite (.lt (out 0) (c 30)) (.set 43 (.shlv (c 1) (out 0)))
    (need (.lt (out 0) (c 65535)) ;; .set 43 (wordE (c 0) (.add (out 0) (c 1)) (c 0))) ;;
  leaf (.add (c (48 * 2 ^ 58)) (.shl 27 (out 0)))

theorem _root_.Soulgem.R.Noted.var {i K : Nat} (h : i < 30 ∧ K = 2 ^ i ∨ (30 ≤ i ∧ i < 65535) ∧ K = wideMask 0 (i + 1) 0) : Noted K (.bvar i) := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · refine ⟨Nat.pow_lt_pow_right (by decide) (by omega), fun _ j => ?_, fun e => ?_, fun _ _ _ => rfl⟩
    · rw [Nat.testBit_two_pow, decide_eq_true_eq]; simp only [Tree.reads]; omega
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at e; omega
  · refine .wideMask (by decide) (by omega) (by decide) (fun j hj => ?_) fun _ _ _ => rfl
    simp only [Tree.reads] at hj; omega

theorem bvar_body : Body bvarT bvarB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨v, rfl, rfl, hv⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h3.num_iff
  obtain ⟨a0, a1, _⟩ := A
  simp only [Nat.zero_add] at a0 a1
  refine wp_seq (wp_need fun g1 => ?_)
  have e := (isNext_iff G.nodes g1).symm.trans a1
  refine wp_seq ?_
  have go : ∀ K, (v < 30 ∧ K = 2 ^ v ∨ (30 ≤ v ∧ v < 65535) ∧ K = wideMask 0 (v + 1) 0) → ∀ l1, l1 43 = K → (∀ y, y ≠ 43 → l1 y = l y) →
      Ends Pr k (leaf (.add (c (48 * 2 ^ 58)) (.shl 27 (out 0)))) (fun m' l' => ∃ τ', Short.readLine τ (.obj [(.ofList "bvar".toList, .num v),
        (.ofList "ie".toList, .num i)]) = some τ' ∧ Good M m0 F n0 τ' m' l' ∧ Same l l') m l1 := by
    intro K hK l1 h43 o1
    have W := row_word (k := 48) (J := v) (by decide) (by omega)
    refine wp_mono (leaf_ok (key := "bvar") (v := .num v) (T := .bvar v) (W := (48 * 2 ^ 58 + v * 2 ^ 27 % 2 ^ 64) % 2 ^ 64)
      (G.locals fun y hy => o1 y (by omega))
      (by rw [o1 31 (by decide)]; exact e.symm) (by decide) hi (fun l' _ => by simp only [out, c, Exp.eval, a0]) (h43 ▸ .var hK)
      (by omega) (by omega) ⟨by omega, by omega, by omega, by omega⟩ ?_ (by simp [Short.readTerm, Json.nat?])) ?_
    · rw [leafOf, ite_eq_left W.1, W.2]
    · rintro m' l' ⟨τ', h, G', o'⟩
      simp only [String.ofList_toList]
      exact ⟨τ', h.2, G', fun y hy => (o' y (by simp; omega)).trans (o1 y (by omega))⟩
  refine wp_ite (fun hc => wp_set ?_) fun hc => wp_seq (wp_need fun h2 => wp_set ?_)
  all_goals have hc : _ := hc; simp only [Cnd.holds, out, c, Exp.eval, a0] at hc
  · refine go _ (.inl ⟨hc, ?_⟩) _ set_same (fun y hy => set_ne hy)
    simp only [out, c, Exp.eval, a0]
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hc
    rw [Nat.mod_eq_of_lt (a := v) (by omega), Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  · simp only [Cnd.holds, out, c, Exp.eval, a0] at h2
    refine go _ (.inr ⟨⟨by omega, h2⟩, ?_⟩) _ set_same (fun y hy => set_ne hy)
    have e : (Exp.add (out 0) (c 1)).eval m l = v + 1 := by simp only [out, c, Exp.eval, a0]; omega
    rw [wordE_eval (by simp only [c, Exp.eval]; decide) (by rw [e]; omega) (by simp only [c, Exp.eval]; decide), e]; rfl

def Free (a : RawLevel) : Prop := ∀ ps us, a.subst ps us = a

def walk (r : Nat) : Stmt :=
  .loop (.and (.not (.eq (x r) (c 0))) (.eq (.shr 62 (.load .rl (x r))) (c 0))) (.set r (.low 31 (.shr 31 (.load .rl (x r)))))

theorem levelOf_zero : levelOf m 0 = .zero := by rw [levelOf]; simp

theorem walk_ok {r : Nat} (h : ∀ v, (v = 0 → Free (levelOf m (l r))) → Q m (set l r v)) : Ends Pr k (walk r) Q m l := by
  refine wp_loop (fun m' l' => m' = m ∧ (Free (levelOf m (l' r)) → Free (levelOf m (l r))) ∧ ∃ v, l' = set l r v)
    ⟨rfl, id, l r, by funext y; simp only [R.set]; split <;> simp_all⟩ ?_ ?_
  · rintro k _ m' l' ⟨rfl, h1, v, rfl⟩ ⟨g1, g2⟩
    have g1 : ¬ set l r v r = 0 := g1
    have g2 : rd m' .rl (set l r v r) / 2 ^ 62 = 0 := g2
    refine wp_set ⟨rfl, fun hf => h1 ?_, left (rd m' .rl (set l r v r)), ?_⟩
    · rw [set_same] at hf
      have hf : Free (levelOf m' (left (rd m' .rl (set l r v r)))) := hf
      rw [levelOf]
      simp only [ite_eq_right g1, ite_eq_left g2]
      intro ps us
      split
      · rw [RawLevel.subst, hf]
      · rfl
    · funext y
      simp only [R.set]
      split
      · subst ‹y = r›; simp [Exp.eval, x, left, R.set]
      · rfl
  · rintro m' l' ⟨rfl, h1, v, rfl⟩ _
    refine h v fun hv => h1 ?_
    rw [set_same, hv, levelOf_zero]; exact fun _ _ => rfl

theorem _root_.Soulgem.R.Noted.closed {t : Tree} {K : Nat} (hr : ∀ i, ¬ t.reads i) (h : K = 0 ∧ (∀ ps us, t.instL ps us = t) ∨ K = 2 ^ 31) :
    Noted K t := by
  rcases h with ⟨rfl, h⟩ | rfl
  · exact ⟨by decide, fun _ i => by simp [hr], fun e => absurd e (by decide), fun _ => h⟩
  · refine ⟨by decide, fun _ i => iff_of_false (hr i) fun h => ?_, fun e => absurd e (by decide), fun h => ?_⟩
    · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h; omega
    · rw [Nat.testBit_two_pow] at h; simp at h

theorem Good.deep (G : Good M m0 F n0 τ m l) {v : Nat} (h : v < l 26) : (levelOf m v).depth ≤ rd m .dp v := by
  rw [(kept_of G.nodes.kept).level (Nat.lt_of_lt_of_le h G.bounds.2.1), G.nodes.kept .dp (by decide)]
  by_cases h0 : v = 0
  · subst h0; rw [levelOf, ite_eq_left rfl]; exact Nat.zero_le _
  · exact (G.levelsOk v h h0).2.2.2

theorem Good.level (G : Good M m0 F n0 τ m l) {v : Nat} (h : v < l 26) : τ.levels[v]? = some (levelOf m v) := by
  rw [G.levels, ite_eq_left h, (kept_of G.nodes.kept).level (Nat.lt_of_lt_of_le h G.bounds.2.1)]

def sortT : Tm := .obj (.more "ie".toList .num (.last "sort".toList .num))
def sortB : Stmt :=
  need (.and (isNext 0) (.and (.lt (out 1) (x 26)) (.not (.lt (c SORT) (.load .dp (out 1)))))) ;; .set 44 (out 1) ;; walk 44 ;; .set 43 (c 0) ;;
  .ite (.eq (x 44) (c 0)) .skip (.set 43 (c (2 ^ 31))) ;; leaf (.add (c (49 * 2 ^ 58)) (.shl 27 (out 1)))

theorem sort_body : Body sortT sortB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨v, rfl, rfl, hv⟩ := h3.num_iff
  obtain ⟨a0, a1, _⟩ := A
  simp only [Nat.zero_add] at a0 a1
  refine wp_seq (wp_need fun ⟨g1, g2, g0⟩ => ?_)
  have e := (isNext_iff G.nodes g1).symm.trans a0
  have b := G.bounds
  have g2 : rd m .dg 1 < l 26 := g2
  have g0 : ¬ SORT < rd m .dp (rd m .dg 1) := g0
  rw [a1] at g2 g0
  refine wp_seq (wp_set (wp_seq (walk_ok fun u hu => ?_)))
  rw [set_same] at hu
  have hu : u = 0 → Free (levelOf m v) := by simpa only [out, c, Exp.eval, a1] using hu
  refine wp_seq (wp_set (wp_seq ?_))
  have go : ∀ l1, (l1 43 = 0 ∧ Free (levelOf m v) ∨ l1 43 = 2 ^ 31) → (∀ y, y ≠ 43 → y ≠ 44 → l1 y = l y) →
      Ends Pr k (leaf (.add (c (49 * 2 ^ 58)) (.shl 27 (out 1)))) (fun m' l' => ∃ τ', Short.readLine τ (.obj [(.ofList "ie".toList, .num i),
        (.ofList "sort".toList, .num v)]) = some τ' ∧ Good M m0 F n0 τ' m' l' ∧ Same l l') m l1 := by
    intro l1 hK o1
    have W := row_word (k := 49) (J := v) (by decide) (by omega)
    refine wp_mono (leaf_ok (key := "sort") (v := .num v) (T := .sort (levelOf m v)) (W := (49 * 2 ^ 58 + v * 2 ^ 27 % 2 ^ 64) % 2 ^ 64)
      (G.locals fun y hy => o1 y (by omega) (by omega))
      (by rw [o1 31 (by decide) (by decide)]; exact e.symm) (by decide) hi (fun l' _ => by simp only [out, c, Exp.eval, a1])
      (.closed (fun _ => id) (hK.imp (fun h => ⟨h.1, fun ps us => by rw [Tree.instL, h.2]⟩) id))
      (by omega) (by omega) ⟨by omega, fun _ => by rw [W.2]; exact ⟨G.level_lt g2, Nat.le_trans (G.deep g2) (Nat.le_of_not_lt g0)⟩, by omega, by omega⟩ ?_
      (by simp [Short.readTerm, State.level, Json.nat?, G.level g2])) ?_
    · rw [leafOf, ite_eq_right (by omega), ite_eq_left W.1, W.2]
    · rintro m' l' ⟨τ', h, G', o'⟩
      simp only [String.ofList_toList]
      exact ⟨τ', h.1, G', fun y hy => (o' y (by simp; omega)).trans (o1 y (by omega) (by omega))⟩
  have o2 : ∀ y, y ≠ 43 → y ≠ 44 → set (set (set l 44 ((out 1).eval m l)) 44 u) 43 0 y = l y := fun y h1 h2 => by
    rw [set_ne h1, set_ne h2, set_ne h2]
  refine wp_ite (fun hc => wp_skip ?_) fun _ => wp_set ?_
  · have hc : u = 0 := by simpa [Cnd.holds, x, c, Exp.eval, R.set] using hc
    exact go _ (.inl ⟨set_same, hu hc⟩) o2
  · exact go _ (.inr set_same) (fun y h1 h2 => by rw [set_ne h1]; exact o2 y h1 h2)

theorem Encs.nums : ∀ {t ws js}, Encs f t ws js → t = .num → js = ws.map (fun w : Nat => Json.num w) ∧ ∀ w ∈ ws, w < 2 ^ 32
  | _, _, _, .nil, _ => by simp
  | _, _, _, .snoc h h', e => by
    subst e
    obtain ⟨w, rfl, rfl, hw⟩ := h'.num_iff
    obtain ⟨rfl, h2⟩ := Encs.nums h rfl
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, true_and]
    rintro a (h | rfl) <;> [exact h2 a h; exact hw]
termination_by _ _ js => js.length
decreasing_by simp

theorem Encs.num_iff {js} (h : Encs f .num ws js) : js = ws.map (fun w : Nat => Json.num w) ∧ ∀ w ∈ ws, w < 2 ^ 32 := h.nums rfl

theorem Enc.list_iff {t j} (h : Enc f (.list t) ws j) : ∃ us js, ws = js.length :: us ∧ j = .arr js ∧ Encs f t us js := by
  cases h with | list h => exact ⟨_, _, rfl, rfl, h⟩

def constT : Tm := .obj (.more "const".toList (.obj (.more "name".toList .num (.last "us".toList (.list .num))))
  (.last "ie".toList .num))

def levelRound : Stmt :=
  .set 45 (.load .dg (.add (c 2) (x 44))) ;;
  need (.and (.and (.lt (x 45) (x 26)) (.eq (.load .dw (.add (x 46) (.add (c 1) (x 44)))) (x 45)))
    (.not (.lt (.add (.load .xb (nameRow (out 0))) (c 1)) (.load .dp (x 45))))) ;; walk 45 ;;
  .ite (.eq (x 45) (c 0)) .skip (.set 43 (c (2 ^ 31))) ;; .set 44 (.add (x 44) (c 1))

def constB : Stmt :=
  need (.and (.eq (.load .dg (.add (c 2) (out 1))) (.add (x 30) (x 31))) (named (out 0))) ;;
  .set 46 (.low 27 (.load .nd (x 32))) ;; need (.eq (.load .dw (x 46)) (out 1)) ;; .set 43 (c 0) ;; .set 44 (c 0) ;;
  .loop (.lt (x 44) (out 1)) levelRound ;;
  leaf (.add (c (50 * 2 ^ 58)) (.add (.shl 27 (nameRow (out 0))) (x 46)))

theorem const_word {n b : Nat} (hn : n < 2 ^ 31) (hb : b < 2 ^ 27) :
    let w := (50 * 2 ^ 58 + (n * 2 ^ 27 % 2 ^ 64 + b) % 2 ^ 64) % 2 ^ 64
    w / 2 ^ 58 = 50 ∧ row w = n ∧ w % 2 ^ 27 = b := by simp only [row]; omega

theorem mapM_levels (G : Good M m0 F n0 τ m l) : ∀ us : List Nat, (∀ u ∈ us, u < l 26) →
    (us.map (fun w : Nat => Json.num w)).mapM τ.level = some (us.map (levelOf m))
  | [], _ => rfl
  | u :: us, h => by
    have := mapM_levels G us fun u hu => h u (by simp [hu])
    simp [List.mapM_cons, this, State.level, Json.nat?, G.level (h u (by simp))]

theorem const_body : Body constT constB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨_, rfl, h3⟩ := h1.obj_iff
  obtain ⟨_, _, _, _, rfl, h4, h5, rfl⟩ := h3.more_iff
  obtain ⟨n, rfl, rfl, hn⟩ := h4.num_iff
  obtain ⟨_, h6, rfl⟩ := h5.last_iff
  obtain ⟨us, js, rfl, rfl, h7⟩ := h6.list_iff
  obtain ⟨rfl, hu⟩ := h7.num_iff
  obtain ⟨_, h8, rfl⟩ := h2.last_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h8.num_iff
  simp only [List.length_map, List.cons_append, List.nil_append] at A
  obtain ⟨a0, a1, A⟩ := A
  obtain ⟨a2, a3, _⟩ := at_append.mp A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2 a3
  have at2 : ∀ q (h : q < us.length), rd m .dg (2 + q) = us[q] := by
    have : ∀ (us : List Nat) p, At (rd m .dg) p us → ∀ q (h : q < us.length), rd m .dg (p + q) = us[q] := by
      intro us
      induction us with
      | nil => intro p _ q h; cases h
      | cons u us ih =>
        rintro p ⟨h1, h2⟩ q h
        cases q with
        | zero => exact h1
        | succ q => have := ih _ h2 q (by simpa using h); rw [show p + (q + 1) = p + 1 + q by omega]; exact this
    exact this us 2 a2
  have len : us.length < 2 ^ 32 := a1 ▸ rd_lt m .dg 1
  refine wp_seq (wp_need fun ⟨g1, g2⟩ => ?_)
  have few := G.nodes.few
  have e : i = F + l 31 := by
    have g1 : rd m .dg ((2 + rd m .dg 1) % 2 ^ 64) = (l 30 + l 31) % 2 ^ 64 := g1
    rw [a1, Nat.mod_eq_of_lt (by omega), a3, G.nodes.first] at g1; omega
  obtain ⟨g2, gr⟩ := g2
  have hnm : rd m .dg 0 < l 33 := g2
  have en : ∀ l', (nameRow (out 0)).eval m l' = nameAt m n := fun l' => (nameNo_eval (e := out 0) a0).2
  have gr := (nameNo_eval (e := out 0) a0).1.mp gr
  rw [a0] at hnm
  obtain ⟨le, lt⟩ := G.name_le hnm gr
  refine wp_seq (wp_set (wp_seq (wp_need fun g3 => wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_)))))))
  generalize hp : (Exp.low 27 (.load .nd (x 32))).eval m l = p at g3 ⊢
  have p27 : p < 2 ^ 27 := hp ▸ Nat.mod_lt _ (by decide)
  have g3 : rd m .dw p = us.length := by simpa [Cnd.holds, x, out, c, Exp.eval, a1, set_same] using g3
  refine wp_loop (fun m' l' => m' = m ∧ (∀ y, y ∉ [43, 44, 45, 46] → l' y = l y) ∧ l' 46 = p ∧ l' 44 ≤ us.length ∧
    (∀ q (h : q < us.length), q < l' 44 → (us[q] < l 26 ∧ rd m .dw (p + 1 + q) = us[q]) ∧ rd m .dp us[q] ≤ rd m .xb (nameAt m n) + 1) ∧
    (l' 43 = 0 ∧ (∀ q (h : q < us.length), q < l' 44 → Free (levelOf m us[q])) ∨ l' 43 = 2 ^ 31))
    ⟨rfl, fun y hy => by simp at hy; simp [R.set, hy], by simp [R.set], by simp [R.set, c, Exp.eval],
      fun q _ h => by simp [R.set, c, Exp.eval] at h, .inl ⟨by simp [R.set, c, Exp.eval], fun q _ h => by simp [R.set, c, Exp.eval] at h⟩⟩ ?_ ?_
  · rintro k _ m' l1 ⟨rfl, o1, b1, b2, b3, b4⟩ hc
    have hc : l1 44 < us.length := by simpa [Cnd.holds, x, out, c, Exp.eval, a1] using hc
    have hd : (Exp.load .dg (.add (c 2) (x 44))).eval m' l1 = us[l1 44] := by
      simp only [Exp.eval, c, x]; rw [Nat.mod_eq_of_lt (by omega)]; exact at2 _ hc
    refine wp_seq (wp_set (wp_seq (wp_need ?_)))
    rw [hd]
    rintro ⟨⟨g4, g5⟩, g6⟩
    have g6 : rd m' .dp us[l1 44] ≤ rd m' .xb (nameAt m' n) + 1 := by
      have : ¬ (rd m' .xb ((nameRow (out 0)).eval m' (R.set l1 45 us[l1 44])) + 1) % 2 ^ 64 < rd m' .dp us[l1 44] := by simpa only [Cnd.holds, x, c, Exp.eval, set_same] using g6
      rw [en, Nat.mod_eq_of_lt (by have := rd_lt m' .xb (nameAt m' n); simp only [Col.size] at this; omega)] at this
      exact Nat.le_of_not_lt this
    have g4 : us[l1 44] < l 26 := by
      have : us[l1 44] < l1 26 := by simpa [Cnd.holds, x, Exp.eval, R.set] using g4
      rwa [o1 26 (by decide)] at this
    have g5 : rd m' .dw (p + 1 + l1 44) = us[l1 44] := by
      have : rd m' .dw ((p + (1 + l1 44) % 2 ^ 64) % 2 ^ 64) = us[l1 44] := by simpa [Cnd.holds, x, c, Exp.eval, R.set, b1] using g5
      rwa [Nat.mod_eq_of_lt (a := 1 + l1 44) (by omega), Nat.mod_eq_of_lt (by omega), ← Nat.add_assoc] at this
    refine wp_seq (walk_ok fun u hu => ?_)
    rw [set_same] at hu
    have fin : ∀ l2, (∀ y, y ≠ 43 → y ≠ 45 → l2 y = l1 y) → (l2 43 = l1 43 ∧ Free (levelOf m' us[l1 44]) ∨ l2 43 = 2 ^ 31) →
        Ends Pr k (.set 44 (.add (x 44) (c 1))) (fun m'' l' => m'' = m' ∧ (∀ y, y ∉ [43, 44, 45, 46] → l' y = l y) ∧ l' 46 = p ∧
          l' 44 ≤ us.length ∧ (∀ q (h : q < us.length), q < l' 44 → (us[q] < l 26 ∧ rd m' .dw (p + 1 + q) = us[q]) ∧ rd m' .dp us[q] ≤ rd m' .xb (nameAt m' n) + 1) ∧
          (l' 43 = 0 ∧ (∀ q (h : q < us.length), q < l' 44 → Free (levelOf m' us[q])) ∨ l' 43 = 2 ^ 31)) m' l2 := by
      intro l2 o2 h43
      have ev : (Exp.add (x 44) (c 1)).eval m' l2 = l1 44 + 1 := by
        simp only [Exp.eval, x, c, o2 44 (by decide) (by decide)]; omega
      refine wp_set ?_
      rw [ev]
      refine ⟨rfl, fun y hy => ?_, by rw [set_ne (by decide), o2 _ (by decide) (by decide), b1], by rw [set_same]; omega, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        rw [set_ne hy.2.1, o2 y hy.1 hy.2.2.1]; exact o1 y (by simp; omega)
      · rw [set_same]; intro q h1 h2
        by_cases hq : q = l1 44
        · subst hq; exact ⟨⟨g4, g5⟩, g6⟩
        · exact b3 q h1 (by omega)
      · rw [set_same, set_ne (by decide)]
        rcases h43 with ⟨h1, h2⟩ | h1
        · rcases b4 with ⟨h3, h4⟩ | h3
          · refine .inl ⟨h1.trans h3, fun q h5 h6 => ?_⟩
            by_cases hq : q = l1 44
            · subst hq; exact h2
            · exact h4 q h5 (by omega)
          · exact .inr (h1.trans h3)
        · exact .inr h1
    refine wp_seq (wp_ite (fun hc => wp_skip (fin _ (fun y _ h2 => by rw [set_ne h2, set_ne h2]) (.inl ⟨by simp [R.set], hu ?_⟩)))
      fun _ => wp_set (fin _ (fun y h1 h2 => by rw [set_ne h1, set_ne h2, set_ne h2]) (.inr set_same)))
    simpa [Cnd.holds, x, c, Exp.eval, R.set] using hc
  · rintro m' l1 ⟨rfl, o1, b1, b2, b3, b4⟩ hc
    have hc : l1 44 = us.length := by
      have : ¬ l1 44 < us.length := by simpa [Cnd.holds, x, out, c, Exp.eval, a1] using hc
      omega
    have W := const_word (n := nameAt m' n) (b := p) lt p27
    have it : items m' p = us := by
      rw [items, g3]
      refine List.ext_getElem (by simp) fun q h1 h2 => ?_
      simpa using (b3 q h2 (by omega)).1.2
    have all : ∀ u ∈ us, u < l 26 := fun u hu => by
      obtain ⟨q, h1, rfl⟩ := List.getElem_of_mem hu; exact (b3 q h1 (by omega)).1.1
    have most : ∀ u ∈ us, rd m' .dp u ≤ rd m' .xb (nameAt m' n) + 1 := fun u hu => by
      obtain ⟨q, h1, rfl⟩ := List.getElem_of_mem hu; exact (b3 q h1 (by omega)).2
    refine wp_mono (leaf_ok (key := "const") (v := .obj [("name", .num n), ("us", .arr (us.map fun w : Nat => Json.num w))])
      (T := .const (nameOf m' (nameAt m' n)) (us.map (levelOf m')))
      (W := (50 * 2 ^ 58 + (nameAt m' n * 2 ^ 27 % 2 ^ 64 + p) % 2 ^ 64) % 2 ^ 64) (G.locals fun y hy => o1 y (by simp; omega))
      (by rw [o1 31 (by decide)]; exact e) (by decide) hi
      (fun l' h => by simp only [c, x, Exp.eval, en, h 46 (by decide) (by decide) (by decide), b1])
      (.closed (fun _ => id) (b4.imp (fun h => ⟨h.1, fun ps ls => ?_⟩) id))
      (by omega) (by omega) ⟨by omega, by omega, fun _ => by rw [W.2.1, W.2.2, it]; exact ⟨le, fun u hu => ⟨G.level_lt (all u hu), Nat.le_trans (G.deep (all u hu)) (most u hu)⟩⟩, by omega⟩ ?_ ?_) ?_
    · rw [Tree.instL, List.map_map]
      congr 1
      refine List.map_congr_left fun u hu => ?_
      obtain ⟨q, h1, rfl⟩ := List.getElem_of_mem hu
      exact h.2 q h1 (by omega) ps ls
    · rw [leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left W.1, W.2.1, W.2.2, it]
    · simp [Short.readTerm, List.lookup, State.name, Json.nat?, Json.list?, G.name hnm gr, mapM_levels G us all]
    · rintro m'' l' ⟨τ', h, G', o'⟩
      simp only [String.ofList_toList]
      exact ⟨τ', h.2, G', fun y hy => (o' y (by simp; omega)).trans (o1 y (by simp; omega))⟩

def dpE (e : Exp) : Exp := .load .dp e

def levelIs (w : Exp) (d : Cnd) : Stmt :=
  need (.and (.and (.and (.eq (out 0) (x 26)) (.and (.lt (x 26) (.load .gl (c 35))) (.lt (x 26) (c (2 ^ 31))))) (.eq (.load .rl (x 26)) w)) d) ;; .set 26 (.add (x 26) (c 1))

theorem levelIs_ok {w : Exp} {d : Cnd} {W i : Nat} {T : RawLevel} {key : String} {v : Json} (G : Good M m0 F n0 τ m l) (a0 : rd m .dg 0 = i)
    (hi : i < 2 ^ 32) (hk : key ∉ ["in", "il", "ie"]) (hw : w.eval m l = W)
    (hT : rd m .rl i = W → i = l 26 → d.holds m l → levelOf m i = T ∧ LevelOk m i) (hr : τ.readLevel key v = some T) :
    Ends Pr k (levelIs w d) (fun m' l' => ∃ τ', Short.readLine τ (.obj [("il", .num i), (key, v)]) = some τ' ∧ Good M m0 F n0 τ' m' l' ∧
      Same l l') m l := by
  refine wp_seq (wp_need fun ⟨⟨⟨g1, g0, g4⟩, g2⟩, g3⟩ => wp_set ?_)
  have g4 : l 26 < 2 ^ 31 := g4
  have g1 : rd m .dg 0 = l 26 := g1
  have g0 : l 26 < levelCount m := g0
  have g2 : rd m .rl (l 26) = w.eval m l := g2
  have e := a0.symm.trans g1
  obtain ⟨hT, hl⟩ := hT (by rw [e, ← hw]; exact g2) e g3
  have kp := G.nodes.kept
  have hn : i ∉ τ.levels := fun h => by
    have := Std.HashMap.isSome_getElem?_iff_mem.mpr h
    rw [G.levels, ite_eq_right (by omega)] at this; cases this
  have ev : (Exp.add (x 26) (c 1)).eval m l = l 26 + 1 := by simp only [x, c, Exp.eval]; omega
  rw [ev]
  have o : ∀ y, y ≠ 26 → set l 26 (l 26 + 1) y = l y := fun y h => set_ne h
  refine ⟨{ τ with levels := τ.levels.insert i T }, by simp [Short.readLine, Short.define, hk, hr, Json.nat?, hn],
    ⟨?_, ?_, fun v => ?_, ?_, fun j hj h0 => ?_, by rw [o _ (by decide)]; exact G.decls, G.like⟩, fun y hy => o y (by omega)⟩
  · have := G.nodes.frame (m' := m) (l' := set l 26 (l 26 + 1)) (fun _ _ _ => rfl) ⟨o _ (by decide), o _ (by decide), o _ (by decide)⟩
    exact ⟨this.first, this.few, this.dense, this.kept, this.low, this.own, this.blank, this.ids, this.old, this.next⟩
  · rw [o _ (by decide)]; exact G.names
  · show (τ.levels.insert i T)[v]? = _
    rw [Std.HashMap.getElem?_insert, set_same]; simp only [beq_iff_eq]
    split
    · subst ‹i = v›; rw [ite_eq_left (by omega), ← hT, (kept_of kp).level (by have q : levelCount m = levelCount m0 := kp .gl (by decide) _; omega)]
    · rw [G.levels]; by_cases h : v < l 26
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]
  · have := G.bounds; have q : levelCount m = levelCount m0 := kp .gl (by decide) _
    rw [set_same]; exact ⟨by omega, by omega, by omega⟩
  · rw [set_same] at hj
    by_cases h : j = i
    · subst h; have lt : l 26 < levelCount m0 := by have q : levelCount m = levelCount m0 := kp .gl (by decide) _; omega
      simpa only [LevelOk, lastName, kp .rl (by decide), kp .gl (by decide), kp .dp (by decide), (kept_of kp).level (e ▸ lt : j < levelCount m0)] using hl
    · exact G.levelsOk j (by omega) h0

def succT : Tm := .obj (.more "il".toList .num (.last "succ".toList .num))
def succB : Stmt := need (.lt (out 1) (x 26)) ;; levelIs (.shl 31 (out 1)) (.lt (dpE (out 1)) (dpE (x 26)))
def paramT : Tm := .obj (.more "il".toList .num (.last "param".toList .num))
def paramB : Stmt := need (named (out 1)) ;; levelIs (.add (c (2 ^ 62)) (.shl 31 (nameRow (out 1)))) (.lt (c 0) (dpE (x 26)))
def twoT (key : String) : Tm := .obj (.more "il".toList .num (.last key.toList (.list .num)))
def twoB (kind : Nat) : Stmt :=
  need (.and (.eq (out 1) (c 2)) (.and (.lt (out 2) (x 26)) (.lt (out 3) (x 26)))) ;;
  levelIs (.add (c (kind * 2 ^ 62)) (.add (.shl 31 (out 2)) (out 3))) (.and (.not (.lt (dpE (x 26)) (dpE (out 2)))) (.not (.lt (dpE (x 26)) (dpE (out 3)))))

theorem succ_body : Body succT succB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨v, rfl, rfl, hv⟩ := h3.num_iff
  obtain ⟨a0, a1, _⟩ := A
  simp only [Nat.zero_add] at a0 a1
  refine wp_seq (wp_need fun g => ?_)
  have b := G.bounds
  have g : rd m .dg 1 < l 26 := g
  rw [a1] at g
  simp only [String.ofList_toList]
  refine levelIs_ok (T := .succ (levelOf m v)) (W := v * 2 ^ 31) G a0 hi (by decide)
    (by simp only [out, c, Exp.eval, a1]; omega) (fun h he hd => ?_) (by simp [State.readLevel, State.level, Json.nat?, G.level g])
  have h1 : left (rd m .rl i) = v := by rw [h, left]; omega
  have h2 : rd m .rl i / 2 ^ 62 = 0 := by omega
  have hd : rd m .dp v < rd m .dp i := by have : rd m .dp (rd m .dg 1) < rd m .dp (l 26) := hd; rwa [a1, ← he] at this
  refine ⟨?_, by omega, by omega, by omega, depth_le (by omega) (fun _ => ?_) (by omega)⟩
  · rw [levelOf]
    simp only [h1]
    rw [ite_eq_right (by omega), ite_eq_left h2, ite_eq_left (by omega)]
  · rw [h1]; exact ⟨by omega, Nat.lt_of_le_of_lt (G.deep g) hd⟩

theorem param_body : Body paramT paramB := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨v, rfl, rfl, hv⟩ := h3.num_iff
  obtain ⟨a0, a1, _⟩ := A
  simp only [Nat.zero_add] at a0 a1
  refine wp_seq (wp_need fun ⟨g, gr⟩ => ?_)
  have g : rd m .dg 1 < l 33 := g
  have en := nameNo_eval (m := m) (l := l) (e := out 1) a1
  have gr := en.1.mp gr
  rw [a1] at g
  obtain ⟨le, lt⟩ := G.name_le g gr
  have hN := G.name g gr
  generalize nameAt m v = r at en le lt hN
  simp only [String.ofList_toList]
  refine levelIs_ok (T := .param (nameOf m r)) (W := 2 ^ 62 + r * 2 ^ 31) G a0 hi (by decide)
    (by simp only [c, Exp.eval, en.2]; omega) (fun h he hd => ?_) (by simp [State.readLevel, State.name, Json.nat?, hN])
  have h1 : left (rd m .rl i) = r := by rw [h, left]; omega
  have h2 : rd m .rl i / 2 ^ 62 = 1 := by omega
  have b := G.bounds
  have hd : 0 < rd m .dp i := by have : 0 < rd m .dp (l 26) := hd; rwa [← he] at this
  refine ⟨?_, fun _ => by rw [h1]; exact le, by omega, by omega, depth_le (fun _ => hd) (by omega) (by omega)⟩
  rw [levelOf]
  simp only [h1]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

theorem two_body {key : String} {kind : Nat} (hk : kind = 2 ∧ key = "max" ∨ kind = 3 ∧ key = "imax") : Body (twoT key) (twoB kind) := by
  intro Pr k M m0 F n0 τ m l ws j E A G
  obtain ⟨_, rfl, h0⟩ := E.obj_iff
  obtain ⟨_, _, _, _, rfl, h1, h2, rfl⟩ := h0.more_iff
  obtain ⟨i, rfl, rfl, hi⟩ := h1.num_iff
  obtain ⟨_, h3, rfl⟩ := h2.last_iff
  obtain ⟨us, js, rfl, rfl, h4⟩ := h3.list_iff
  obtain ⟨rfl, hu⟩ := h4.num_iff
  simp only [List.length_map, List.cons_append, List.nil_append] at A
  obtain ⟨a0, a1, A⟩ := A
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 A
  refine wp_seq (wp_need fun ⟨g1, g2, g3⟩ => ?_)
  have g1 : rd m .dg 1 = 2 := g1
  match us, a1.symm.trans g1 with
  | [a, b], _ =>
  obtain ⟨a2, a3, _⟩ := A
  have g2 : rd m .dg 2 < l 26 := g2
  have g3 : rd m .dg 3 < l 26 := g3
  have b31 := G.bounds
  rw [a2] at g2; rw [a3] at g3
  have ha := hu a (by simp)
  have hb := hu b (by simp)
  simp only [String.ofList_toList]
  refine levelIs_ok (T := if kind = 2 then .max (levelOf m a) (levelOf m b) else .imax (levelOf m a) (levelOf m b))
    (W := kind * 2 ^ 62 + (a * 2 ^ 31 + b)) G a0 hi (by rcases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide)
    (by simp only [out, c, Exp.eval, a2, a3]; omega) (fun h he hd => ?_)
    (by rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [State.readLevel, State.level, Json.nat?, G.level g2, G.level g3])
  have h1 : left (rd m .rl i) = a := by rw [h, left]; omega
  have h2 : right (rd m .rl i) = b := by rw [h, right]; omega
  have h3 : rd m .rl i / 2 ^ 62 = kind := by omega
  obtain ⟨d1, d2⟩ : rd m .dp a ≤ rd m .dp i ∧ rd m .dp b ≤ rd m .dp i := by
    obtain ⟨d1, d2⟩ := hd
    have d1 : ¬ rd m .dp (l 26) < rd m .dp (rd m .dg 2) := d1
    have d2 : ¬ rd m .dp (l 26) < rd m .dp (rd m .dg 3) := d2
    rw [a2, ← he] at d1; rw [a3, ← he] at d2; exact ⟨Nat.le_of_not_lt d1, Nat.le_of_not_lt d2⟩
  refine ⟨?_, by omega, by omega, by omega, depth_le (by omega) (by omega) fun _ => ?_⟩
  rotate_left
  · rw [h1, h2]; exact ⟨⟨by omega, Nat.le_trans (G.deep g2) d1⟩, by omega, Nat.le_trans (G.deep g3) d2⟩
  rw [levelOf]
  simp only [h1, h2, h3]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (show a < i by omega),
    ite_eq_left (show b < i by omega)]

end Soulgem.Reader
