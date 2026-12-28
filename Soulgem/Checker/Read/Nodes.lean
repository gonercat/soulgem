module

public import Soulgem.Checker.Read.GenAll
public import Soulgem.Checker.Read.Meaning
public import Soulgem.Checker.Read.Summary
public import Soulgem.Statement.Spells

@[expose] public section

namespace Soulgem.Reader

open R

/-! Column `rn` has the id of every node of the run, `rb` one bit for each frozen node, `rc` the count of frozen nodes
before each word of `rb`. Locals: 30 first number of the run, 31 nodes read, 32 next frozen id, 33 names known, 34 end
of input, 35 continue, 36 to 38 children, 39 node. -/

def x (n : Nat) : Exp := .var n
def c (n : Nat) : Exp := .lit n
def out (n : Nat) : Exp := .load .dg (c n)

def frozen (v : Exp) : Cnd := .eq (.low 1 (.shrv (.load .rb (.shr 5 v)) (.low 5 v))) (c 1)

def place (v : Exp) : Exp :=
  .add (.load .rc (.shr 5 v)) (.pop (.and (.load .rb (.shr 5 v)) (.sub (.shlv (c 1) (.low 5 v)) (c 1))))

def child (r : Nat) (v : Exp) : Stmt :=
  .set 42 v ;;
  .ite (.lt (.sub (x 42) (x 30)) (x 31)) (.set r (.load .rn (.sub (x 42) (x 30))))
    (.set r (place (x 42)) ;;
      need (.and (.lt (x 42) (x 30)) (.and (frozen (x 42)) (.lt (x r) (c (2 ^ 30))))))

/-- Bit 30 keeps the place out of the frozen part whatever the local is. -/
def up : Exp := .or (c (2 ^ 30)) (x 31)

def settle (old : Cnd) (new : Stmt) (mask : Exp) : Stmt :=
  need (.lt (x 31) (c (2 ^ 30 - 1))) ;;
  .set 42 (.add (x 30) (x 31)) ;;
  .ite (frozen (x 42))
    (.set 39 (x 32) ;; .set 32 (.add (x 32) (c 1)) ;;
      need (.and (.eq (place (x 42)) (x 39)) (.and (.lt (x 39) (c (2 ^ 30))) (.and old (.eq (.load .mk (x 39)) mask)))) ;;
      .store .nd up (c 0))
    (.set 39 up ;; .store .mk up mask ;; new) ;;
  .store .rn (x 31) (x 39) ;; .set 31 (.add (x 31) (c 1))

def Frozen (m : Mem) (v : Nat) : Prop := (frozen (.lit v)).holds m fun _ => 0
def placeOf (m : Mem) (v : Nat) : Nat := (place (.lit v)).eval m fun _ => 0

variable {Pr : Fn → Stmt} {k : Nat} {m m0 m' m'' : Mem} {l l' : Loc} {F n0 J : Nat} {τ : State} {Q : Mem → Loc → Prop}

theorem frozen_holds {v : Exp} : (frozen v).holds m l ↔ Frozen m (v.eval m l) := .rfl
theorem place_eval {v : Exp} : (place v).eval m l = placeOf m (v.eval m l) := rfl

theorem up_eval {j : Nat} (h : l 31 = j) (hj : j < 2 ^ 30) : up.eval m l = 2 ^ 30 + j := by
  show 2 ^ 30 ||| l 31 = _
  rw [h]; simpa using (Nat.two_pow_add_eq_or_of_lt hj 1).symm

structure Held (m : Mem) (e : Nat) (t : Tree) : Prop where
  lt : e < 2 ^ 31
  reps : Reps m e t

theorem Held.note {e : Nat} {t : Tree} (h : Held m e t) : Noted (rd m .mk e) t := h.reps.tree ▸ h.reps.wf.note

theorem Held.move {e : Nat} {t : Tree} (h : Held m e t) (K : Fixes m m') (hc : ∀ i ≤ e, SameCells m m' i) : Held m' e t :=
  ⟨h.lt, K.reps h.reps hc⟩

def written : List Col := [.nd, .mk, .wt, .jw, .rn, .dg, .cp, .ci, .pr]

theorem kept_of (h : ∀ c, c ∉ written → ∀ i, rd m' c i = rd m c i) : Fixes m m' :=
  .of (fun c hc => h c ((by decide : ∀ c ∈ tableCols, c ∉ written) c hc)) fun i _ => h .gl (by decide) i

structure Nodes (m0 m : Mem) (l : Loc) (F n0 : Nat) (τ : State) : Prop where
  first : l 30 = F
  few : F + l 31 ≤ 2 ^ 32 ∧ l 31 < 2 ^ 30
  dense : ∀ v, τ.terms[v]?.isSome ↔ v < F + l 31
  kept : ∀ c, c ∉ written → ∀ i, rd m c i = rd m0 c i
  low : ∀ i < 2 ^ 30, rd m .nd i = rd m0 .nd i ∧ rd m .mk i = rd m0 .mk i
  own : ∀ j < l 31, rd m .nd (2 ^ 30 + j) / 2 ^ 58 = 51 ∨ rd m .nd (2 ^ 30 + j) / 2 ^ 58 = 52 →
    row (rd m .nd (2 ^ 30 + j)) = j
  blank : ∀ j < l 31, Frozen m0 (F + j) → rd m .nd (2 ^ 30 + j) = 0
  ids : ∀ j < l 31, ∃ t, τ.terms[F + j]? = some t ∧ Held m (rd m .rn j) t ∧
    (Frozen m0 (F + j) ∧ rd m .rn j = placeOf m0 (F + j) ∧ rd m .rn j < 2 ^ 30 ∨
      ¬ Frozen m0 (F + j) ∧ rd m .rn j = 2 ^ 30 + j)
  old : ∀ v < F, Frozen m0 v → placeOf m0 v < 2 ^ 30 → ∃ t, τ.terms[v]? = some t ∧ Held m0 (placeOf m0 v) t
  next : n0 ≤ l 32 ∧ l 32 ≤ 2 ^ 30 ∧
    ∀ e, n0 ≤ e → e < l 32 → ∃ j < l 31, Frozen m0 (F + j) ∧ placeOf m0 (F + j) = e

theorem Nodes.frozen_eq (N : Nodes m0 m l F n0 τ) (v : Nat) : (Frozen m v ↔ Frozen m0 v) ∧ placeOf m v = placeOf m0 v := by
  simp only [Frozen, placeOf, frozen, place, c, Cnd.holds, Exp.eval, N.kept .rb (by decide), N.kept .rc (by decide),
    and_self]

theorem Nodes.held (N : Nodes m0 m l F n0 τ) {e : Nat} {t : Tree} (he : e < 2 ^ 30) (h : Held m0 e t) : Held m e t :=
  have K := kept_of N.kept
  h.move K fun i hi => K.cells_low (by omega) (N.low i (by omega))

structure Fresh (m m' : Mem) (J : Nat) : Prop where
  kept : ∀ c, c ∉ written → ∀ i, rd m' c i = rd m c i
  node : ∀ i < 2 ^ 30 + J, rd m' .nd i = rd m .nd i ∧ rd m' .mk i = rd m .mk i
  part : ∀ i < 3 * J, rd m' .wt i = rd m .wt i ∧ rd m' .jw i = rd m .jw i
  ids : ∀ j < J, rd m' .rn j = rd m .rn j

theorem Fresh.trans (h : Fresh m m' J) (h' : Fresh m' m'' J) : Fresh m m'' J where
  kept c hc i := (h'.kept c hc i).trans (h.kept c hc i)
  node i hi := ⟨(h'.node i hi).1.trans (h.node i hi).1, (h'.node i hi).2.trans (h.node i hi).2⟩
  part i hi := ⟨(h'.part i hi).1.trans (h.part i hi).1, (h'.part i hi).2.trans (h.part i hi).2⟩
  ids j hj := (h'.ids j hj).trans (h.ids j hj)

theorem Fresh.scratch (h : ∀ c i, c ≠ .dg → c ∉ [Col.cp, .ci, .pr] → rd m' c i = rd m c i) : Fresh m m' J where
  kept c hc i := h c i (fun e => hc (e ▸ by decide)) fun e => hc ((by decide : ∀ c ∈ [Col.cp, .ci, .pr], c ∈ written) c e)
  node _ _ := ⟨h _ _ (by decide) (by decide), h _ _ (by decide) (by decide)⟩
  part _ _ := ⟨h _ _ (by decide) (by decide), h _ _ (by decide) (by decide)⟩
  ids _ _ := h _ _ (by decide) (by decide)

theorem Fresh.store {c : Col} {i v : Nat} (hJ : J < 2 ^ 30)
    (h : (c = .nd ∨ c = .mk) ∧ i = 2 ^ 30 + J ∨ (c = .wt ∨ c = .jw) ∧ (3 * J ≤ i ∧ i < 3 * J + 3) ∨ c = .rn ∧ i = J) :
    Fresh m (wr m c i v) J where
  kept c' hc j := rd_wr_col (by rintro rfl; revert hc; rcases h with ⟨rfl | rfl, _⟩ | ⟨rfl | rfl, _⟩ | ⟨rfl, _⟩ <;> decide) ..
  node j hj := by constructor <;> (rw [rd_wr, ite_eq_right]; rintro ⟨rfl, e⟩; simp at h; omega)
  part j hj := by constructor <;> (rw [rd_wr, ite_eq_right]; rintro ⟨rfl, e⟩; simp at h; omega)
  ids j hj := by rw [rd_wr, ite_eq_right]; rintro ⟨rfl, e⟩; simp at h; omega

theorem Nodes.held_fresh (N : Nodes m0 m l F n0 τ) (W : Fresh m m' (l 31)) {e : Nat} {t : Tree}
    (he : e < 2 ^ 30 + l 31) (h : Held m e t) : Held m' e t := by
  have K := kept_of W.kept
  have few := N.few
  refine h.move K fun i hi => ?_
  have e1 := W.node i (by omega)
  by_cases h30 : i < 2 ^ 30
  · exact K.cells_low h30 e1
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 ^ 30 + j := ⟨i - 2 ^ 30, by omega⟩
    have o := N.own j (by omega)
    refine ⟨e1, fun hk a ha => ?_, fun hk a ha => ?_⟩
    · simp only [letCell, e1.1, ite_eq_right h30, o (.inl hk)]; exact (W.part _ (by omega)).1
    · simp only [projCell, e1.1, ite_eq_right h30, o (.inr hk)]; exact (W.part _ (by omega)).2

theorem Nodes.id_lt (N : Nodes m0 m l F n0 τ) {j : Nat} (hj : j < l 31) : rd m .rn j < 2 ^ 30 + l 31 := by
  obtain ⟨_, _, _, h | h⟩ := N.ids j hj <;> omega

theorem Nodes.frame_cp (N : Nodes m0 m l F n0 τ) (h : ∀ c i, c ≠ .dg → c ∉ [Col.cp, .ci, .pr] → rd m' c i = rd m c i)
    (h1 : l' 30 = l 30 ∧ l' 31 = l 31 ∧ l' 32 = l 32) : Nodes m0 m' l' F n0 τ := by
  have W : Fresh m m' (l 31) := .scratch h
  obtain ⟨a, b, d⟩ := h1
  refine ⟨a ▸ N.first, b ▸ N.few, b ▸ N.dense, fun c hc i => (W.kept c hc i).trans (N.kept c hc i), fun i hi => ?_,
    fun j hj => ?_, fun j hj hf => ?_, fun j hj => ?_, N.old, by rw [b, d]; exact N.next⟩
  · rw [h _ _ (by decide) (by decide), h _ _ (by decide) (by decide)]; exact N.low i hi
  · rw [h _ _ (by decide) (by decide)]; exact N.own j (b ▸ hj)
  · rw [h _ _ (by decide) (by decide)]; exact N.blank j (b ▸ hj) hf
  · obtain ⟨t, e1, e2, e3⟩ := N.ids j (b ▸ hj)
    rw [h _ _ (by decide) (by decide)]
    exact ⟨t, e1, N.held_fresh W (N.id_lt (b ▸ hj)) e2, e3⟩

theorem Nodes.frame (N : Nodes m0 m l F n0 τ) (h : ∀ c i, c ≠ .dg → rd m' c i = rd m c i)
    (h1 : l' 30 = l 30 ∧ l' 31 = l 31 ∧ l' 32 = l 32) : Nodes m0 m' l' F n0 τ :=
  N.frame_cp (fun c i hc _ => h c i hc) h1

theorem Nodes.add (N : Nodes m0 m l F n0 τ) {T : Tree} (few : F + l 31 < 2 ^ 32) (lt : l 31 < 2 ^ 30 - 1) (W : Fresh m m' (l 31))
    (hT : Held m' (rd m' .rn (l 31)) T) (h30 : l' 30 = l 30) (h31 : l' 31 = l 31 + 1)
    (own : rd m' .nd (2 ^ 30 + l 31) / 2 ^ 58 = 51 ∨ rd m' .nd (2 ^ 30 + l 31) / 2 ^ 58 = 52 →
      row (rd m' .nd (2 ^ 30 + l 31)) = l 31) (blank : Frozen m0 (F + l 31) → rd m' .nd (2 ^ 30 + l 31) = 0)
    (id : Frozen m0 (F + l 31) ∧ rd m' .rn (l 31) = placeOf m0 (F + l 31) ∧ rd m' .rn (l 31) < 2 ^ 30 ∧
        l 32 = placeOf m0 (F + l 31) ∧ l' 32 = l 32 + 1 ∨
      ¬ Frozen m0 (F + l 31) ∧ rd m' .rn (l 31) = 2 ^ 30 + l 31 ∧ l' 32 = l 32) :
    Nodes m0 m' l' F n0 { τ with terms := τ.terms.insert (F + l 31) T } := by
  have get : ∀ v, (τ.terms.insert (F + l 31) T)[v]? = if F + l 31 = v then some T else τ.terms[v]? := fun v => by
    rw [Std.HashMap.getElem?_insert]; simp only [beq_iff_eq]
  refine ⟨h30 ▸ N.first, by omega, fun v => ?_, fun c hc i => (W.kept c hc i).trans (N.kept c hc i), fun i hi => ?_,
    fun j hj => ?_, fun j hj hf => ?_, fun j hj => ?_, fun v hv hf hp => ?_, ?_⟩
  · show (τ.terms.insert (F + l 31) T)[v]?.isSome ↔ _
    rw [get]; split
    · simp; omega
    · rw [N.dense]; omega
  · rw [(W.node i (by omega)).1, (W.node i (by omega)).2]; exact N.low i hi
  · by_cases h : j = l 31
    · subst h; exact own
    · rw [(W.node _ (by omega)).1]; exact N.own j (by omega)
  · by_cases h : j = l 31
    · subst h; exact blank hf
    · rw [(W.node _ (by omega)).1]; exact N.blank j (by omega) hf
  · show ∃ t, (τ.terms.insert (F + l 31) T)[F + j]? = some t ∧ _
    rw [get]
    by_cases h : j = l 31
    · subst h
      exact ⟨T, ite_eq_left rfl, hT, id.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) fun h => ⟨h.1, h.2.1⟩⟩
    · obtain ⟨t, e1, e2, e3⟩ := N.ids j (by omega)
      rw [ite_eq_right (by omega), W.ids j (by omega)]
      exact ⟨t, e1, N.held_fresh W (N.id_lt (by omega)) e2, e3⟩
  · obtain ⟨t, e1, e2⟩ := N.old v hv hf hp
    exact ⟨t, by show (τ.terms.insert (F + l 31) T)[v]? = _; rw [get, ite_eq_right (by omega)]; exact e1, e2⟩
  · obtain ⟨a1, a2, a3⟩ := N.next
    rcases id with ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b5⟩
    · refine ⟨by omega, by omega, fun e h1 h2 => ?_⟩
      by_cases h : e = l 32
      · exact ⟨l 31, by omega, b1, by omega⟩
      · obtain ⟨j, h3, h4⟩ := a3 e h1 (by omega); exact ⟨j, by omega, h4⟩
    · rw [b5]; exact ⟨a1, a2, fun e h1 h2 => let ⟨j, h3, h4⟩ := a3 e h1 h2; ⟨j, by omega, h4⟩⟩

theorem child_ok {r : Nat} {v : Exp} (N : Nodes m0 m l F n0 τ) (hv : v.eval m l < 2 ^ 32) (hr : 36 ≤ r ∧ r ≤ 38)
    (h : ∀ l', (∀ y, y ≠ 42 → y ≠ r → l' y = l y) → l' r < 2 ^ 30 + l 31 →
      ∀ t, τ.terms[v.eval m l]? = some t → Held m (l' r) t → Q m l') : Ends Pr k (child r v) Q m l := by
  have few := N.few
  have first := N.first
  refine wp_seq (wp_set ?_)
  generalize v.eval m l = w at hv h ⊢
  have e30 : R.set l 42 w 30 = l 30 := set_ne (by decide)
  have e31 : R.set l 42 w 31 = l 31 := set_ne (by decide)
  have fin : ∀ e, (e < 2 ^ 30 + l 31 ∧ ∃ t, τ.terms[w]? = some t ∧ Held m e t) → Q m (R.set (R.set l 42 w) r e) := by
    rintro e ⟨h1, t, h2, h3⟩
    refine h _ (fun y h4 h5 => by rw [set_ne h5, set_ne h4]) (by rwa [set_same]) t h2 (by rwa [set_same])
  refine wp_ite (fun hc => wp_set ?_) fun hc => wp_seq (wp_set (wp_need fun hn => ?_)) <;>
    simp only [Cnd.holds, Exp.eval, x, e30, e31, set_same] at hc ⊢
  · have hw : (w + 2 ^ 64 - l 30) % 2 ^ 64 = w - F ∧ F ≤ w ∧ w - F < l 31 := by omega
    refine fin _ ?_
    rw [hw.1]
    obtain ⟨t, h1, h2, _⟩ := N.ids _ hw.2.2
    exact ⟨N.id_lt hw.2.2, t, by rwa [Nat.add_sub_cancel' hw.2.1] at h1, h2⟩
  · rw [place_eval] at hn ⊢
    simp only [Cnd.holds, frozen_holds, Exp.eval, x, c, set_same, set_ne (show 42 ≠ r by omega),
      set_ne (show 30 ≠ r by omega), e30] at hn ⊢
    obtain ⟨h1, h2, h3⟩ := hn
    rw [(N.frozen_eq w).1] at h2; rw [(N.frozen_eq w).2] at h3
    obtain ⟨t, h4, h5⟩ := N.old w (by omega) h2 h3
    refine fin _ ?_
    rw [(N.frozen_eq w).2]
    exact ⟨by omega, t, h4, N.held h3 h5⟩

theorem settle_ok {old : Cnd} {new : Stmt} {mask : Exp} {T : Tree} {K : Nat} (N : Nodes m0 m l F n0 τ)
    (few : F + l 31 < 2 ^ 32) (note : Noted K T)
    (hm : ∀ l', (∀ y, y ≠ 32 → y ≠ 39 → y ≠ 42 → l' y = l y) → mask.eval m l' = K)
    (ho : ∀ l', (∀ y, y ≠ 32 → y ≠ 39 → y ≠ 42 → l' y = l y) → l' 39 < 2 ^ 30 → Noted (rd m .mk (l' 39)) T →
      old.holds m l' → Reps m (l' 39) T)
    (hn : ∀ m1 l', (∀ y, y ≠ 32 → y ≠ 39 → y ≠ 42 → l' y = l y) → l' 39 = 2 ^ 30 + l 31 → Fresh m m1 (l 31) →
      (∀ c i, c ≠ .mk → rd m1 c i = rd m c i) → Noted (rd m1 .mk (2 ^ 30 + l 31)) T →
      Ends Pr k new (fun m2 l2 => l2 = l' ∧ Fresh m1 m2 (l 31) ∧
        Reps m2 (2 ^ 30 + l 31) T ∧
        (rd m2 .nd (2 ^ 30 + l 31) / 2 ^ 58 = 51 ∨ rd m2 .nd (2 ^ 30 + l 31) / 2 ^ 58 = 52 →
          row (rd m2 .nd (2 ^ 30 + l 31)) = l 31)) m1 l')
    (h : ∀ m' l', Nodes m0 m' l' F n0 { τ with terms := τ.terms.insert (F + l 31) T } →
      (∀ y, y ∉ [31, 32, 39, 42] → l' y = l y) → (∀ c, c ∉ written → ∀ i, rd m' c i = rd m c i) → Q m' l') :
    Ends Pr k (settle old new mask) Q m l := by
  refine wp_seq (wp_need fun lt => ?_)
  have lt : l 31 < 2 ^ 30 - 1 := lt
  have first := N.first
  have next := N.next
  have fr := N.frozen_eq (F + l 31)
  have num : (l 30 + l 31) % 2 ^ 64 = F + l 31 := by omega
  have last : ∀ m1 l1 e, (∀ y, y ≠ 32 → y ≠ 39 → y ≠ 42 → l1 y = l y) → l1 39 = e → e < 2 ^ 31 → Fresh m m1 (l 31) →
      Reps m1 e T →
      (rd m1 .nd (2 ^ 30 + l 31) / 2 ^ 58 = 51 ∨ rd m1 .nd (2 ^ 30 + l 31) / 2 ^ 58 = 52 →
        row (rd m1 .nd (2 ^ 30 + l 31)) = l 31) → (Frozen m0 (F + l 31) → rd m1 .nd (2 ^ 30 + l 31) = 0) →
      (Frozen m0 (F + l 31) ∧ e = placeOf m0 (F + l 31) ∧ e < 2 ^ 30 ∧ l 32 = placeOf m0 (F + l 31) ∧ l1 32 = l 32 + 1 ∨
        ¬ Frozen m0 (F + l 31) ∧ e = 2 ^ 30 + l 31 ∧ l1 32 = l 32) →
      Ends Pr k (.store .rn (x 31) (x 39) ;; .set 31 (.add (x 31) (c 1))) Q m1 l1 := by
    intro m1 l1 e hl h39 he W ht own blank id
    refine wp_seq (wp_store (wp_set ?_))
    have e31 := hl 31 (by decide) (by decide) (by decide)
    simp only [Exp.eval, x, c, e31, h39]
    rw [Nat.mod_eq_of_lt (by omega)]
    have o : ∀ c i, c ≠ .rn → rd (wr m1 .rn (l 31) e) c i = rd m1 c i := fun c i hc => rd_wr_col hc ..
    have W2 : Fresh m (wr m1 .rn (l 31) e) (l 31) := W.trans (.store (by omega) (.inr (.inr ⟨rfl, rfl⟩)))
    have eid : rd (wr m1 .rn (l 31) e) .rn (l 31) = e := by
      rw [rd_wr_same]; exact Nat.mod_eq_of_lt (by simp only [Col.size]; omega)
    refine h _ _ (N.add few lt W2 ?_ (by rw [set_ne (by decide), hl 30 (by decide) (by decide) (by decide)]) set_same ?_ (by rw [o _ _ (by decide)]; exact blank) ?_)
      (fun y hy => ?_) W2.kept
    · rw [eid]
      have K1 : Fixes m1 (wr m1 .rn (l 31) e) :=
        .of (fun c hc i => o c i ((by decide : ∀ c ∈ tableCols, c ≠ .rn) c hc)) fun i _ => o .gl i (by decide)
      refine ⟨he, K1.reps ht fun i _ => ⟨⟨o _ _ (by decide), o _ _ (by decide)⟩, fun _ a _ => ?_, fun _ a _ => ?_⟩⟩
      · simp only [letCell, o .nd _ (by decide)]; split <;> exact o _ _ (by decide)
      · simp only [projCell, o .nd _ (by decide)]; split <;> exact o _ _ (by decide)
    · rw [o _ _ (by decide)]; exact own
    · rw [eid, set_ne (by decide)]; exact id
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [set_ne hy.1]; exact hl y hy.2.1 hy.2.2.1 hy.2.2.2
  refine wp_seq (wp_set (wp_seq (wp_ite (fun hc => ?_) fun hc => ?_)))
  all_goals
    rw [frozen_holds] at hc
    simp only [Exp.eval, x, set_same, num, fr.1] at hc
  · refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need ?_)))))
    simp only [Cnd.holds, place_eval, Exp.eval, x, c]
    generalize hl1 : R.set _ 32 _ = l1
    have a42 : l1 42 = F + l 31 := by subst hl1; simp only [R.set]; simpa using num
    have a39 : l1 39 = l 32 := by subst hl1; simp [R.set]
    have a32 : l1 32 = l 32 + 1 := by subst hl1; simp only [R.set]; simp; omega
    have al : ∀ y, y ≠ 32 → y ≠ 39 → y ≠ 42 → l1 y = l y := fun y b1 b2 b3 => by subst hl1; simp [R.set, b1, b2, b3]
    rw [a42, fr.2]
    rintro ⟨g1, g2, g3, g4⟩
    refine wp_store ?_
    rw [up_eval (al 31 (by decide) (by decide) (by decide)) (by omega)]
    simp only [Exp.eval]
    have W : Fresh m (wr m .nd (2 ^ 30 + l 31) 0) (l 31) := .store (by omega) (.inl ⟨.inl rfl, rfl⟩)
    have zero : rd (wr m .nd (2 ^ 30 + l 31) 0) .nd (2 ^ 30 + l 31) = 0 := by rw [rd_wr_same]; rfl
    have old := a39 ▸ ho l1 al g2 (by rw [g4, hm l1 al]; exact note) g3
    refine last _ l1 (l 32) al a39 (by omega) W (N.held_fresh W (by omega) ⟨by omega, old⟩).reps
      (fun hk => ?_) (fun _ => zero) (.inl ⟨hc, by omega, by omega, by omega, a32⟩)
    rw [zero] at hk; simp at hk
  · refine wp_seq (wp_set (wp_seq (wp_store ?_)))
    generalize hl1 : R.set _ 39 _ = l1
    have a39 : l1 39 = 2 ^ 30 + l 31 := by subst hl1; rw [set_same]; exact up_eval (set_ne (by decide)) (by omega)
    have al : ∀ y, y ≠ 32 → y ≠ 39 → y ≠ 42 → l1 y = l y := fun y b1 b2 b3 => by subst hl1; simp [R.set, b2, b3]
    have a32 : l1 32 = l 32 := by subst hl1; simp [R.set]
    rw [up_eval (al 31 (by decide) (by decide) (by decide)) (by omega), hm l1 al]
    have W : Fresh m (wr m .mk (2 ^ 30 + l 31) K) (l 31) := .store (by omega) (.inl ⟨.inr rfl, rfl⟩)
    refine wp_mono (hn _ l1 al a39 W (fun _ _ hc => rd_wr_col hc ..)
      (by rw [rd_wr_same, show K % Col.mk.size = K from Nat.mod_eq_of_lt note.lt]; exact note)) ?_
    rintro m2 l2 ⟨rfl, W2, g2, g3⟩
    exact last m2 l2 _ al a39 (by omega) (W.trans W2) g2 g3 (fun h => absurd h hc) (.inr ⟨hc, rfl, a32⟩)

end Soulgem.Reader
