module

public import Soulgem.Checker.Evaluate.ClosureOk

/-! One value for equal contents: the table of values is only a hint, and a hit is compared in full. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {X : Fn → Stmt} {n : Nat} {m m' : Mem} {G G' : Ghost}

structure Want where
  h : Nat
  a : Nat
  b : Nat
  p : Nat
  c : Nat

def Want.y (q : Want) (m : Mem) (j : Nat) : Nat := rd m .st (q.p + j)

structure Want.Pre (q : Want) (m : Mem) (G : Ghost) : Prop where
  h : q.h < 2 ^ 32
  cnt : q.h / 2 ^ 16 % 4096 = q.c
  a : q.a < 2 ^ 32
  b : q.b < 2 ^ 32
  p : q.p ≤ 2 ^ 31
  args : ∀ j < q.c, Is m (q.y m j)
  shape : ∀ m' v, Grow m G m' G → R.kind m' v = q.h / 2 ^ 28 → R.cnt m' v = q.c → rd m' .va v = q.a →
    rd m' .vb v = q.b → q.h % 2 ^ 16 ≤ bnd m' v → (∀ j < q.c, arg m' v j = q.y m j) → Shape m' G v

def Want.Is (q : Want) (m m' : Mem) (r : Nat) : Prop := R.Is m' r ∧ kind m' r = q.h / 2 ^ 28 ∧
  cnt m' r = q.c ∧ rd m' .va r = q.a ∧ rd m' .vb r = q.b ∧
  ∀ j < q.c, arg m' r j = q.y m j

def Want.Post (q : Want) (B : Judge Φ) [Tabs B] (m : Mem) (G : Ghost) (m' : Mem) (r : Nat) : Prop :=
  ∃ G', (∀ F, Step m G B m' G' F) ∧ q.Is m m' r ∧ Tops m m'

structure Added (q : Want) (m m' : Mem) : Prop where
  same : ∀ c, c ∉ [Col.gl, .vh, .va, .vb, .vc, .vm, .m2, .m3, .m4, .av, .sl] → ∀ i, rd m' c i = rd m c i
  gl : ∀ i < 2 ^ 32, 2 ≤ i → i ≠ 5 → rd m' .gl i = rd m .gl i
  nv : nv m' = nv m + 1
  nav : nav m ≤ nav m' ∧ nav m' ≤ TOP ∧ (1 < q.c → rd m' .vc (R.nv m) + q.c ≤ nav m')
  tops : Tops m m'
  old : ∀ c ∈ [Col.vh, .va, .vb, .vc, .vm], ∀ u < R.nv m, rd m' c u = rd m c u
  av : ∀ i < R.nav m, rd m' .av i = rd m .av i
  va : rd m' .va (R.nv m) = q.a
  vb : rd m' .vb (R.nv m) = q.b
  vm : rd m' .vm (R.nv m) = 0
  memos : ∀ c ∈ [Col.m2, .m3, .m4], (∀ u < R.nv m, rd m' c u = rd m c u) ∧ rd m' c (R.nv m) = 0
  kind : kind m' (R.nv m) = q.h / 2 ^ 28
  cnt : cnt m' (R.nv m) = q.c
  arg : ∀ j < q.c, arg m' (R.nv m) j = q.y m j
  bound : q.h % 2 ^ 16 ≤ bnd m' (R.nv m) ∧ ∀ j < q.c, bnd m (q.y m j) ≤ bnd m' (R.nv m)

theorem Added.grow {q : Want} (A : Added q m m') : Grow m G m' G := by
  refine ⟨.refl G, by rw [A.nv]; exact Nat.le_succ _, A.nav.1, fun hv c hc => A.old c ?_ _ hv.2, fun h => A.av _ h,
    fun c hc => A.same c ?_, fun _ => A.same _ (by decide) _⟩
  · revert hc; cases c <;> decide
  · exact not_mem_mem hc

theorem Added.valOk {q : Want} (A : Added q m m') (h : q.Pre m G) :
    ValOk m' G (R.nv m) := by
  have K : Grow m G m' G := A.grow
  refine ⟨fun j hj => ?_, fun h1 => ?_, h.shape m' _ K A.kind A.cnt A.va A.vb A.bound.1 A.arg⟩
  · rw [A.cnt] at hj
    have := h.args j hj
    rw [A.arg j hj, K.bnd this]; exact ⟨K.is this, A.bound.2 j hj⟩
  · rw [A.cnt] at h1 ⊢; exact A.nav.2.2 h1

theorem Added.inv {q : Want} (A : Added q m m') (h : q.Pre m G) (hI : Inv m G B)
    (hz : R.nv m' ≤ rd m' .gl 5 * 7 / 8 ∧ rd m' .gl 5 < 2 ^ 31) : Inv m' G B := by
  have K : Grow m G m' G := A.grow
  have is : ∀ v, R.Is m' v → R.Is m v ∨ v = R.nv m := fun v hv => by
    have := hv.2; rw [A.nv] at this
    by_cases e : v = R.nv m
    · exact .inr e
    · exact .inl ⟨hv.1, by omega⟩
  refine hI.next K ⟨rfl, rfl, rfl, rfl, rfl⟩ (A.gl 4 (by decide) (by decide) (by decide))
    ⟨fun c hc => A.same c fun h1 => hc (by cases c <;> first | decide | simp at h1),
      fun i h1 h2 => A.gl i h2 (by omega) (by omega), fun c hc v hv => (is v hv).imp
        (fun h => ⟨h, (A.memos c hc).1 v h.2⟩) fun h => by rw [h]; exact (A.memos c hc).2⟩
    ⟨Nat.le_of_eq (A.gl 2 (by decide) (by decide) (by decide)).symm, fun _ _ h => .inl h⟩ <| hI.step K ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ => .inl)
    (fun v hv => (is v hv).elim (fun h => (hI.digs v h).keep h K (fun _ => id) (A.old _ (by simp) v h.2) A.tops)
      fun e _ _ _ _ _ => .inl (e ▸ A.vm)) (A.same _ (by decide))
    (A.old _ (by simp) 0 (Nat.lt_trans (by decide) hI.blank.1)) (fun v hv => (is v hv).imp id ?_)
    (fun _ _ h => .inl h)
    ⟨Nat.le_of_eq (A.gl 2 (by decide) (by decide) (by decide)).symm, by
      rw [show ser m' = ser m from A.gl 2 (by decide) (by decide) (by decide)]; exact hI.ser⟩
    (A.gl 4 (by decide) (by decide) (by decide)) (fun i h1 h2 => A.gl i (by omega) (by omega) (by omega)) (fun i => .inl fun c hc => A.same c (by cols) i)
    (fun v hv => (is v hv).imp (fun h => ⟨h, A.old _ (by simp) v h.2⟩) ?_)
    (fun i => .inl fun c hc => A.same c (by cols) i) (.inl fun c hc => A.same c (by cols)) A.nav.2.1 hz
    (by rw [show vsp m' = vsp m from A.gl 3 (by decide) (by decide) (by decide)]; exact hI.vsp)
  · rintro rfl; exact A.valOk h
  · rintro rfl _ hl
    rw [A.vm] at hl; exact absurd hl (Nat.not_lt_zero _)

theorem Added.post {q : Want} (A : Added q m m') (h : q.Pre m G) (hI : Inv m G B) {m₂ : Mem}
    (S : ∀ F, Step m' G B m₂ G F) (T : Tops m' m₂) : q.Post B m G m₂ (R.nv m) := by
  have K : Grow m G m' G := A.grow
  have K₂ := (S 0).grow
  have hv : R.Is m' (R.nv m) := ⟨Nat.lt_trans Nat.zero_lt_one hI.blank.1, by rw [A.nv]; exact Nat.lt_succ_self _⟩
  refine ⟨G, fun F => ⟨(S F).inv, K.trans K₂, fun i hi => ((S F).cx i hi).trans (A.same _ (by decide) i),
    fun i hi => ((S F).st i ?_).trans (A.same _ (by decide) i), (S F).vsp.trans
      (A.gl 3 (by decide) (by decide) (by decide)), (S F).epoch.trans
      (A.gl 4 (by decide) (by decide) (by decide))⟩, ⟨K₂.is hv, (K₂.kind hv).trans A.kind,
    (K₂.cnt hv).trans A.cnt, (K₂.va hv).trans A.va, (K₂.vb hv).trans A.vb, fun j hj => ?_⟩, fun i h1 h2 => (T i h1 h2).trans (A.tops i h1 h2)⟩
  · rwa [show vsp m' = vsp m from A.gl 3 (by decide) (by decide) (by decide)]
  · rw [K₂.argOf hv (A.valOk h) (by rw [A.cnt]; exact hj), A.arg j hj]

theorem Added.size {q : Want} (A : Added q m m') {m₁ : Mem}
    (e : ∀ c i, c ≠ .gl ∨ i % 2 ^ 32 ≠ 5 → rd m₁ c i = rd m' c i) : Added q m m₁ := by
  have e' : ∀ c, c ≠ .gl → ∀ i, rd m₁ c i = rd m' c i := fun c h i => e c i (.inl h)
  have g : ∀ i, i % 2 ^ 32 ≠ 5 → rd m₁ .gl i = rd m' .gl i := fun i h => e _ i (.inr h)
  have h1 := e' .vh (by decide) (R.nv m)
  have h2 := e' .vc (by decide) (R.nv m)
  obtain ⟨a1, a2, a3, a4, at_, a5, a6, a8, a9, a10, am, a11, a12, a13, a14⟩ := A
  refine ⟨fun c hc i => (e' c (by rintro rfl; simp at hc) i).trans (a1 c hc i),
    fun i h h' h5 => (g i (by rwa [Nat.mod_eq_of_lt h])).trans (a2 i h h' h5), (g 0 (by decide)).trans a3, ?_,
    fun i h1 h2 => (e' _ (by decide) i).trans (at_ i h1 h2),
    fun c hc u hu => (e' c (by rintro rfl; simp at hc) u).trans (a5 c hc u hu),
    fun i h => (e' _ (by decide) i).trans (a6 i h), (e' _ (by decide) _).trans a8, (e' _ (by decide) _).trans a9,
    (e' _ (by decide) _).trans a10, fun c hc => ⟨fun u hu => (e' c (by rintro rfl; simp at hc) u).trans ((am c hc).1 u hu),
      (e' c (by rintro rfl; simp at hc) _).trans (am c hc).2⟩,
    by rw [R.kind, h1]; exact a11, by rw [R.cnt, h1]; exact a12,
    fun j hj => (arg_congr h1 h2 (e' _ (by decide)) j).trans (a13 j hj), by rw [bnd, h1]; exact a14⟩
  rw [h2, show R.nav m₁ = R.nav m' from g 1 (by decide)]; exact a4

def Want.At (q : Want) (l : Loc) : Prop :=
  l 0 = q.h ∧ l 1 = q.a ∧ l 2 = q.b ∧ l 3 = q.p ∧ l 4 = q.c

theorem Want.At.set {q : Want} {l : Loc} (h : q.At l) {y v : Nat} (hy : 4 < y) : q.At (R.set l y v) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [R.set, ite_eq_right (by omega)] <;> assumption

theorem wp_compare {q : Want} (h : q.Pre m G) {l : Loc} (hl : q.At l) {v : Nat}
    (h10 : l 10 = 0) (h12 : l 12 = v) (hc : cnt m v = q.c) {Q : Mem → Loc → Prop}
    (hQ : ∀ l', q.At l' → (l' 10 = 0 ∨ l' 10 = v ∧ ∀ j < q.c, arg m v j = q.y m j) → Q m l') :
    wp (prog X) (fun _ => True) n internP.compare Q m l := by
  have c1024 : q.c < 4096 := by rw [← hc]; exact Nat.mod_lt _ (by decide)
  have hp := h.p
  have hvc : rd m .vc v < 2 ^ 32 := rd_lt m .vc v
  refine wp_seq (wp_set (wp_ite (fun h1 => wp_when (fun h2 => wp_set (hQ _ ?_ (.inr ⟨?_, fun j hj => ?_⟩)))
    fun _ => hQ _ (hl.set (by decide)) (.inl h10)) fun h1 => wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧
      q.At l' ∧ l' 10 = 0 ∧ l' 12 = v ∧ l' 13 = rd m .vc v ∧ ∃ j ≤ q.c, l' 7 = j ∧
        ∀ i < j, rd m .av (rd m .vc v + i) = q.y m i) ?_ ?_ ?_)))))
  all_goals evloc [hl.2.2.2.1, hl.2.2.2.2, h12] at *
  · exact (hl.set (by decide)).set (by decide)
  · obtain rfl : j = 0 := by omega
    rw [arg, ite_eq_left (hc.trans h1), h2]; rfl
  · exact ⟨trivial, (hl.set (by decide)).set (by decide), h10, trivial, trivial, 0, Nat.zero_le _, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · rintro k - _ l' ⟨rfl, a, e10, e12, e13, j, hj, e7, hs⟩ ⟨c1, c2⟩
    simp only [e7, e13, a.2.2.2.1, a.2.2.2.2] at c1 c2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c2
    refine wp_set ⟨rfl, a.set (by decide), e10, e12, e13, j + 1, c1, ?_, fun i hi => ?_⟩
    · evloc [e7]; omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hs i hi
      · exact c2
  · rintro _ l' ⟨rfl, a, e10, e12, e13, j, hj, e7, hs⟩ -
    refine wp_when (fun hd => wp_set (hQ _ (a.set (by decide)) (.inr ⟨?_, fun i hi => ?_⟩))) fun _ => hQ _ a (.inl e10)
    · evloc [e12]
    · evloc [e7, a.2.2.2.2] at hd
      rw [arg, ite_eq_right (by rw [hc]; exact h1)]; exact hs i (by omega)

theorem added_mem {q : Want} (h : q.Pre m G) (hI : Inv m G B) {m₁ : Mem} {b u d s t : Nat}
    (hs : ∀ c, c ∉ [Col.gl, .av] → ∀ i, rd m₁ c i = rd m c i)
    (g : ∀ i < 2 ^ 32, i ≠ 1 → rd m₁ .gl i = rd m .gl i)
    (hn : R.nav m ≤ R.nav m₁ ∧ R.nav m₁ ≤ TOP ∧ (1 < q.c → b + q.c ≤ R.nav m₁)) (ht : Tops m m₁)
    (hav : ∀ i < R.nav m, rd m₁ .av i = rd m .av i) (hb : b < 2 ^ 32)
    (ha : ∀ j < q.c, (if q.c = 1 then b else rd m₁ .av (b + j)) = q.y m j)
    (hu : u < 2 ^ 16) (hu1 : q.h % 2 ^ 16 ≤ u) (hu2 : ∀ j < q.c, bnd m (q.y m j) ≤ u)
    (hd : d = q.h / 2 ^ 16 * 2 ^ 16 + u)
    (hm' : ∀ c i, rd m' c i = rd (wr (wr (wr (wr (wr (wr (wr (wr (wr (wr m₁ .gl 0 (R.nv m + 1)) .vh (R.nv m) d) .va (R.nv m) q.a)
      .vb (R.nv m) q.b) .vc (R.nv m) b) .vm (R.nv m) 0) .m2 (R.nv m) 0) .m3 (R.nv m) 0) .m4 (R.nv m) 0)
      .sl s t) c i) : Added q m m' ∧ rd m' .gl 5 = rd m .gl 5 := by
  have n31 : R.nv m < 2 ^ 32 := by have := hI.nv; omega
  have hh := h.h
  have q1 : ∀ c, c ∉ [Col.gl, .vh, .va, .vb, .vc, .vm, .m2, .m3, .m4, .sl] → ∀ i, rd m' c i = rd m₁ c i := by
    intro c hc i; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    simp only [hm', rd_wr, hc, false_and, ite_false]
  have old : ∀ c, c ≠ .gl → c ≠ .sl → ∀ i < R.nv m, rd m' c i = rd m₁ c i := by
    intro c h1 h2 i hi
    have : ¬ i % 2 ^ 32 = R.nv m % 2 ^ 32 := by omega
    simp only [hm', rd_wr, h1, h2, this, false_and, and_false, ite_false]
  have gl' : ∀ i < 2 ^ 32, i ≠ 0 → rd m' .gl i = rd m₁ .gl i := by
    intro i h1 h2
    have : ¬ i % 2 ^ 32 = 0 % 2 ^ 32 := by omega
    simp only [hm', rd_wr, reduceCtorEq, this, false_and, and_false, ite_false]
  have gl0 : rd m' .gl 0 = R.nv m + 1 := by
    simp only [hm', rd_wr, reduceCtorEq, false_and, true_and, ite_true, ite_false, Col.size]
    exact Nat.mod_eq_of_lt (by omega)
  have new : rd m' .vh (R.nv m) = d ∧ rd m' .va (R.nv m) = q.a ∧ rd m' .vb (R.nv m) = q.b ∧
      rd m' .vc (R.nv m) = b ∧ rd m' .vm (R.nv m) = 0 := by
    have := h.a; have := h.b
    simp only [hm', rd_wr, reduceCtorEq, false_and, true_and, ite_true, ite_false, Col.size]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨v1, v2, v3, v4, v5⟩ := new
  have memos : ∀ c ∈ [Col.m2, .m3, .m4], rd m' c (R.nv m) = 0 := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp only [hm', rd_wr, reduceCtorEq, false_and, true_and, ite_true, ite_false] <;>
      exact Nat.zero_mod _
  have nav' : R.nav m' = R.nav m₁ := gl' 1 (by decide) (by decide)
  have ec : R.cnt m' (R.nv m) = q.c := by rw [R.cnt, v1, ← h.cnt]; omega
  refine ⟨⟨fun c hc i => ?_, fun i h1 h2 _ => (gl' i h1 (by omega)).trans (g i h1 (by omega)), gl0,
    ⟨nav' ▸ hn.1, nav' ▸ hn.2.1, by rw [v4, nav']; exact hn.2.2⟩, fun i h1 h2 => (q1 _ (by decide) i).trans (ht i h1 h2), fun c hc i hi => ?_,
    fun i hi => (q1 _ (by decide) i).trans (hav i hi), v2, v3, v5, fun c hc => ⟨fun u hu => ?_, memos c hc⟩,
    by rw [R.kind, v1]; omega, ec, fun j hj => ?_, ?_⟩,
    (gl' 5 (by decide) (by decide)).trans (g 5 (by decide) (by decide))⟩
  · exact (q1 c (not_mem_of hc) i).trans (hs c (not_mem_of hc) i)
  · exact (old c (by rintro rfl; exact absurd hc (by decide)) (by rintro rfl; exact absurd hc (by decide)) i hi).trans
      (hs c (not_mem_mem hc) i)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact (old _ (by decide) (by decide) u hu).trans (hs _ (by decide) u)
  · rw [← ha j hj, R.arg, ec, v4, q1 .av (by decide)]
  · rw [show bnd m' (R.nv m) = u by rw [R.bnd, v1]; omega]; exact ⟨hu1, hu2⟩

theorem wp_assoc {a b c : Stmt} {l : Loc} {Q : Mem → Loc → Prop}
    (hw : wp (prog X) (fun _ => True) n (.seq (.seq a b) c) Q m l) :
    wp (prog X) (fun _ => True) n (.seq a (.seq b c)) Q m l := by
  cases n with
  | zero => simp [wp, Stmt.exec]
  | succ n =>
    simp only [wp, Stmt.exec, Stmt.step] at hw ⊢
    cases h : a.step (prog X) (Stmt.exec (prog X) n) m l <;> simp only [h] at hw ⊢ <;> exact hw

theorem wp_bound {v : Nat} {l : Loc} {Q : Mem → Loc → Prop} (hv : v ≠ 9) (h17 : l 17 < 2 ^ 16)
    (hQ : ∀ l', (∀ y, y ≠ 9 → y ≠ 17 → l' y = l y) → l' 17 < 2 ^ 16 → l 17 ≤ l' 17 → bnd m (l v) ≤ l' 17 → Q m l') :
    wp (prog X) (fun _ => True) n (internP.bound v) Q m l := by
  have hb : bnd m (l v) < 2 ^ 16 := Nat.mod_lt _ (by decide)
  refine wp_seq (wp_set (wp_when (fun h => wp_set (hQ _ (fun y h1 h2 => ?_) ?_ ?_ ?_)) fun h => hQ _ (fun y h1 _ => ?_) ?_ ?_ ?_)) <;>
    simp only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false, *] <;> try rfl
  all_goals evloc at h
  all_goals unfold bnd at *; omega

structure RowCells (q : Want) (m m₁ : Mem) (b u : Nat) : Prop where
  same : ∀ c, c ∉ [Col.gl, .av] → ∀ i, rd m₁ c i = rd m c i
  gl : ∀ i < 2 ^ 32, i ≠ 1 → rd m₁ .gl i = rd m .gl i
  nav : R.nav m ≤ R.nav m₁ ∧ R.nav m₁ ≤ TOP ∧ (1 < q.c → b + q.c ≤ R.nav m₁)
  tops : Tops m m₁
  av : ∀ i < R.nav m, rd m₁ .av i = rd m .av i
  b32 : b < 2 ^ 32
  args : ∀ j < q.c, (if q.c = 1 then b else rd m₁ .av (b + j)) = q.y m j
  u18 : u < 2 ^ 16
  header : q.h % 2 ^ 16 ≤ u
  bound : ∀ j < q.c, bnd m (q.y m j) ≤ u

theorem wp_fields {q : Want} (h : q.Pre m G) (hI : Inv m G B) {l : Loc} (hl : q.At l) (h16 : l 16 = 0)
    (h17 : l 17 = q.h % 2 ^ 16) {Q : Mem → Loc → Prop}
    (hQ : ∀ m₁ l₁, q.At l₁ → l₁ 8 = l 8 → l₁ 6 = l 6 → RowCells q m m₁ (l₁ 16) (l₁ 17) → Q m₁ l₁) :
    wp (prog X) (fun _ => True) n internP.fields Q m l := by
  have c1024 : q.c < 4096 := by rw [← h.cnt]; exact Nat.mod_lt _ (by decide)
  have hp := h.p
  have hnav := hI.nav
  have u18 : l 17 < 2 ^ 16 := by rw [h17]; exact Nat.mod_lt _ (by decide)
  refine wp_ite (fun h1 => wp_seq (wp_set (wp_bound (by decide) u18 fun l' e w1 w2 w3 => ?_))) fun h1 =>
    wp_when (fun h2 => wp_seq (wp_set (wp_seq (wp_need fun h3 => wp_seq (wp_store (wp_seq (wp_set ?_))))))) fun h2 => ?_
  all_goals evloc [hl.2.2.2.2] at h1
  · have e0 : ∀ y, y ≠ 9 → y ≠ 17 → y ≠ 16 → l' y = l y := fun y a b c => (e y a b).trans (by rw [set, ite_eq_right c])
    have e16 : l' 16 = q.y m 0 := (e 16 (by decide) (by decide)).trans (by evloc [hl.2.2.2.1]; rfl)
    have hy : ∀ j < q.c, q.y m j = q.y m 0 := fun j hj => by rw [show j = 0 by omega]
    refine hQ m l' ⟨?_, ?_, ?_, ?_, ?_⟩ (e0 8 (by decide) (by decide) (by decide)) (e0 6 (by decide) (by decide) (by decide))
      ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨Nat.le_refl _, hnav, fun h => by omega⟩, fun _ _ _ => rfl, fun _ _ => rfl, ?_, fun j hj => ?_, w1, ?_, fun j hj => ?_⟩
    · exact (e0 0 (by decide) (by decide) (by decide)).trans hl.1
    · exact (e0 1 (by decide) (by decide) (by decide)).trans hl.2.1
    · exact (e0 2 (by decide) (by decide) (by decide)).trans hl.2.2.1
    · exact (e0 3 (by decide) (by decide) (by decide)).trans hl.2.2.2.1
    · exact (e0 4 (by decide) (by decide) (by decide)).trans hl.2.2.2.2
    · rw [e16]; exact rd_lt m .st _
    · rw [ite_eq_left h1, e16, hy j hj]
    · exact h17 ▸ w2
    · rw [hy j hj]
      evloc [hl.2.2.2.1] at w3; exact w3
  · evloc [hl.2.2.2.2] at h2 h3 ⊢
    generalize hN : rd m .gl 1 = N at *
    have eN : R.nav m = N := hN
    have es : (N + q.c) % 2 ^ 64 = N + q.c := by omega
    rw [es] at h3 ⊢
    have s₁ : ∀ c i, c ≠ .gl ∨ i % 2 ^ 32 ≠ 1 → rd (wr m .gl 1 (N + q.c)) c i = rd m c i := fun c i hc => by
      rw [rd_wr, ite_eq_right]; rintro ⟨rfl, h3⟩; exact hc.elim (· rfl) (· h3)
    have n₁ : rd (wr m .gl 1 (N + q.c)) .gl 1 = N + q.c := by
      rw [rd_wr_same]; exact Nat.mod_eq_of_lt (Nat.lt_trans h3 (by decide))
    generalize wr m .gl 1 (N + q.c) = m₁ at *
    refine wp_loop (fun m' l' => q.At l' ∧ l' 8 = l 8 ∧ l' 6 = l 6 ∧ l' 16 = N ∧ (∀ c, c ≠ .av → ∀ i, rd m' c i = rd m₁ c i) ∧
      (∀ i, i < N ∨ TOP ≤ i ∧ i < 2 ^ 32 → rd m' .av i = rd m .av i) ∧ ∃ j ≤ q.c, l' 7 = j ∧ (∀ i < j, rd m' .av (N + i) = q.y m i) ∧
        l' 17 < 2 ^ 16 ∧ q.h % 2 ^ 16 ≤ l' 17 ∧ ∀ i < j, bnd m (q.y m i) ≤ l' 17) ?_ ?_ ?_
    · refine ⟨(hl.set (by decide)).set (by decide), rfl, rfl, rfl, fun _ _ _ => rfl, fun i _ => s₁ _ i (.inl (by decide)), 0,
        Nat.zero_le _, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), u18, Nat.le_of_eq h17.symm, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rintro k - m' l' ⟨a, e8, e6, e16, k1, k2, j, hj, e7, k4, u1, u2, u3⟩ hc
      evloc [e7, a.2.2.2.2] at hc
      have ep : (q.p + j) % 2 ^ 64 = q.p + j := by omega
      have en : (N + j) % 2 ^ 64 = N + j := by omega
      have ey : rd m' .st (q.p + j) = q.y m j := (k1 _ (by decide) _).trans (s₁ _ _ (.inl (by decide)))
      refine wp_seq (wp_set (wp_seq (wp_store (wp_seq (wp_bound (by decide) u1 fun l₂ e w1 w2 w3 => wp_set ?_)))))
      evloc [a.2.2.2.1, e7, e16, ep, en, ey] at e w2 w3 ⊢
      have e₂ : ∀ y, y ≠ 9 → y ≠ 17 → y ≠ 15 → l₂ y = l' y := fun y a b c => (e y a b).trans (ite_eq_right c)
      have hb : bnd (wr m' .av (N + j) (q.y m j)) (q.y m j) = bnd m (q.y m j) := by
        rw [bnd, rd_wr_col (by decide), k1 _ (by decide), s₁ _ _ (.inl (by decide))]; rfl
      rw [hb] at w3
      have a₂ : q.At l₂ := ⟨(e₂ 0 (by decide) (by decide) (by decide)).trans a.1, (e₂ 1 (by decide) (by decide) (by decide)).trans a.2.1,
        (e₂ 2 (by decide) (by decide) (by decide)).trans a.2.2.1, (e₂ 3 (by decide) (by decide) (by decide)).trans a.2.2.2.1,
        (e₂ 4 (by decide) (by decide) (by decide)).trans a.2.2.2.2⟩
      refine ⟨a₂.set (by decide), (e₂ 8 (by decide) (by decide) (by decide)).trans e8, (e₂ 6 (by decide) (by decide) (by decide)).trans e6,
        (e₂ 16 (by decide) (by decide) (by decide)).trans e16, fun c hc i => (rd_wr_col hc ..).trans (k1 c hc i), fun i hi => ?_, j + 1, hc,
        ?_, fun i hi => ?_, w1, Nat.le_trans u2 w2, fun i hi => ?_⟩
      · rw [rd_wr_ne _ _ _ (by omega)]; exact k2 i hi
      · rw [e₂ 7 (by decide) (by decide) (by decide), e7]; omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [rd_wr_ne _ _ _ (by omega)]; exact k4 i hi
        · rw [rd_wr_same]; exact Nat.mod_eq_of_lt (rd_lt m .st _)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact Nat.le_trans (u3 i hi) w2
        · exact w3
    · rintro m' l' ⟨a, e8, e6, e16, k1, k2, j, hj, e7, k4, u1, u2, u3⟩ hc
      evloc [e7, a.2.2.2.2] at hc
      obtain rfl : j = q.c := by omega
      have en : R.nav m' = N + q.c := (k1 _ (by decide) 1).trans n₁
      refine hQ m' l' a e8 e6 ⟨fun c hc i => ?_, fun i h4 h5 => ?_, ?_, fun i h1 h2 => k2 i (.inr ⟨h1, h2⟩), fun i hi => k2 i (.inl (eN ▸ hi)), by omega, fun j hj => ?_, u1, u2, u3⟩
      · exact (k1 c (by rintro rfl; simp at hc) i).trans (s₁ c i (.inl (by rintro rfl; simp at hc)))
      · exact (k1 _ (by decide) i).trans (s₁ _ i (.inr (by omega)))
      · rw [en, eN, e16]; exact ⟨by omega, by omega, fun _ => Nat.le_refl _⟩
      · rw [ite_eq_right h1, e16]; exact k4 j hj
  · evloc [hl.2.2.2.2] at h2
    exact hQ m l hl rfl rfl ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ⟨Nat.le_refl _, hnav, fun h => absurd h h2⟩, fun _ _ _ => rfl, fun _ _ => rfl,
      by rw [h16]; decide, fun j hj => by omega, u18, Nat.le_of_eq h17.symm, fun j hj => by omega⟩

theorem wp_clear_cell {c : Col} {l : Loc} {Q : Mem → Loc → Prop} (hQ : ∀ m', (∀ d i, rd m' d i = rd (wr m c (l 10) 0) d i) → Q m' l) :
    wp (prog X) (fun _ => True) n (internP.clear c) Q m l := by
  refine wp_when (fun _ => wp_store (hQ _ fun _ _ => rfl)) fun h => hQ _ fun d i => ?_
  have h : rd m c (l 10) = 0 := Decidable.not_not.mp h
  rw [rd_wr]; split
  · next e => obtain ⟨rfl, e⟩ := e; rw [show rd m d i = rd m d (l 10) by unfold rd; rw [e], h]; exact (Nat.zero_mod _).symm
  · rfl

theorem rd_wr_congr {m₁ m₂ : Mem} (h : ∀ d i, rd m₁ d i = rd m₂ d i) {c : Col} {v x : Nat} : ∀ d i, rd (wr m₁ c v x) d i = rd (wr m₂ c v x) d i := fun d i => by
  rw [rd_wr, rd_wr, h]

theorem wp_add {q : Want} (h : q.Pre m G) (hI : Inv m G B) (hr : ∀ j < n, ResizeSpec B (prog X) j)
    {l : Loc} (hl : q.At l) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', q.At l' → l' 10 = R.nv m → q.Post B m G m' (R.nv m) → Q m' l') :
    wp (prog X) (fun _ => True) n internP.add Q m l := by
  have hnv := hI.nv
  have hh := h.h
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_fields h hI ((hl.set (by decide)).set (by decide)) rfl ?_
    fun m₁ l₁ a e8 e6 f => ?_)))))
  · evloc [hl.1]
  have en : rd m₁ .gl 0 = R.nv m := f.gl 0 (by decide) (by decide)
  have u1 := f.u18
  refine wp_seq (wp_set ?_)
  iterate 5 refine wp_seq (wp_store ?_)
  refine wp_seq (wp_clear_cell fun k₁ g₁ => wp_seq (wp_clear_cell fun k₂ g₂ => wp_seq (wp_clear_cell fun k₃ g₃ => wp_seq (wp_clear_cell fun k₄ g₄ => wp_seq (wp_store ?_)))))
  evloc [en, a.1, a.2.1, a.2.2.1, e8, e6] at g₁ g₂ g₃ g₄ ⊢
  replace g₂ := fun d i => (g₂ d i).trans (rd_wr_congr g₁ d i)
  replace g₃ := fun d i => (g₃ d i).trans (rd_wr_congr g₂ d i)
  replace g₄ := fun d i => (g₄ d i).trans (rd_wr_congr g₃ d i)
  have x1 : (R.nv m + 1) % 2 ^ 64 = R.nv m + 1 := by omega
  have x2 : (q.h / 2 ^ 16 * 2 ^ 16 % 2 ^ 64 + l₁ 17) % 2 ^ 64 = q.h / 2 ^ 16 * 2 ^ 16 + l₁ 17 := by omega
  rw [x1, x2] at g₄
  generalize ht : (l 6 / 2 ^ 58 * 2 ^ 26 % 2 ^ 64 + R.nv m) % 2 ^ 64 = t
  generalize hm : wr _ .sl _ t = m₂
  obtain ⟨A, e5⟩ := added_mem h hI (m₁ := m₁) (b := l₁ 16) (u := l₁ 17) (t := t) f.same f.gl f.nav f.tops f.av f.b32 f.args
    u1 f.header f.bound rfl (hm ▸ rd_wr_congr g₄)
  have a' := a.set (y := 10) (v := R.nv m) (by decide)
  have more : ∀ full : Exp, (¬ full.eval m₂ (set l₁ 10 (R.nv m)) < rd m₂ .gl 0 → rd m₂ .gl 0 ≤ rd m₂ .gl 5 * 7 / 8) →
      wp (prog X) (fun _ => True) n (internP.more full) Q m₂ (set l₁ 10 (R.nv m)) := fun full hf => by
    refine wp_when (fun h4 => ?_) fun h4 => ?_
    · refine call_of (fun k hk => hr k hk m₂ G fun m₃ e hz => ?_) fun m₃ r ⟨S, T⟩ => ?_
      · refine (A.size e).inv h hI ⟨?_, hz.2⟩
        have : R.nv m₃ = R.nv m₂ := e _ 0 (.inr (by decide))
        rw [this]; exact hz.1
      · exact hQ _ _ (a'.set (by decide)) (by simp only [set, Nat.reduceEqDiff, ite_true, ite_false])
          (A.post h hI S T)
    · exact hQ _ _ a' (by simp only [set, ite_true]) (A.post h hI (fun F => .refl (A.inv h hI ⟨hf h4, by omega⟩) F) fun _ _ _ => rfl)
  exact wp_ite (fun _ => more _ fun h => by evloc at h; omega) fun _ => more _ fun h => by evloc at h; omega

theorem intern_ok (hr : ∀ j < n, ResizeSpec B (prog X) j) : InternSpec B (prog X) n := by
  intro m G h a b p c hI h1 h2 h3 h4 h5 h6 h7 h8
  let q : Want := ⟨h, a, b, p, c⟩
  have pre : q.Pre m G := ⟨h2, h3, h4, h5, h6, h7, h8⟩
  have goal : ∀ {m' r}, q.Post B m G m' r → ∃ G', (∀ F, Step m G B m' G' F) ∧ R.Is m' r ∧
      kind m' r = h / 2 ^ 28 ∧ cnt m' r = c ∧ rd m' .va r = a ∧ rd m' .vb r = b ∧
      (∀ j < c, arg m' r j = rd m .st (p + j)) ∧ Tops m m' := fun ⟨G', S, ⟨h1, h2, h3, h4, h5, h6⟩, T⟩ => ⟨G', S, h1, h2, h3, h4, h5, h6, T⟩
  have a0 : q.At (args [h, a, b, p, c]) := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))))
  refine wp_loop (fun m' l' => m' = m ∧ q.At l') ⟨rfl, ((a0.set (by decide)).set (by decide)).set (by decide)⟩ ?_ ?_
  · rintro k - _ l' ⟨rfl, a⟩ -
    exact wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_set ⟨rfl, (((a.set (by decide)).set (by decide)).set (by decide)).set (by decide)⟩))))))
  rintro m' l₀ ⟨rfl, a₀⟩ -
  refine wp_seq (wp_mono (Q' := fun m₂ l' => m₂ = m' ∧ q.At l') (wp_when (fun _ => wp_seq (wp_set (wp_set
    ⟨rfl, (a₀.set (by decide)).set (by decide)⟩))) fun _ => ⟨rfl, a₀⟩) ?_)
  rintro m' l₁ ⟨rfl, a₁⟩
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  refine wp_loop (fun m₂ l' => q.At l' ∧ (l' 10 = 0 ∧ m₂ = m' ∨ l' 10 ≠ 0 ∧ q.Post B m' G m₂ (l' 10)))
    ⟨(a₁.set (by decide)).set (by decide), .inl ⟨rfl, rfl⟩⟩ ?_ ?_
  · rintro k hk m₂ l' ⟨a, hd⟩ hc
    evloc at hc
    obtain ⟨e10, rfl⟩ := hd.resolve_right fun h => h.1 hc
    refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun m₃ l₃ => q.At l₃ ∧
      (l₃ 10 = 0 ∧ m₃ = m₂ ∨ l₃ 10 ≠ 0 ∧ q.Post B m₂ G m₃ (l₃ 10))) ?_ fun m₃ l₃ ⟨a₃, h⟩ =>
        wp_when (fun _ => wp_seq (wp_need fun _ => wp_set ⟨a₃.set (by decide), by simpa only [set, Nat.reduceEqDiff, ite_false] using h⟩))
          fun _ => ⟨a₃, h⟩)))
    refine wp_ite (fun _ => ?_) fun h0 => ?_
    · refine wp_add (l := set l' 9 _) pre hI (fun j hj => hr j (by omega)) (a.set (by decide)) fun m₃ l₃ a₃ e hp => ?_
      have := hI.blank.1
      exact ⟨a₃, .inr ⟨by omega, e ▸ hp⟩⟩
    evloc at h0
    have a9 := a.set (y := 9) (v := rd m₂ .sl (l' 8 &&& rd m₂ .gl 5)) (by decide)
    refine wp_when (fun _ => wp_seq (wp_set ?_)) fun _ => ⟨a9, .inl ⟨e10, rfl⟩⟩
    refine wp_when (fun hh => ?_) fun _ => ⟨a9.set (by decide), .inl ⟨e10, rfl⟩⟩
    obtain ⟨c0, c1, c2, c3⟩ := hh
    evloc [a.1, a.2.1, a.2.2.1] at c0 c1 c2 c3
    have hk1 : kind m₂ (rd m₂ .sl (l' 8 &&& rd m₂ .gl 5) % 2 ^ 26) = h / 2 ^ 28 := by
      have : rd m₂ .vh (rd m₂ .sl (l' 8 &&& rd m₂ .gl 5) % 2 ^ 26) / 2 ^ 16 = h / 2 ^ 16 := c3
      unfold kind; omega
    have hk2 : cnt m₂ (rd m₂ .sl (l' 8 &&& rd m₂ .gl 5) % 2 ^ 26) = c := by
      have : rd m₂ .vh (rd m₂ .sl (l' 8 &&& rd m₂ .gl 5) % 2 ^ 26) / 2 ^ 16 = h / 2 ^ 16 := c3
      rw [cnt, this, h3]
    have hv : R.Is m₂ (rd m₂ .sl (l' 8 &&& rd m₂ .gl 5) % 2 ^ 26) := ⟨Nat.pos_of_ne_zero fun h => by
      rw [h, hI.zero] at hk1; omega, c0⟩
    refine wp_compare pre (a9.set (y := 12) (by decide)) (l := set _ 12 _) e10 rfl hk2 fun l₃ a₃ hd => ⟨a₃, ?_⟩
    rcases hd with e | ⟨e, hs⟩
    · exact .inl ⟨e, rfl⟩
    · rw [e]; exact .inr ⟨Nat.pos_iff_ne_zero.mp hv.1, G, fun F => .refl hI F, ⟨hv, hk1, hk2, c1, c2, hs⟩, fun _ _ _ => rfl⟩
  · rintro m₂ l' ⟨-, hd⟩ hc
    evloc at hc
    exact wp_set (goal (hd.resolve_left fun h => hc h.1).2)

end Soulgem.R
