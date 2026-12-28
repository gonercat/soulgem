module

public import Soulgem.Checker.Blocks.FlatTabs
public import Soulgem.Checker.Blocks.RecFlags

/-! The test that no container of a block is an argument of itself: where an argument is a type of the container's block at no more arguments than stand before it, one of these or a level
differs from that of the container, by more than the spelling of levels. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem

namespace R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l : Loc} {k x : Nat} {b : Nat → Nat} {fl : File}

theorem Shows.loop {c : Cnd} {s t : Stmt} {F : Prop} (J : Loc → Prop) (h0 : J l) (hB : ∀ l', J l' → Below k l l')
    (hs : ∀ n l', J l' → c.holds m l' → wp P (fun _ => True) n s (fun m' l'' => m' = m ∧ J l'') m l') (hq : ∀ l', J l' → ¬ c.holds m l' → Shows P m k t l' F) :
    Shows P m k (.loop c s ;; t) l F := fun n => by
  refine wp_seq (wp_loop (fun m' l' => m' = m ∧ J l') ⟨rfl, h0⟩ ?_ ?_)
  · rintro n' - _ l' ⟨rfl, h⟩ hc; exact hs n' l' h hc
  · rintro _ l' ⟨rfl, h⟩ hc
    refine wp_mono (hq l' h hc n) ?_
    rintro m' l'' ⟨rfl, h1, h2⟩
    exact ⟨rfl, (hB l' h).trans h1, h2⟩

omit [B.Lawful] [Tabs B] in
theorem wp_unseq {I : Mem → Prop} {n : Nat} {s t : Stmt} {Q : Mem → Loc → Prop} (h : wp P I n (s ;; t) Q m l) : wp P I n s (wp P I n t Q) m l := by
  cases n with
  | zero => simp [wp, Stmt.exec]
  | succ n => simp only [wp, Stmt.exec, Stmt.step] at *; split <;> simp_all

omit [B.Lawful] [Tabs B] in
theorem Shows.assoc {k : Nat} {s t u : Stmt} {F : Prop} (h : Shows P m k (s ;; (t ;; u)) l F) : Shows P m k ((s ;; t) ;; u) l F :=
  fun n => wp_seq (wp_seq (wp_mono (wp_unseq (h n)) fun _ _ h => wp_unseq h))

omit [B.Lawful] [Tabs B] in
theorem Shows.ite_seq {k : Nat} {c : Cnd} {s t u : Stmt} {F : Prop} (h : c.holds m l → Shows P m k (s ;; u) l F) (h' : ¬ c.holds m l → Shows P m k (t ;; u) l F) :
    Shows P m k (.ite c s t ;; u) l F :=
  fun n => wp_seq (wp_ite (fun hc => wp_unseq (h hc n)) fun hc => wp_unseq (h' hc n))

/-- Checks place by place that the cells from `W` on are values of the `n` levels at `z`. -/
def valuesP (x : Nat) (z n W : Exp) : Stmt :=
  let k := &(x + 2); let w := &(x + 3); let p := &(x + 4); let q := &(x + 5)
  forP x n (x + 1 ≔ z ⊞ .shl 3 (&x) ;; x + 2 ≔ at' (&(x + 1)) 0 ;; x + 3 ≔ L .bs (W ⊞ &x) ;; x + 4 ≔ L .bs (W ⊞ at' (&(x + 1)) 1) ;; x + 5 ≔ L .bs (W ⊞ at' (&(x + 1)) 2) ;;
    need (k ≐ #0 ⋏ w ≐ #0 ⋎ k ≐ #1 ⋎ k ≐ #2 ⋏ w ≐ p ⊞ #1 ⋎ k ≐ #4 ⋏ q ≐ #0 ⋏ w ≐ #0 ⋎
      (k ≐ #3 ⋎ k ≐ #4 ⋏ .not (q ≐ #0)) ⋏ (w ≐ p ⋏ .not (p ≺ q) ⋎ w ≐ q ⋏ .not (q ≺ p))))

/-- Locals: 7 row of the container in the second block, 8 number of an argument, 9 the argument, 10 its head, 11 its number of arguments, 13 a type of the container, 14 what the search says:
the number of the argument that differs, or a greater number for the head; the place of values of the levels; a path. -/
def selfArgsP : Stmt :=
  14 ≔ L .bs (at' (&7) 11 ⊞ &8) ;; 15 ≔ &11 ;; 16 ≔ &9 ;; .loop (L .bs (&14) ⊞ #1 ≺ &15) (15 ≔ &15 ⊟ #1 ;; 16 ≔ fnE (L .nd (&16))) ;;
  .ite (L .bs (&14) ≺ &11) (16 ≔ argE (L .nd (&16)) ;; 17 ≔ L .bs (at' (&7) 1 ⊞ L .bs (&14))) (16 ≔ &10 ;; 17 ≔ at' (nth (at' (&6) 4) (&13)) 13) ;;
  18 ≔ at' (&14) 1 ;; valuesP 19 (at' (&1) 10) (at' (&1) 11) (&18) ;;
  apartP 19 (&16) (&17) (&14 ⊞ #2) (at' (&1) 13) (at' (&1) 14) (fun p q => .not (L .bs (&18 ⊞ p) ≐ L .bs (&18 ⊞ q))) (fun _ _ => #0 ≐ #0)

def selfP : Stmt :=
  forP 5 (at' (&0) 6) (6 ≔ nth (at' (&0) 7) (&5) ;; 7 ≔ nth (at' (&1) 3) (&5) ;; forP 8 (at' (&6) 1) (9 ≔ L .bs (at' (&7) 1 ⊞ &8) ;; need (usedC (&9)) ;; 10 ≔ &9 ;; 11 ≔ #0 ;;
    .loop (&11 ≺ &8 ⋏ L .nd (&10) ≺ #(2 ^ 62)) (10 ≔ fnE (L .nd (&10)) ;; 11 ≔ &11 ⊞ #1) ;;
    when (.shr 58 (L .nd (&10)) ≐ #50) (12 ≔ idxE (L .nd (&10)) ;; forP 13 (at' (&6) 3) (when (gcE (at' (nth (at' (&6) 4) (&13)) 11) 0 ≐ &12) selfArgsP))))

omit [B.Lawful] [Tabs B] in
theorem valuesP_ok (hb : ∀ i, rd m .bs i = b i) {ez en eW : Exp} {z n W : Nat} (hz : Val m x l ez z) (hn : Val m x l en n) (hW : Val m x l eW W) (z32 : z < 2 ^ 32) (n32 : n < 2 ^ 32)
    (W32 : W < 2 ^ 32) : Shows P m x (valuesP x ez en eW) l (∀ i < n, LevTab.Valued b z W i) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .all (Nat.le_refl _) hn (by omega) fun i hi l0 L0 e0 => .let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 =>
    .let_ (Nat.le_refl _) fun l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => .need fun g => ?_
  have e1 : l1 (x + 1) = z + 8 * i := e1.trans (((hz.on L0 (Nat.le_refl _)).up (by omega : x ≤ x + 1)).add ((Val.loc e0 (by omega) : Val m (x + 1) l0 _ _).shl 3 (by omega)) (by omega)).now |>.trans (by omega)
  have M1 := L0.trans (L1.mono (by omega))
  have M2 := M1.trans (L2.mono (by omega)); have M3 := M2.trans (L3.mono (by omega)); have M4 := M3.trans (L4.mono (by omega))
  have ent : ∀ {l' : Loc} {y : Nat}, x + 2 ≤ y → Below (x + 2) l1 l' → Val m y l' (&(x + 1)) (z + 8 * i) := fun hy L => .loc ((L _ (by omega)).trans e1) (by omega)
  have num : ∀ {l' : Loc} {y : Nat}, x + 1 ≤ y → Below (x + 1) l0 l' → Val m y l' (&x) i := fun hy L => .loc ((L _ (by omega)).trans e0) (by omega)
  have N2 := L1.trans (L2.mono (by omega)); have K3 := L2.trans (L3.mono (by omega)); have K4 := K3.trans (L4.mono (by omega))
  have up : ∀ {l' : Loc} {y : Nat}, x ≤ y → Below x l l' → Val m y l' eW W := fun hy L => (hW.on L (Nat.le_refl _)).up hy
  have e2 := e2.trans ((ent (Nat.le_refl _) (.refl _ _)).at_ hb (by omega) 0).now
  have e3 := e3.trans (((up (by omega) M2).add (num (by omega) N2) (by omega)).cell hb : Val m (x + 3) l2 _ _).now
  have c1 := b32 (z + 8 * i + 1); have c2 := b32 (z + 8 * i + 2)
  have e4 := e4.trans (((up (by omega) M3).add ((ent (by omega) K3).at_ hb (by omega) 1) (by omega)).cell hb : Val m (x + 4) l3 _ _).now
  have e5 := e5.trans (((up (by omega) M4).add ((ent (by omega) K4).at_ hb (by omega) 2) (by omega)).cell hb : Val m (x + 5) l4 _ _).now
  have e2 := (L5 (x + 2) (by omega)).trans ((L4 (x + 2) (by omega)).trans ((L3 (x + 2) (by omega)).trans e2))
  have e3 := (L5 (x + 3) (by omega)).trans ((L4 (x + 3) (by omega)).trans e3)
  have e4 := (L5 (x + 4) (by omega)).trans e4
  simp only [Cnd.holds, Exp.eval, e2, e3, e4, e5] at g
  have w1 := b32 (W + b (z + 8 * i + 1))
  simp only [LevTab.Valued]
  rcases g with g | g | ⟨g, g'⟩ | g | ⟨g, g'⟩
  · exact .inl g
  · exact .inr (.inl g)
  · exact .inr (.inr (.inl ⟨g, by show _ = b (W + b (z + 8 * i + 1)) + 1; rw [g']; omega⟩))
  · exact .inr (.inr (.inr (.inl g)))
  · refine .inr (.inr (.inr (.inr ⟨g, ?_⟩)))
    rcases g' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; exact (Nat.max_eq_left (Nat.not_lt.1 h2)).symm
    · rw [h1]; exact (Nat.max_eq_right (Nat.not_lt.1 h2)).symm

omit [Tabs B] in
theorem kind_top {t : Nat} {u : Tree} (h : NodeOk m G t u) : ∀ k A, u ≠ .atom k A := by
  cases h <;> exact fun _ _ e => by cases e

theorem apps_snoc (f e : Tree) (ts : List Tree) : f.apps (ts ++ [e]) = .app (f.apps ts) e := by simp [Tree.apps]

theorem const_apps {c : Lean.Name} {us : List RawLevel} {T : Tree} (as : List Tree) : ∀ {bs : List Tree}, (Tree.const c us).apps bs = T.apps as → (bs.length ≤ as.length ∨ ∀ f a, T ≠ .app f a) →
    T = .const c us ∧ as = bs := by
  induction as using List.reverseRecOn with
  | nil =>
    intro bs h h'
    rcases List.eq_nil_or_concat bs with rfl | ⟨cs, y, rfl⟩
    · exact ⟨h.symm, rfl⟩
    · rw [List.concat_eq_append, apps_snoc] at h
      rcases h' with h' | h'
      · simp at h'
      · exact absurd h.symm (h' _ _)
  | append_singleton as x ih =>
    intro bs h h'
    rw [apps_snoc] at h
    rcases List.eq_nil_or_concat bs with rfl | ⟨cs, y, rfl⟩
    · cases h
    · rw [List.concat_eq_append, apps_snoc] at h
      injection h with h1 h2
      obtain ⟨h3, h4⟩ := ih h1 (h'.imp (fun h => by simpa using h) id)
      exact ⟨h3, by rw [h4, ← h2, List.concat_eq_append]⟩

theorem apps_step {T : Tree} {bs : List Tree} {i t : Nat} (h0 : 0 < i) (hi : i ≤ bs.length) (hI : Inv m G B) (h : G.term t = some (T.apps (bs.take i))) :
    G.term (fnOf (rd m .nd t)) = some (T.apps (bs.take (i - 1))) ∧ ∃ a, bs[i - 1]? = some a ∧ G.term (argOf (rd m .nd t)) = some a := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj : j < bs.length := hi
  rw [List.take_succ_eq_append_getElem hj, apps_snoc] at h
  have n1 := (hI.terms _ _ h).node
  cases n1 with
  | app _ a2 a3 => exact ⟨a2, _, List.getElem?_eq_getElem hj, a3⟩

/-- What the test shows of the block at `q`: a type of a container among the container's arguments has another argument or another level. -/
def SelfSays (T : Nat → Option Tree) (M : Mem) (b : Nat → Nat) (q X : Nat) : Prop :=
  ∀ g < b (q + 6), ∀ j < b (b (q + 7) + 16 * g + 1), let J := b (q + 7) + 16 * g; let Z := b (b (X + 3) + 16 * g + 1)
    ∀ s < b (J + 3), ∀ us bs, tmAt T (b (Z + j)) = (Tree.const (nameOf M (gcAt M (typeRow b (b (J + 4)) s) 0)) us).apps bs → bs.length ≤ j →
      (∃ (i : Nat) (a : Tree), bs[i]? = some a ∧ a.Other (tmAt T (b (Z + i)))) ∨
        (Tree.const (nameOf M (gcAt M (typeRow b (b (J + 4)) s) 0)) us).Other (tmAt T (b (b (J + 4) + 16 * s + 13)))

theorem selfArgsP_ok (N : Naming) [CmpHost N B] {nm : Nat → Name} [LH : LevHost nm B] [H : FileHost B M fl] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {X J Y s j t h : Nat} {T : Tree} {bs : List Tree}
    (S : LevelTabs nm m b X) (h1 : l 1 = X) (h6 : l 6 = J) (h7 : l 7 = Y) (h8 : l 8 = j) (h9 : l 9 = t) (h10 : l 10 = h) (h11 : l 11 = bs.length) (h13 : l 13 = s) (X32 : X < 2 ^ 32)
    (J41 : J < 2 ^ 41) (Y41 : Y < 2 ^ 41) (j32 : j < 2 ^ 32) (s32 : s < 2 ^ 32) (hn : bs.length < 2 ^ 32) (ht : G.term t = some (T.apps bs)) (hh : G.term h = some T) :
    Shows P m 14 selfArgsP l ((∃ (i : Nat) (a : Tree), bs[i]? = some a ∧ a.Other (tmAt G.term (b (b (Y + 1) + i)))) ∨ T.Other (tmAt G.term (b (b (J + 4) + 16 * s + 13)))) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have y11 := b32 (Y + 11); have y1 := b32 (Y + 1); have j4 := b32 (J + 4)
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => ?_
  obtain ⟨A, hA⟩ : ∃ A, A = b (b (Y + 11) + j) := ⟨_, rfl⟩
  have e1 : l1 14 = A := (e1.trans ((((Val.loc h7 (by omega)).at_ hb Y41 11).add (.loc h8 (by omega)) (by omega)).cell hb : Val m 14 l _ _).now).trans hA.symm
  have A32 : A < 2 ^ 32 := hA ▸ b32 _
  have low : ∀ y < 14, l1 y = l y := fun y hy => L1 y hy
  refine .lower (k := 15) (.put (Nat.le_refl _) (.put (by omega) ?_)) (by omega)
  generalize hl : set (set l1 15 _) 16 _ = l2
  have L2 : Below 15 l1 l2 := by subst hl; exact Below.trans (.set (Nat.le_refl _)) (.set (by omega))
  have k0 : l2 15 = bs.length := by subst hl; simp [set, Exp.eval, low, h11]
  have k1 : l2 16 = t := by subst hl; simp [set, Exp.eval, low, h9]
  clear hl
  have ei : ∀ l' : Loc, Below 15 l1 l' → (L .bs (&14)).eval m l' = b A := fun l' L => by show rd m .bs (l' 14) = _; rw [L 14 (by omega), e1, hb]
  refine .loop (fun l' => Below 15 l1 l' ∧ l' 15 ≤ bs.length ∧ (b A < bs.length → b A + 1 ≤ l' 15) ∧ G.term (l' 16) = some (T.apps (bs.take (l' 15))))
    ⟨L2, Nat.le_of_eq k0, fun h => by omega, by rw [k0, k1, List.take_length]; exact ht⟩ (fun l' h y hy => (h.1 y hy).trans (L2 y hy).symm) ?_ ?_
  · rintro n l' ⟨L', le, lo, h2⟩ c1
    have c1 : ((L .bs (&14)).eval m l' + 1) % 2 ^ 64 < l' 15 := c1
    rw [ei l' L'] at c1
    have A1 := b32 A
    have e2 : (&15 ⊟ #1 : Exp).eval m l' = l' 15 - 1 := by simp only [Exp.eval]; omega
    refine wp_seq (wp_set (wp_set ⟨rfl, L'.trans (Below.trans (.set (Nat.le_refl _)) (.set (by omega))), ?_, ?_, ?_⟩))
    · simp only [set, Nat.reduceEqDiff, ite_false, ite_true, e2]; omega
    · simp only [set, Nat.reduceEqDiff, ite_false, ite_true, e2]; omega
    · have := (apps_step (by omega) le hI h2).1
      simp only [set, Nat.reduceEqDiff, ite_false, ite_true, e2]
      exact this
  rintro l3 ⟨L3, le, lo, h2⟩ hc
  have hc : ¬ ((L .bs (&14)).eval m l3 + 1) % 2 ^ 64 < l3 15 := hc
  rw [ei l3 L3] at hc
  have A1 := b32 A
  have low3 : ∀ y < 14, l3 y = l y := fun y hy => (L3 y (by omega)).trans (L1 y hy)
  have rest : ∀ {l4 : Loc} {t1 t2 : Nat} {F : Prop}, Below 16 l3 l4 → l4 16 = t1 → l4 17 = t2 → (∀ u v, G.term t1 = some u → G.term t2 = some v → u.Other v → F) →
      Shows P m 16 (18 ≔ at' (&14) 1 ;; valuesP 19 (at' (&1) 10) (at' (&1) 11) (&18) ;;
        apartP 19 (&16) (&17) (&14 ⊞ #2) (at' (&1) 13) (at' (&1) 14) (fun p q => .not (L .bs (&18 ⊞ p) ≐ L .bs (&18 ⊞ q))) (fun _ _ => #0 ≐ #0)) l4 F := by
    intro l4 t1 t2 F L4 m1 m2 hF
    have a14 : l4 14 = A := (L4 14 (by omega)).trans ((L3 14 (by omega)).trans e1)
    have a1 : l4 1 = X := (L4 1 (by omega)).trans ((low3 1 (by omega)).trans h1)
    refine .lower (k := 18) (.let_ (Nat.le_refl _) fun l5 L5 e5 => ?_) (by omega)
    have e5 : l5 18 = b (A + 1) := e5.trans ((Val.loc a14 (by omega) : Val m 18 l4 _ _).at_ hb (by omega) 1).now
    have vX : ∀ {l' : Loc}, Below 19 l5 l' → Val m 19 l' (&1) X := fun L => .loc ((L 1 (by omega)).trans ((L5 1 (by omega)).trans a1)) (by omega)
    have v18 : ∀ {l' : Loc}, Below 19 l5 l' → l' 18 = b (A + 1) := fun L => (L 18 (by omega)).trans e5
    refine .seq (valuesP_ok hb ((vX (.refl _ _)).at_ hb (by omega) 10) ((vX (.refl _ _)).at_ hb (by omega) 11) (.loc e5 (by omega)) (b32 _) (b32 _) (b32 _)) fun l6 L6 V => ?_
    refine (apartP_ok (nm := nm) (x := 19) (a := A + 2) N hI hb ((Val.loc ((L6 14 (by omega)).trans ((L5 14 (by omega)).trans a14)) (by omega) : Val m 19 l6 _ _).add .lit (by omega)).is
      (Val.loc ((L6 16 (by omega)).trans ((L5 16 (by omega)).trans m1)) (by omega)).is (Val.loc ((L6 17 (by omega)).trans ((L5 17 (by omega)).trans m2)) (by omega)).is
      ((vX L6).at_ hb (by omega) 13).is ((vX L6).at_ hb (by omega) 14).is (by omega) (b32 _) (b32 _) S.ids (R := fun u v => ¬ LevelEq u v) (S := Tree.Clear) ?_ ?_).weaken
        fun ⟨u, v, hu, hv, h⟩ => hF u v hu hv h
    · intro l' L' e e' p p' he he' hp hp' hd
      have hd : ¬ rd m .bs ((l' 18 + e.eval m l') % 2 ^ 64) = rd m .bs ((l' 18 + e'.eval m l') % 2 ^ 64) := hd
      rw [v18 (L6.trans L'), he, he', rd_mod, rd_mod, hb, hb] at hd
      exact S.tab.apart LH.inj V hp hp' hd
    · rintro l' p p' u v hu hv - - -
      exact ⟨kind_top (hI.terms _ _ hu).node, kind_top (hI.terms _ _ hv).node⟩
  refine .ite_seq (fun c1 => ?_) fun c1 => ?_
  · have c1 : (L .bs (&14)).eval m l3 < l3 11 := c1
    rw [ei l3 L3, low3 11 (by omega), h11] at c1
    have e15 : l3 15 = b A + 1 := by have := lo c1; omega
    obtain ⟨-, a, q1, q2⟩ := apps_step (by omega) le hI h2
    rw [e15, Nat.add_sub_cancel] at q1
    refine .assoc (.lower (k := 16) (.put (Nat.le_refl _) (.put (by omega) ?_)) (by omega))
    refine rest (t1 := argOf (rd m .nd (l3 16))) (t2 := b (b (Y + 1) + b A)) (Below.trans (.set (Nat.le_refl _)) (.set (by omega))) ?_ ?_ fun u v hu hv h => .inl ⟨b A, a, q1, ?_⟩
    · simp only [set, Nat.reduceEqDiff, ite_false, ite_true, argE, Exp.eval]; rfl
    · simp only [set, ite_true]
      generalize hl : set l3 16 _ = l4
      have L4 : Below 16 l3 l4 := by subst hl; exact .set (Nat.le_refl _)
      have a14 : l4 14 = A := (L4 14 (by omega)).trans ((L3 14 (by omega)).trans e1)
      exact (((Val.loc ((L4 7 (by omega)).trans ((low3 7 (by omega)).trans h7)) (by omega)).at_ hb Y41 1).add ((Val.loc a14 (by omega)).cell hb) (by omega)).cell hb |>.now (x := 17)
    · rw [q2] at hu; cases hu
      rw [tmAt, hv]; exact h
  · refine .assoc (.lower (k := 16) (.put (Nat.le_refl _) (.put (by omega) ?_)) (by omega))
    refine rest (t1 := h) (t2 := b (b (J + 4) + 16 * s + 13)) (Below.trans (.set (Nat.le_refl _)) (.set (by omega))) ?_ ?_ fun u v hu hv h => .inr ?_
    · simp only [set, Nat.reduceEqDiff, ite_false, ite_true, Exp.eval]; exact (low3 10 (by omega)).trans h10
    · simp only [set, ite_true]
      generalize hl : set l3 16 _ = l4
      have L4 : Below 16 l3 l4 := by subst hl; exact .set (Nat.le_refl _)
      exact ((((Val.loc ((L4 6 (by omega)).trans ((low3 6 (by omega)).trans h6)) (by omega)).at_ hb J41 4).nth (.loc ((L4 13 (by omega)).trans ((low3 13 (by omega)).trans h13)) (by omega)) j4 s32).at_ hb (by omega) 13).now (x := 17)
    · rw [hh] at hu; cases hu
      rw [tmAt, hv]; exact h

theorem selfP_ok (N : Naming) [CmpHost N B] {nm : Nat → Name} [LH : LevHost nm B] [H : FileHost B M fl] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {q X : Nat} (h0 : l 0 = q) (h1 : l 1 = X)
    (q32 : q < 2 ^ 32) (X32 : X < 2 ^ 32) (S : b (q + 6) ≠ 0 → LevelTabs nm m b X)
    (hw : ∀ g < b (q + 6), ∀ s < b (b (q + 7) + 16 * g + 3), gcAt M (typeRow b (b (b (q + 7) + 16 * g + 4)) s) 0 ≤ lastName M) : Shows P m 5 selfP l (SelfSays G.term M b q X) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => FileHost.cells hI.tabs .gc (by decide) _
  have v0 : Val m 5 l (&0) q := .loc h0 (by omega)
  have v1 : Val m 5 l (&1) X := .loc h1 (by omega)
  refine .all (Nat.le_refl _) (v0.at_ hb (by omega) 6) (by have := b32 (q + 6); omega) fun g hg l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => ?_
  have S := S (by omega)
  have q7 := b32 (q + 7); have q6 := b32 (q + 6); have X3 := b32 (X + 3)
  have e2 := e2.trans ((((v0.on L1 (Nat.le_refl _)).up (by omega)).at_ hb (by omega) 7).nth (.loc e1 (by omega)) q7 (by omega) : Val m 6 l1 _ _).now
  have M2 := L1.trans (L2.mono (by omega))
  have e3 := e3.trans ((((v1.on M2 (Nat.le_refl _)).up (by omega)).at_ hb (by omega) 3).nth (.loc ((L2 5 (by omega)).trans e1) (by omega)) X3 (by omega) : Val m 7 l2 _ _).now
  have M3 := M2.trans (L3.mono (by omega))
  have e2 : l3 6 = _ := (L3 6 (by omega)).trans e2
  have hw := hw g hg
  dsimp only
  have J41 : b (q + 7) + 16 * g < 2 ^ 41 := by omega
  have Y41 : b (X + 3) + 16 * g < 2 ^ 41 := by omega
  generalize b (q + 7) + 16 * g = J at *
  generalize b (X + 3) + 16 * g = Y at *
  have Z32 := b32 (Y + 1)
  refine .all (Nat.le_refl _) ((Val.loc e2 (by omega)).at_ hb J41 1) (by have := b32 (J + 1); omega) fun j hj l4 L4 e4 => .let_ (Nat.le_refl _) fun l5 L5 e5 => .need' fun g1 => ?_
  have j32 := Nat.lt_trans hj (b32 _)
  have e5 := e5.trans ((((Val.loc ((L4 7 (by omega)).trans e3) (by omega)).at_ hb Y41 1).add (.loc e4 (by omega)) (by omega)).cell hb : Val m 9 l4 _ _).now
  obtain ⟨U, hU⟩ := usedC_ok N hI (show (&9 : Exp).eval m l5 = l5 9 from rfl) g1
  have tU : tmAt G.term (b (b (Y + 1) + j)) = U := by rw [← e5, tmAt, hU]; rfl
  rw [tU]
  have M5 : Below 8 l3 l5 := L4.trans (L5.mono (by omega))
  have f1 : l5 1 = X := (M5 1 (by omega)).trans ((M3 1 (by omega)).trans h1)
  have f6 : l5 6 = J := (M5 6 (by omega)).trans e2
  have f7 : l5 7 = Y := (M5 7 (by omega)).trans e3
  have f8 : l5 8 = j := (L5 8 (by omega)).trans e4
  refine .put (Nat.le_refl _) (.put (by omega) ?_)
  generalize hl : set (set l5 10 _) 11 _ = l6
  have L6 : Below 10 l5 l6 := by subst hl; exact Below.trans (.set (Nat.le_refl _)) (.set (by omega))
  have k0 : l6 11 = 0 := by subst hl; simp [set, Exp.eval]
  have k1 : l6 10 = l5 9 := by subst hl; simp [set, Exp.eval]
  clear hl
  refine .loop (fun l' => Below 10 l5 l' ∧ l' 11 ≤ j ∧ ∃ T bs, G.term (l' 10) = some T ∧ U = T.apps bs ∧ bs.length = l' 11) ⟨L6, by omega, U, [], k1 ▸ hU, rfl, k0.symm⟩
    (fun l' h y hy => (h.1 y hy).trans (L6 y hy).symm) ?_ ?_
  · rintro n l' ⟨L', le, T, bs, h1, h2, h4⟩ ⟨c1, c2⟩
    have c1 : l' 11 < l' 8 := c1
    have c2 : rd m .nd (l' 10) < 2 ^ 62 := c2
    rw [L' 8 (by omega), f8] at c1
    have n1 := (hI.terms _ _ h1).node
    cases n1 with
    | @app f a a1 a2 a3 =>
      refine wp_seq (wp_set (wp_set ⟨rfl, L'.trans (Below.trans (.set (Nat.le_refl _)) (.set (by omega))), ?_, f, a :: bs, ?_, h2, ?_⟩))
      · simp only [set, Exp.eval, Nat.reduceEqDiff, ite_false, ite_true]; omega
      · simp only [set, Nat.reduceEqDiff, ite_false, ite_true]; exact a2
      · simp only [set, Exp.eval, Nat.reduceEqDiff, ite_false, ite_true, List.length_cons, h4]; omega
    | _ => omega
  · rintro l' ⟨L', le, T, bs, h1, rfl, h4⟩ hc
    have hc : bs.length = j ∨ ¬ rd m .nd (l' 10) < 2 ^ 62 := by
      by_cases h : bs.length = j
      · exact .inl h
      · refine .inr fun h' => hc ⟨?_, h'⟩
        show l' 11 < l' 8
        rw [L' 8 (by omega), f8]; omega
    have n1 := (hI.terms _ _ h1).node
    have key : ∀ c us bs', T.apps bs = (Tree.const c us).apps bs' → bs'.length ≤ j → T = .const c us ∧ bs = bs' := fun c us bs' e hl => by
      refine const_apps bs e.symm (hc.imp (fun h => by omega) fun h f a e => ?_)
      subst e
      cases n1; exact h (by assumption)
    have t9 : G.term (l5 9) = some (T.apps bs) := hU
    refine .weaken (F := (Cnd.eq (.shr 58 (L .nd (&10))) #50).holds m l' → ∀ s < b (J + 3), gcAt m (typeRow b (b (J + 4)) s) 0 = idxOf (rd m .nd (l' 10)) →
      (∃ (i : Nat) (a : Tree), bs[i]? = some a ∧ a.Other (tmAt G.term (b (b (Y + 1) + i)))) ∨ T.Other (tmAt G.term (b (b (J + 4) + 16 * s + 13)))) (.lower (k := 12) (.when fun c1 => ?_) (by omega))
      fun h s hs us bs' e hl => ?_
    · refine .let_ (Nat.le_refl _) fun l7 L7 e7 => ?_
      have e7 : l7 12 = idxOf (rd m .nd (l' 10)) := e7
      have at_ : ∀ y < 10, l7 y = l5 y := fun y hy => (L7 y (by omega)).trans (L' y (by omega))
      have w6 : Val m 13 l7 (&6) J := .loc ((at_ 6 (by omega)).trans f6) (by omega)
      refine .all (Nat.le_refl _) (w6.at_ hb J41 3) (by have := b32 (J + 3); omega) fun s hs l8 L8 e8 => .weaken (.when fun c2 => ?_) fun h h' => h ?_
      · have at8 : ∀ y < 10, l8 y = l5 y := fun y hy => (L8 y (by omega)).trans (at_ y hy)
        exact selfArgsP_ok N (nm := nm) hI hb S ((at8 1 (by omega)).trans f1) ((at8 6 (by omega)).trans f6) ((at8 7 (by omega)).trans f7) ((at8 8 (by omega)).trans f8) (at8 9 (by omega))
          ((L8 10 (by omega)).trans (L7 10 (by omega))) ((L8 11 (by omega)).trans ((L7 11 (by omega)).trans h4.symm)) e8 X32 J41 Y41 j32 (Nat.lt_trans hs (b32 _)) (by omega) t9 h1
      · have s32 := Nat.lt_trans hs (b32 _)
        have w6 : Val m 14 l8 (&6) J := (w6.on L8 (Nat.le_refl _)).up (by omega)
        have := ((((w6.at_ hb J41 4).nth (.loc e8 (by omega)) (b32 _) s32).at_ hb (by have := b32 (J + 4); omega) 11).gc 0).now
        show Exp.eval m l8 _ = l8 12
        rw [this, L8 12 (by omega), e7]; exact h'
    · obtain ⟨rfl, rfl⟩ := key _ us bs' e hl
      cases n1 with
      | const a1 a2 _ =>
        refine h a1 s hs ?_
        rw [gc]
        exact LH.inj ((LH.name hI.tabs (FileHost.name hI.tabs (hw s hs))).symm.trans (LH.name hI.tabs a2))
      | _ => omega

end R.Blk

end Soulgem
