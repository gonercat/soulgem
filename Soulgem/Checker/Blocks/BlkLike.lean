module

public import Soulgem.Checker.Blocks.BlkGroup

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc}
  {b : Nat → Nat} {T : Nat → Option Tree}

theorem pis_lift {e : Nat} {ψ ψ' : DForm} : ∀ (n i : Nat) (A A' : Nat → Tree), (∀ j < n, A j = (A' j).lift e (i + j)) → ψ = ψ'.lift e (i + n) →
    (List.range n).foldr (fun j φ => .pi (A j) φ) ψ = ((List.range n).foldr (fun j φ => .pi (A' j) φ) ψ').lift e i
  | 0, _, _, _, _, h => h
  | n + 1, i, A, A', h, h' => by
    simp only [List.range_succ_eq_map, List.foldr_cons, List.foldr_map, DForm.lift]
    rw [h 0 (Nat.succ_pos _), pis_lift n (i + 1) (fun j => A (j + 1)) (fun j => A' (j + 1)) (fun j hj => ?_) (by rw [h']; congr 1; omega)]
    · rfl
    · rw [h (j + 1) (Nat.succ_lt_succ hj)]; congr 1; omega

def headAt (b : Nat → Nat) (r f : Nat) : Nat × Nat := match b (f + 4) with
  | 1 => classOf (b (r + b (f + 5)))
  | _ => (b (f + 5) + 1, b (f + 6))

theorem formAt_head {r f : Nat} (h : b (f + 4) ≠ 0) : formAt T b r f = (List.range (b f)).foldr (fun j φ => .pi (piDom (piAt T b f j)) φ)
    (.recur (headAt b r f) (argsOf (b (f + 7)) (tmAt T (b (f + 2))))) := by
  unfold formAt headAt
  generalize b (f + 4) = x at *
  match x with
  | 0 => exact absurd rfl h
  | 1 | x + 2 => rfl

theorem formAt_const {r f : Nat} (h : b (f + 4) = 0) : formAt T b r f = (List.range (b f)).foldr (fun j φ => .pi (piDom (piAt T b f j)) φ) .const := by
  unfold formAt; simp only [h]

structure Like (T : Nat → Option Tree) (b : Nat → Nat) (e i r r' f f' : Nat) : Prop where
  len : b f = b f'
  kind : b (f + 4) = 0 ↔ b (f' + 4) = 0
  pis : ∀ j < b f, piDom (piAt T b f j) = (piDom (piAt T b f' j)).lift e (i + j)
  head : b (f + 4) ≠ 0 → headAt b r f = headAt b r' f' ∧
    argsOf (b (f + 7)) (tmAt T (b (f + 2))) = (argsOf (b (f' + 7)) (tmAt T (b (f' + 2)))).map (·.lift e (i + b f))

theorem lift_skip {e n : Nat} : ∀ {t : Tree} {c : Nat}, (∀ j, c ≤ j → j < c + n → ¬ (t.lift e (c + n)).reads j) → t.lift e (c + n) = t.lift e c
  | .atom .., _, _ | .sort _, _, _ | .const .., _, _ | .lit _, _, _ => rfl
  | .bvar i, c, h => by
    simp only [Tree.lift] at *
    by_cases h1 : i < c + n
    · by_cases h2 : i < c
      · simp [h1, h2]
      · exact absurd (by simp [h1, Tree.reads]) (h i (by omega) h1)
    · simp [h1, show ¬ i < c by omega]
  | .app f a, c, h => by
    simp only [Tree.lift, Tree.reads, not_or] at *
    rw [lift_skip fun j h1 h2 => (h j h1 h2).1, lift_skip fun j h1 h2 => (h j h1 h2).2]
  | .lam a b, c, h | .pi a b, c, h => by
    simp only [Tree.lift, Tree.reads, not_or, show c + n + 1 = c + 1 + n by omega] at *
    rw [lift_skip fun j h1 h2 => (h j h1 h2).1, lift_skip fun j h1 h2 => ?_]
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (h j (by omega) (by omega)).2
  | .letE a v b, c, h => by
    simp only [Tree.lift, Tree.reads, not_or, show c + n + 1 = c + 1 + n by omega] at *
    rw [lift_skip fun j h1 h2 => (h j h1 h2).1, lift_skip fun j h1 h2 => (h j h1 h2).2.1, lift_skip fun j h1 h2 => ?_]
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (h j (by omega) (by omega)).2.2
  | .proj _ _ t, c, h => by
    simp only [Tree.lift, Tree.reads] at *
    rw [lift_skip h]

def TypesUnread (T : Nat → Option Tree) (b : Nat → Nat) (i n f : Nat) : Prop :=
  (∀ j < b f, ∀ x, i + j ≤ x → x < i + j + n → ¬ (piDom (piAt T b f j)).reads x) ∧
    (b (f + 4) ≠ 0 → ∀ a ∈ argsOf (b (f + 7)) (tmAt T (b (f + 2))), ∀ x, i + b f ≤ x → x < i + b f + n → ¬ a.reads x)

theorem Like.form {e i n r r' f f' : Nat} (h : Like T b e (i + n) r r' f f') (ha : TypesUnread T b i n f) : formAt T b r f = (formAt T b r' f').lift e i := by
  have hp : ∀ j < b f, piDom (piAt T b f j) = (piDom (piAt T b f' j)).lift e (i + j) := fun j hj => by
    have h1 := h.pis j hj
    have h2 := ha.1 j hj
    rw [h1, show i + n + j = i + j + n by omega] at h2
    rw [h1, show i + n + j = i + j + n by omega, lift_skip h2]
  by_cases hk : b (f + 4) = 0
  · rw [formAt_const hk, formAt_const (h.kind.mp hk), ← h.len]
    exact pis_lift _ _ _ _ hp rfl
  · rw [formAt_head hk, formAt_head (mt h.kind.mpr hk), ← h.len]
    refine pis_lift _ _ _ _ hp ?_
    have h2 := ha.2 hk
    rw [(h.head hk).2, List.forall_mem_map] at h2
    rw [(h.head hk).1, (h.head hk).2, DForm.lift]
    refine congrArg _ (List.map_congr_left fun a hm => ?_)
    have := h2 a hm
    rw [show i + n + b f = i + b f + n by omega] at this ⊢
    exact lift_skip this

theorem wp_code {d f c x y : Nat} (hb : ∀ i, rd m .bs i = b i) (hf : l f = x) (hc : l c = y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 40) (hk : b (x + 4) ≠ 0)
    {Q : Mem → Loc → Prop} (hQ : ∀ v, classOf v = headAt b (b (y + 4)) x → Q m (set l d v)) : wp P (fun _ => True) n (codeP d f c) Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have a1 : ∀ i < 16, (x + i) % 2 ^ 64 = x + i := fun i hi => by omega
  have g4 := b32 (y + 4); have g5 := b32 (x + 5); have g6 := b32 (x + 6)
  refine wp_ite (fun h => wp_set (hQ _ ?_)) fun h => wp_seq (wp_need fun h' => wp_set (hQ _ ?_))
  · simp only [Cnd.holds, Exp.eval, hf, hb, a1, Nat.reduceLT] at h
    simp only [Exp.eval, hf, hc, hb, a1, Nat.reduceLT, headAt, h, show (y + 4) % 2 ^ 64 = y + 4 by omega]
    rw [show (b (y + 4) + b (x + 5)) % 2 ^ 64 = b (y + 4) + b (x + 5) by omega]
  · simp only [Cnd.holds, Exp.eval, hf, hb, a1, Nat.reduceLT] at h h'
    simp only [Exp.eval, hf, hb, a1, Nat.reduceLT]
    rw [show ((b (x + 5) + 2) % 2 ^ 64 * 2 ^ 16 % 2 ^ 64 + b (x + 6)) % 2 ^ 64 = codeOf (b (x + 5) + 1) (b (x + 6)) by unfold codeOf; omega, classOf_code h']
    unfold headAt; split
    · contradiction
    · rfl

theorem pi_node (N : Naming) [CmpHost N B] (hI : Inv m G B) {t : Nat} {x : Tree} (hx : G.term t = some x) (h : rd m .nd t / 2 ^ 62 = 2) :
    ∃ A c, x = .pi A c ∧ G.term (rd m .nd t / 2 ^ 31 % 2 ^ 31) = some A ∧ G.term (rd m .nd t % 2 ^ 31) = some c := by
  obtain ⟨A, c, rfl⟩ : ∃ f a, x = .pi f a := by
    cases (hI.terms _ _ hx).node <;> first | exact ⟨_, _, rfl⟩ | omega
  have h1 : G.term (fnOf (rd m .nd t)) = some A := CmpHost.dom N hI.tabs (.inr hx)
  have h2 : G.term (argOf (rd m .nd t)) = some c := by cases (hI.terms _ _ hx).node; assumption
  exact ⟨A, c, rfl, h1, h2⟩

theorem wp_term (N : Naming) [CmpHost N B] (hI : Inv m G B) {e : Exp} {Q : Mem → Loc → Prop} (hQ : ∀ x, G.term (e.eval m l) = some x → Q m l) :
    wp P (fun _ => True) n (termP e) Q m l :=
  wp_need fun ⟨h1, h2, h3⟩ => have ⟨x, hx⟩ := CmpHost.used N hI.tabs h1 (keptE_ok h2) h3; hQ x hx

theorem wp_like (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {K e i c c' f f' : Nat} (h0 : l 0 = K) (h7 : l 7 = e)
    (h14 : l 14 = i) (h12 : l 12 = c) (h13 : l 13 = c') (h15 : l 15 = f) (h16 : l 16 = f') (hK : K < 2 ^ 32) (hc : c < 2 ^ 40) (hc' : c' < 2 ^ 40)
    (hf : f < 2 ^ 32) (hf' : f' < 2 ^ 32) (hi : i < 2 ^ 32) {Q : Mem → Loc → Prop}
    (hQ : ∀ l', (∀ y < 17, l' y = l y) → Like G.term b e (i + b (K + 3)) (b (c + 4)) (b (c' + 4)) f f' → Q m l') :
    wp P (fun _ => True) n likeP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have a0 : ∀ i < 16, (K + i) % 2 ^ 64 = K + i := fun i hi => by omega
  have a1 : ∀ i < 16, (f + i) % 2 ^ 64 = f + i := fun i hi => by omega
  have a2 : ∀ i < 16, (f' + i) % 2 ^ 64 = f' + i := fun i hi => by omega
  have a3 : ∀ i j, j < 2 ^ 32 → (b i + j) % 2 ^ 64 = b i + j := fun i j _ => by have := b32 i; omega
  have a4 : ∀ i j, j < 2 ^ 32 → (b i + j * 2 ^ 2 % 2 ^ 64) % 2 ^ 64 = b i + 4 * j := fun i j _ => by have := b32 i; omega
  have k3 := b32 (K + 3); have g0 := b32 f
  have dep : ∀ j < 2 ^ 32, ((i + b (K + 3)) % 2 ^ 64 + j) % 2 ^ 64 = i + b (K + 3) + j := fun j _ => by omega
  have look : ∀ {l' : Loc}, (∀ y < 17, l' y = l y) → l' 0 = K ∧ l' 7 = e ∧ l' 12 = c ∧ l' 13 = c' ∧ l' 14 = i ∧ l' 15 = f ∧ l' 16 = f' := fun h =>
    ⟨(h _ (by decide)).trans h0, (h _ (by decide)).trans h7, (h _ (by decide)).trans h12, (h _ (by decide)).trans h13, (h _ (by decide)).trans h14,
      (h _ (by decide)).trans h15, (h _ (by decide)).trans h16⟩
  have over : ∀ {l' : Loc} {y v : Nat}, 17 ≤ y → (∀ y < 17, l' y = l y) → ∀ z < 17, set l' y v z = l z := fun {l' y v} hy h z hz => by
    have e : z ≠ y := by omega
    simp only [set, e, ite_false]; exact h z hz
  refine wp_seq (wp_need fun k1 => wp_seq ?_)
  simp only [Cnd.holds, Exp.eval, h15, h16, hb] at k1
  refine wp_upto (k := b f) (fun j l' => (∀ y < 17, l' y = l y) ∧ ∀ j' < j, piDom (piAt G.term b f j') = (piDom (piAt G.term b f' j')).lift e (i + b (K + 3) + j'))
    ⟨over (Nat.le_refl _) fun _ _ => rfl, by simp⟩ (by omega) ?_ ?_ ?_
  · rintro j l' ⟨V, -⟩ _; simp [Exp.eval, look V, hb]
  · rintro k' _ j hj l₁ ⟨V, h⟩ ij
    have jj : j < 2 ^ 32 := by omega
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_term N hI fun x hx => wp_seq (wp_term N hI fun y hy => wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hk => ?_)))))))))))
    obtain ⟨-, x7, -, -, x14, x15, x16⟩ := look V
    have x0 := (look V).1
    simp only [Cnd.holds, Exp.eval, set, x15, x16, ij, hb, a1, a2, a4 _ _ jj, Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false] at hk hx hy ⊢
    refine wp_lift N hI (s := e) (d := i + b (K + 3) + j) (by simp only [fnE, Exp.eval]; omega) (by simp only [fnE, Exp.eval]; omega)
      (by simp [Exp.eval, set, x7]) (by simp only [Exp.eval, set, x14, x0, ij, hb, a0, dep _ jj, Nat.reduceLT, Nat.reduceEqDiff, ite_false])
      fun g t hg ht hgt => ⟨rfl, by simp [set, ij], over (Nat.le_refl _) (over (by decide) (over (by decide) (over (by decide) (over (by decide) V)))), fun j' hj' => ?_⟩
    simp only [fnE, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false] at hg ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h' | rfl
    · exact h j' h'
    obtain ⟨A, _, rfl, hA, -⟩ := pi_node N hI hx hk.1
    obtain ⟨A', _, rfl, hA', -⟩ := pi_node N hI hy hk.2
    obtain rfl := Option.some.inj (ht.symm.trans hA)
    obtain rfl := Option.some.inj (hg.symm.trans hA')
    simpa [piAt, tmAt, hx, hy, piDom] using hgt
  rintro l₁ ⟨V, hpis⟩ -
  obtain ⟨x0, x7, x12, x13, x14, x15, x16⟩ := look V
  refine wp_ite (fun hk => wp_need fun hk' => ?_) fun hk => wp_seq (wp_need fun ⟨hk', h77⟩ => wp_seq ?_)
  all_goals simp only [Cnd.holds, Exp.eval, x15, x16, hb, a1, a2, Nat.reduceLT] at hk hk'
  · exact hQ l₁ V ⟨k1, by simp [hk, hk'], hpis, fun h => absurd hk h⟩
  simp only [Cnd.holds, Exp.eval, x15, x16, hb, a1, a2, Nat.reduceLT] at h77
  refine wp_code hb x15 x12 hf hc hk fun v hv => wp_seq (wp_code hb (by simp [set, x16]) (by simp [set, x13]) hf' hc' hk' fun v' hv' => wp_seq (wp_need fun e' =>
    wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_term N hI fun u hu => wp_seq (wp_term N hI fun u' hu' => ?_))))))))
  simp only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false] at e'
  subst e'
  have V₁ := over (y := 19) (v := at' (&16) 2 |>.eval m (set (set (set l₁ 18 v) 19 v) 18 ((at' (&15) 2).eval m (set (set l₁ 18 v) 19 v)))) (by decide)
    (over (y := 18) (v := (at' (&15) 2).eval m (set (set l₁ 18 v) 19 v)) (by decide) (over (y := 19) (v := v) (by decide) (over (y := 18) (v := v) (by decide) V)))
  have y18 : (set (set (set (set l₁ 18 v) 19 v) 18 ((at' (&15) 2).eval m (set (set l₁ 18 v) 19 v))) 19
    ((at' (&16) 2).eval m (set (set (set l₁ 18 v) 19 v) 18 ((at' (&15) 2).eval m (set (set l₁ 18 v) 19 v))))) 18 = b (f + 2) := by
    simp [set, Exp.eval, x15, hb, a1]
  have y19 : (set (set (set (set l₁ 18 v) 19 v) 18 ((at' (&15) 2).eval m (set (set l₁ 18 v) 19 v))) 19
    ((at' (&16) 2).eval m (set (set (set l₁ 18 v) 19 v) 18 ((at' (&15) 2).eval m (set (set l₁ 18 v) 19 v))))) 19 = b (f' + 2) := by
    simp [set, Exp.eval, x16, hb, a2]
  have hu : G.term (b (f + 2)) = some u := by rw [← y18]; exact hu
  have hu' : G.term (b (f' + 2)) = some u' := by rw [← y19]; exact hu'
  generalize set (set (set (set l₁ 18 v) 19 v) 18 _) 19 _ = l₂ at V₁ y18 y19 ⊢
  have g7 := b32 (f + 7)
  refine wp_upto (k := b (f + 7)) (fun j l' => (∀ y < 17, l' y = l y) ∧ ∃ xs ys, xs.length = j ∧ xs = ys.map (·.lift e (i + b (K + 3) + b f)) ∧
      ∃ x y, G.term (l' 18) = some x ∧ G.term (l' 19) = some y ∧ u = x.apps xs ∧ u' = y.apps ys)
    ⟨over (Nat.le_refl _) V₁, [], [], rfl, rfl, u, u', by simp [set, y18, hu], by simp [set, y19, hu'], rfl, rfl⟩ (by omega) ?_ ?_ ?_
  · rintro j l' ⟨V, -⟩ _; simp [Exp.eval, look V, hb, a1]
  · rintro k' _ j hj l₃ ⟨V, xs, ys, hl, hxy, x, y, hx, hy, ex, ey⟩ ij
    have jj : j < 2 ^ 32 := by omega
    obtain ⟨x0, x7, -, -, x14, x15, x16⟩ := look V
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun hk => wp_seq ?_)))))
    simp only [Cnd.holds, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false] at hk ⊢
    refine wp_lift N hI (s := e) (d := i + b (K + 3) + b f) (by simp only [argE, Exp.eval]; omega) (by simp only [argE, Exp.eval]; omega)
      (by simp [Exp.eval, set, x7]) (by simp only [Exp.eval, set, x14, x0, x15, hb, a0, dep _ g0, Nat.reduceLT, Nat.reduceEqDiff, ite_false])
      fun g t hg ht hgt => wp_seq (wp_set (wp_set ⟨rfl, by simp [set, ij], over (Nat.le_refl _) (over (by decide) (over (by decide) (over (by decide) (over (by decide) V)))),
        t :: xs, g :: ys, by simp [hl], by simp [hxy, hgt], ?_⟩))
    simp only [argE, fnE, Exp.eval, set, Nat.reduceEqDiff, ite_true, ite_false] at hg ht ⊢
    obtain ⟨p, _, rfl, hp, ha⟩ := node_app (hI.terms _ _ hx) hk.1
    obtain ⟨p', _, rfl, hp', ha'⟩ := node_app (hI.terms _ _ hy) hk.2
    obtain rfl := Option.some.inj (ht.symm.trans ha)
    obtain rfl := Option.some.inj (hg.symm.trans ha')
    exact ⟨p, p', hp, hp', ex, ey⟩
  rintro l₃ ⟨V, xs, ys, hl, hxy, x, y, -, -, ex, ey⟩ -
  refine hQ l₃ V ⟨k1, by simp [hk, hk'], hpis, fun _ => ⟨hv.symm.trans hv', ?_⟩⟩
  rw [← h77]
  rw [show tmAt G.term (b (f + 2)) = u by simp [tmAt, hu], show tmAt G.term (b (f' + 2)) = u' by simp [tmAt, hu'], ex, ey, ← hl, argsOf_apps, hxy,
    List.length_map, argsOf_apps]

def LikeCtor (T : Nat → Option Tree) (b : Nat → Nat) (e n c c' : Nat) : Prop :=
  b c = b c' ∧ ∀ i < b c, Like T b e (i + n) (b (c + 4)) (b (c' + 4)) (b (b (c + 2) + i)) (b (b (c' + 2) + i))

theorem LikeCtor.forms {e n c c' : Nat} (h : LikeCtor T b e n c c') (ha : ∀ i < b c, TypesUnread T b i n (b (b (c + 2) + i))) :
    ctorForms T b c = (ctorForms T b c').zipIdx.map fun x => x.1.lift e x.2 := by
  refine List.ext_getElem? fun i => ?_
  simp only [ctorForms, List.getElem?_map, List.getElem?_zipIdx, ← h.1]
  by_cases hi : i < b c
  · simp [hi, (h.2 i hi).form (ha i hi)]
  · simp [hi]

def Alikes (T : Nat → Option Tree) (b : Nat → Nat) (e n p p' : Nat) : Prop :=
  ∀ s < n, b (p + 16 * s + 3) = b (p' + 16 * s + 3) ∧ ∀ c < b (p + 16 * s + 3), LikeCtor T b e n (b (p + 16 * s + 4) + 16 * c) (b (p' + 16 * s + 4) + 16 * c)

theorem Alikes.forms {e n p p' : Nat} (h : Alikes T b e n p p') (ha : ∀ s < n, ∀ c < b (p + 16 * s + 3), ∀ i < b (b (p + 16 * s + 4) + 16 * c),
    TypesUnread T b i n (b (b (b (p + 16 * s + 4) + 16 * c + 2) + i))) :
    eachCtor b (fun _ => ctorForms T b) n p = liftForms e (eachCtor b (fun _ => ctorForms T b) n p') := by
  simp only [eachCtor, liftForms, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have hs := List.mem_range.mp hs
  have h1 := h s hs
  simp only [Function.comp_def, List.map_map, ← h1.1]
  exact List.map_congr_left fun c hc => (h1.2 c (List.mem_range.mp hc)).forms (ha s hs c (List.mem_range.mp hc))

theorem wp_alike (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {K J e : Nat} (h0 : l 0 = K) (h5 : l 5 = J) (h7 : l 7 = e)
    (hK : K < 2 ^ 32) (hJ : J < 2 ^ 40) (hn : b (K + 3) = b (J + 3)) {Q : Mem → Loc → Prop}
    (hQ : ∀ l', (∀ y < 8, l' y = l y) → (K = J ∧ e = 0 ∨ Alikes G.term b e (b (K + 3)) (b (K + 4)) (b (J + 4))) → Q m l') :
    wp P (fun _ => True) n alikeP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have ad : ∀ x i, x < 2 ^ 41 → i < 16 → (x + i) % 2 ^ 64 = x + i := fun x i _ _ => by omega
  have a3 : ∀ x j, x < 2 ^ 32 → j < 2 ^ 32 → (x + j * 2 ^ 4 % 2 ^ 64) % 2 ^ 64 = x + 16 * j := fun i j _ _ => by omega
  refine wp_when (fun _ => ?_) fun h => hQ l (fun _ _ => rfl) ?_
  · refine wp_upto (k := b (K + 3)) (fun s l' => (∀ y < 8, l' y = l y) ∧ ∀ s' < s, b (b (K + 4) + 16 * s' + 3) = b (b (J + 4) + 16 * s' + 3) ∧
      ∀ c < b (b (K + 4) + 16 * s' + 3), LikeCtor G.term b e (b (K + 3)) (b (b (K + 4) + 16 * s' + 4) + 16 * c) (b (b (J + 4) + 16 * s' + 4) + 16 * c))
      ⟨fun y hy => by simp [set, show y ≠ 8 by omega], by simp⟩ (by have := b32 (K + 3); omega) ?_ ?_ fun l' h' _ => hQ l' h'.1 ?_
    · intro j l' h' _; simp [Exp.eval, h'.1 0 (by decide), h0, ad K 3 (by omega), hb]
    · rintro k₁ _ s hs l₁ ⟨V₁, h₁⟩ i₁
      have hs' : s < 2 ^ 32 := by have := b32 (K + 3); omega
      have x0 := V₁ 0 (by decide); have x5 := V₁ 5 (by decide)
      rw [h0] at x0; rw [h5] at x5
      have g1 := b32 (K + 4); have g2 := b32 (J + 4)
      refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun k3 => ?_)))))
      simp only [Exp.eval, set, x0, x5, i₁, hb, ad K 4 (by omega) (by decide), ad J 4 (by omega) (by decide), a3 _ _ g1 hs', a3 _ _ g2 hs',
        Nat.reduceEqDiff, ite_true, ite_false] at k3 ⊢
      obtain ⟨p, hp⟩ : ∃ p, p = b (K + 4) + 16 * s := ⟨_, rfl⟩
      obtain ⟨p', hp'⟩ : ∃ p, p = b (J + 4) + 16 * s := ⟨_, rfl⟩
      rw [← hp, ← hp'] at k3 ⊢
      have k3 : b (p + 3) = b (p' + 3) := by
        simpa [Cnd.holds, Exp.eval, set, hb, ad p 3 (by omega) (by decide), ad p' 3 (by omega) (by decide)] using k3
      refine wp_upto (k := b (p + 3)) (fun c l' => (∀ y < 8, l' y = l y) ∧ l' 8 = s ∧ l' 9 = p ∧ l' 10 = p' ∧
        ∀ c' < c, LikeCtor G.term b e (b (K + 3)) (b (p + 4) + 16 * c') (b (p' + 4) + 16 * c'))
        ⟨fun y hy => ?_, ?_, ?_, ?_, by simp⟩ (by have := b32 (p + 3); omega) ?_ ?_ ?_
      · rw [← V₁ y hy]; simp [set, show y ≠ 9 ∧ y ≠ 10 ∧ y ≠ 11 by omega]
      · simp [set, i₁]
      · simp [set]
      · simp [set]
      · rintro j l' ⟨_, _, y9, _⟩ _; simp [Exp.eval, y9, ad p 3 (by omega), hb]
      · rintro k₂ _ c hc l₂ ⟨V₂, y8, y9, y10, h₂⟩ i₂
        have hc' : c < 2 ^ 32 := by have := b32 (p + 3); omega
        have g3 := b32 (p + 4); have g4 := b32 (p' + 4)
        refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun k4 => ?_)))))
        simp only [Exp.eval, set, y9, y10, i₂, hb, ad p 4 (by omega) (by decide), ad p' 4 (by omega) (by decide), a3 _ _ g3 hc', a3 _ _ g4 hc',
          Nat.reduceEqDiff, ite_true, ite_false] at k4 ⊢
        obtain ⟨x, hx⟩ : ∃ x, x = b (p + 4) + 16 * c := ⟨_, rfl⟩
        obtain ⟨x', hx'⟩ : ∃ x, x = b (p' + 4) + 16 * c := ⟨_, rfl⟩
        rw [← hx, ← hx'] at k4 ⊢
        have k4 : b x = b x' := by simpa [Cnd.holds, Exp.eval, set, hb] using k4
        refine wp_upto (k := b x) (fun i l' => (∀ y < 8, l' y = l y) ∧ l' 8 = s ∧ l' 9 = p ∧ l' 10 = p' ∧ l' 11 = c ∧ l' 12 = x ∧ l' 13 = x' ∧
          ∀ i' < i, Like G.term b e (i' + b (K + 3)) (b (x + 4)) (b (x' + 4)) (b (b (x + 2) + i')) (b (b (x' + 2) + i')))
          ⟨fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ (by have := b32 x; omega) ?_ ?_ ?_
        · rw [← V₂ y hy]; simp [set, show y ≠ 12 ∧ y ≠ 13 ∧ y ≠ 14 by omega]
        iterate 6 simp [set, y8, y9, y10, i₂]
        · rintro j l' ⟨_, _, _, _, _, z, _⟩ _; simp [Exp.eval, z, hb]
        · rintro k₃ _ i hi l₃ ⟨V₃, z8, z9, z10, z11, z12, z13, h₃⟩ i₃
          have hi' : i < 2 ^ 32 := by have := b32 x; omega
          have g5 := b32 (x + 2); have g6 := b32 (x' + 2)
          refine wp_seq (wp_set (wp_seq (wp_set ?_)))
          simp only [Exp.eval, set, z12, z13, i₃, hb, ad x 2 (by omega) (by decide), ad x' 2 (by omega) (by decide), Nat.reduceEqDiff, ite_true, ite_false]
          rw [show (b (x + 2) + i) % 2 ^ 64 = b (x + 2) + i by omega, show (b (x' + 2) + i) % 2 ^ 64 = b (x' + 2) + i by omega]
          refine wp_like N hI hb (K := K) (e := e) (i := i) (c := x) (c' := x') (f := b (b (x + 2) + i)) (f' := b (b (x' + 2) + i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
            hK (by omega) (by omega) (b32 _) (b32 _) hi' fun l₄ V₄ L => ⟨rfl, ?_, ⟨fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' hi'' => ?_⟩⟩
          · simp [set, V₃, h0]
          · simp [set, V₃, h7]
          iterate 5 simp [set, i₃, z12, z13]
          · rw [V₄ 14 (by decide)]; simp [set, i₃]
          · rw [← V₃ y hy]; simp only [set, show y ≠ 14 by omega, ite_false]; rw [V₄ y (by omega)]
            simp [set, show y ≠ 15 ∧ y ≠ 16 by omega]
          iterate 6 simp [set, V₄, z8, z9, z10, z11, z12, z13]
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi'' with h' | rfl
            · exact h₃ i' h'
            · exact L
        · rintro l₃ ⟨V₃, z8, z9, z10, z11, -, -, h₃⟩ -
          refine ⟨rfl, z11, fun y hy => ?_, ?_, ?_, ?_, fun c' hc'' => ?_⟩
          · rw [← V₃ y hy]; simp [set, show y ≠ 11 by omega]
          iterate 3 simp [set, z8, z9, z10]
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hc'' with h' | rfl
            · exact h₂ c' h'
            · rw [← hx, ← hx']; exact ⟨k4, h₃⟩
      · rintro l₂ ⟨V₂, y8, -, -, h₂⟩ -
        refine ⟨rfl, y8, fun y hy => ?_, fun s' hs'' => ?_⟩
        · rw [← V₂ y hy]; simp [set, show y ≠ 8 by omega]
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hs'' with h' | rfl
          · exact h₁ s' h'
          · rw [← hp, ← hp']; exact ⟨k3, h₂⟩
    · exact .inr h'.2
  · have h : K = J ∧ e = 0 := by simpa [Cnd.holds, Exp.eval, h0, h5, h7, Classical.not_not] using h
    exact .inl h

end Soulgem.R.Blk
