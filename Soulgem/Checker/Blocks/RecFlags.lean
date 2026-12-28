module

public import Soulgem.Checker.Blocks.RecLevel
public import Soulgem.Checker.Blocks.BlkSee

/-! A table of marks (Soulgem/Checker/Blocks/RecLevel.lean) that is not 0 continues with the arguments of the result; the mark of a field that
is no proof but argument `i` of the result is `i + 1`. -/

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {M m : Mem} {G : Ghost} {l l' : Loc} {k x y q : Nat} {b : Nat → Nat} {qe : Exp} {F : Prop}

theorem Shows.when {c : Cnd} {s : Stmt} (h : c.holds m l → Shows P m k s l F) : Shows P m k (when c s) l (c.holds m l → F) :=
  .ite (fun hc => (h hc).weaken fun h _ => h) fun hc => .skip fun h => absurd h hc

def flagAt (M : Mem) (r k : Nat) : Nat := gcAt M r 10 / 2 ^ k % 2
def flagE (r : Exp) (k : Nat) : Exp := .low 1 (.shr k (gcE r 10))

theorem flagE_eval (r : Exp) (k : Nat) : (flagE r k).eval m l = flagAt m (r.eval m l) k := by
  simp only [flagE, Exp.eval, flagAt, gcE_eval, Nat.pow_one]

theorem flag_iff {r k : Nat} : flag M r k = true ↔ flagAt M r k = 1 := by
  rw [flag, flagAt, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]

theorem flagAt_bit (r k : Nat) : flagAt M r k = 0 ∨ flagAt M r k = 1 := by unfold flagAt; omega

theorem flag_false {r k : Nat} : flag M r k = false ↔ flagAt M r k = 0 := by
  have := flagAt_bit (M := M) r k
  rw [← Bool.not_eq_true, flag_iff]; omega

def downP (x : Nat) : Stmt :=
  hint (x + 2) ;; need (&(x + 1) ≺ #(2 ^ 32)) ;; x + 3 ≔ L .nd (&x) ;;
  .ite (&(x + 3) ≺ #(3 * 2 ^ 62))
    (.ite (&(x + 2) ≐ #0) (x ≔ fnE (&(x + 3))) (when (.not (.shr 62 (&(x + 3)) ≐ #0)) (x + 1 ≔ &(x + 1) ⊞ #1) ;; x ≔ argE (&(x + 3)))) (
  .ite (.shr 58 (&(x + 3)) ≐ #51)
    (.ite (&(x + 2) ≐ #0) (cellOf .lt .wt (&x) (&(x + 3)) 0 x) (.ite (&(x + 2) ≐ #1) (cellOf .lt .wt (&x) (&(x + 3)) 1 x)
      (x + 1 ≔ &(x + 1) ⊞ #1 ;; cellOf .lt .wt (&x) (&(x + 3)) 2 x)))
    (need (.shr 58 (&(x + 3)) ≐ #52) ;; cellOf .jt .jw (&x) (&(x + 3)) 2 x))

def readsP (x : Nat) (t d n : Exp) : Stmt :=
  x ≔ t ;; termP (&x) ;; x + 1 ≔ d ;; .loop (.not (.shr 58 (L .nd (&x)) ≐ #48)) (downP x) ;;
  need (.not (idxE (L .nd (&x)) ≺ &(x + 1)) ⋏ idxE (L .nd (&x)) ≺ &(x + 1) ⊞ n ⋏ &(x + 1) ≺ #(2 ^ 32) ⋏ n ≺ #(2 ^ 32))

def Along (G : Ghost) (u : Tree) (d x : Nat) (l : Loc) : Prop := ∃ w, G.term (l x) = some w ∧ ∀ i, w.reads (l (x + 1) + i) → u.reads (d + i)

theorem wp_down (N : Naming) [CmpHost N B] (hI : Inv m G B) {u : Tree} {n d : Nat} (hx : x + 3 < 99) (h : Along G u d x l) :
    wp P (fun _ => True) n (downP x) (fun m' l' => m' = m ∧ Below x l l' ∧ Along G u d x l') m l := by
  obtain ⟨w, h1, h2⟩ := h
  refine wp_seq (wp_seq (wp_set (wp_set (wp_seq (wp_need fun g => wp_seq (wp_set ?_))))))
  generalize hl : set (set (set l (x + 2) _) 99 _) (x + 3) _ = l₁
  have L₁ : Below x l l₁ := fun y hy => by subst hl; simp [set, show y ≠ 99 by omega, show y ≠ x + 2 by omega, show y ≠ x + 3 by omega]
  have e0 : l₁ x = l x := by subst hl; simp [set, show x ≠ 99 by omega]
  have e1 : l₁ (x + 1) = l (x + 1) := by subst hl; simp [set, show x + 1 ≠ 99 by omega]
  have e3 : l₁ (x + 3) = rd m .nd (l x) := by subst hl; simp [set, Exp.eval, show x ≠ 99 by omega]
  have g : l (x + 1) < 2 ^ 32 := by simpa [Cnd.holds, Exp.eval, set, show x + 1 ≠ 99 by omega] using g
  clear hl
  obtain ⟨t, ht⟩ : ∃ t, t = l x := ⟨_, rfl⟩
  rw [← ht] at h1 e0 e3
  have fin : ∀ {l₂ : Loc} {v δ : Nat} {p : Tree}, Below x l l₂ → l₂ x = v → l₂ (x + 1) = l (x + 1) + δ → G.term v = some p → (∀ i, p.reads (i + δ) → w.reads i) →
      m = m ∧ Below x l l₂ ∧ Along G u d x l₂ := fun L a b c e =>
    ⟨rfl, L, _, a ▸ c, fun i hi => h2 i (e _ (by rw [b, Nat.add_right_comm] at hi; exact hi))⟩
  have cell : ∀ {a c : Col} {i δ : Nat} {p : Tree} {l₂ : Loc}, Below x l l₂ → l₂ x = t → l₂ (x + 3) = rd m .nd t → l₂ (x + 1) = l (x + 1) + δ → i < 3 →
      G.term (rd m (if t < 2 ^ 30 then a else c) (idxOf (rd m .nd t) * 3 + i)) = some p → (∀ i, p.reads (i + δ) → w.reads i) →
      wp P (fun _ => True) n (cellOf a c (&x) (&(x + 3)) i x) (fun m' l' => m' = m ∧ Below x l l' ∧ Along G u d x l') m l₂ := by
    intro a c i δ p l₂ L₂ a0 a3 a1 hi h3 h4
    have ad : ∀ q : Col, (L q (.mul (idxE (&(x + 3))) #3 ⊞ #i)).eval m l₂ = rd m q (idxOf (rd m .nd t) * 3 + i) := fun q => by
      have h' : idxOf (rd m .nd t) < 2 ^ 31 := Nat.mod_lt _ (by decide)
      have h5 : (idxE (&(x + 3))).eval m l₂ = idxOf (rd m .nd t) := by simp only [idxE, Exp.eval, a3]; rfl
      simp only [Exp.eval] at h5 ⊢
      rw [h5]; congr 1; omega
    refine wp_ite (fun g => wp_set ?_) fun g => wp_set ?_
    · have g : l₂ x < 2 ^ 30 := g
      rw [a0] at g; rw [ite_eq_left g] at h3
      exact fin (L₂.trans (.set (Nat.le_refl _))) (by simp only [set, ite_true]; exact ad a) (by simpa [set] using a1) h3 h4
    · have g : ¬ l₂ x < 2 ^ 30 := g
      rw [a0] at g; rw [ite_eq_right g] at h3
      exact fin (L₂.trans (.set (Nat.le_refl _))) (by simp only [set, ite_true]; exact ad c) (by simpa [set] using a1) h3 h4
  have up : (set l₁ (x + 1) ((&(x + 1) ⊞ #1 : Exp).eval m l₁)) (x + 1) = l (x + 1) + 1 := by
    simp only [set, ite_true, Exp.eval, e1]; omega
  have q1 : ∀ {l₂ : Loc}, l₂ (x + 3) = rd m .nd t → (fnE (&(x + 3))).eval m l₂ = fnOf (rd m .nd t) := fun h => by simp only [fnE, Exp.eval, h]; rfl
  have q2 : ∀ {l₂ : Loc}, l₂ (x + 3) = rd m .nd t → (argE (&(x + 3))).eval m l₂ = argOf (rd m .nd t) := fun h => by simp only [argE, Exp.eval, h]; rfl
  have node := (hI.terms _ _ h1).node
  refine wp_ite (fun c1 => ?_) fun c1 => wp_ite (fun c2 => ?_) fun c2 => wp_seq (wp_need fun c3 => ?_)
  all_goals simp only [Cnd.holds, Exp.eval, e3] at c1
  all_goals try simp only [Cnd.holds, Exp.eval, e3] at c2
  all_goals try simp only [Cnd.holds, Exp.eval, e3] at c3
  · refine wp_ite (fun _ => wp_set ?_) fun _ => wp_seq (wp_when (fun hb => wp_set (wp_set ?_)) fun hb => wp_set ?_)
    · obtain ⟨p, h3, h4⟩ : ∃ p, G.term (fnOf (rd m .nd t)) = some p ∧ ∀ i, p.reads i → w.reads i := by
        cases node with
        | app _ h5 _ => exact ⟨_, h5, fun _ => .inl⟩
        | lam _ _ => exact ⟨_, CmpHost.dom N hI.tabs (.inl h1), fun _ => .inl⟩
        | pi _ _ => exact ⟨_, CmpHost.dom N hI.tabs (.inr h1), fun _ => .inl⟩
        | _ => omega
      exact fin (δ := 0) (L₁.trans (.set (Nat.le_refl _))) (by simp only [set, ite_true]; exact q1 e3) (by simpa [set] using e1) h3 h4
    · simp only [Cnd.holds, Exp.eval, e3] at hb
      obtain ⟨p, h3, h4⟩ : ∃ p, G.term (argOf (rd m .nd t)) = some p ∧ ∀ i, p.reads (i + 1) → w.reads i := by
        cases node with
        | app _ _ _ => omega
        | lam _ h5 => exact ⟨_, h5, fun _ => .inr⟩
        | pi _ h5 => exact ⟨_, h5, fun _ => .inr⟩
        | _ => omega
      refine fin (δ := 1) (L₁.trans ((Below.set (by omega)).trans (.set (Nat.le_refl _)))) ?_ ?_ h3 h4
      · simp only [set, ite_true]; exact q2 (by simp [set, e3])
      · rw [← up]; simp [set]
    · simp only [Cnd.holds, Exp.eval, e3, Classical.not_not] at hb
      obtain ⟨p, h3, h4⟩ : ∃ p, G.term (argOf (rd m .nd t)) = some p ∧ ∀ i, p.reads i → w.reads i := by
        cases node with
        | app _ _ h5 => exact ⟨_, h5, fun _ => .inr⟩
        | _ => omega
      exact fin (δ := 0) (L₁.trans (.set (Nat.le_refl _))) (by simp only [set, ite_true]; exact q2 e3) (by simpa [set] using e1) h3 h4
  · obtain ⟨A, v, c, rfl, hv, hc⟩ : ∃ A v c, w = .letE A v c ∧ G.term (part m t 1) = some v ∧ G.term (part m t 2) = some c := by
      cases node with
      | letE _ h3 h4 => exact ⟨_, _, _, rfl, h3, h4⟩
      | _ => omega
    refine wp_ite (fun _ => cell (δ := 0) L₁ e0 e3 e1 (by decide) (CmpHost.letE N hI.tabs h1) fun _ => .inl) fun _ =>
      wp_ite (fun _ => cell (δ := 0) L₁ e0 e3 e1 (by decide) hv fun _ h => .inr (.inl h)) fun _ => wp_seq (wp_set ?_)
    exact cell (δ := 1) (L₁.trans (.set (by omega))) (by simp [set, e0]) (by simp [set, e3]) up (by decide) hc fun _ h => .inr (.inr h)
  · obtain ⟨S, i, c, rfl, hc⟩ : ∃ S i c, w = .proj S i c ∧ G.term (pcell m t 2) = some c := by
      cases node with
      | proj _ h3 _ h4 => exact ⟨_, _, _, rfl, h4⟩
      | _ => omega
    exact cell (δ := 0) L₁ e0 e3 e1 (by decide) hc fun _ h => h

theorem reads_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) {t d n : Exp} {vt vd vn : Nat} (hx : x + 3 < 99) (ht : Is m l x t vt) (hd : Is m l x d vd)
    (hn : Is m l x n vn) : Shows P m x (readsP x t d n) l (∃ o < vn, (tmAt G.term vt).reads (vd + o)) := by
  refine .set' (Nat.le_refl _) fun l₁ L₁ a1 => .term N hI fun u hu => ?_
  have a1 : l₁ x = vt := a1.trans ht.self
  have hu : G.term (l₁ x) = some u := hu
  rw [a1] at hu
  rw [show tmAt G.term vt = u by simp [tmAt, hu]]
  refine fun fuel => wp_seq (wp_set (wp_seq ?_))
  refine wp_loop (fun m' l' => m' = m ∧ Below x l₁ l' ∧ Along G u vd x l') ⟨rfl, .set (by omega), u, by simp [set, a1, hu], fun i hi => ?_⟩ ?_ ?_
  · simpa [set, hd.get _ L₁] using hi
  · rintro fuel' - _ l' ⟨rfl, L', h⟩ -
    exact wp_mono (wp_down N hI hx h) fun _ _ ⟨a, b, c⟩ => ⟨a, L'.trans b, c⟩
  · rintro m l' ⟨rfl, L', w, h1, h2⟩ hc
    refine wp_need fun ⟨g1, g2, g3, g4⟩ => ⟨rfl, L', ?_⟩
    simp only [Cnd.holds, idxE, Exp.eval, Classical.not_not, hn.get _ (L₁.trans L')] at hc g1 g2 g3 g4
    have key : ∀ k, w = .bvar (idxOf k) → idxOf (rd m .nd (l' x)) = idxOf k → ∃ o < vn, u.reads (vd + o) := by
      rintro k rfl e
      have e' : rd m .nd (l' x) / 2 ^ 27 % 2 ^ 31 = idxOf k := e
      rw [e'] at g1 g2
      exact ⟨idxOf k - l' (x + 1), by omega, h2 _ (show idxOf k = _ by omega)⟩
    cases (hI.terms _ _ h1).node with
    | bvar _ => exact key _ rfl rfl
    | _ => omega

def ownType (b : Nat → Nat) (q s : Nat) : Nat := b (q + 4) + 16 * s
def ownCtor (b : Nat → Nat) (q s c : Nat) : Nat := b (ownType b q s + 4) + 16 * c

def PlainField (b : Nat → Nat) (c j : Nat) : Prop :=
  b (b (b (c + 2) + j)) = 0 ∧ b (b (b (c + 2) + j) + 4) = 0 ∧ b (b (b (c + 2) + j) + 2) = b (b (c + 1) + 2 * j)

structure RecurSays (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) : Prop where
  same : ∀ s < b (q + 3), flagAt M (typeRow b (b (q + 4)) s) 1 = flagAt M (typeRow b (b (q + 4)) 0) 1
  no : flagAt M (typeRow b (b (q + 4)) 0) 1 = 0 → ∀ s < b (q + 3), ∀ c < b (ownType b q s + 3), ∀ j < b (ownCtor b q s c), PlainField b (ownCtor b q s c) j
  yes : flagAt M (typeRow b (b (q + 4)) 0) 1 ≠ 0 → ∃ s < b (q + 3), ∃ c < b (ownType b q s + 3), ∃ j < b (ownCtor b q s c),
    ∃ o < b (q + 3), (tmAt T (b (b (ownCtor b q s c + 1) + 2 * j))).reads (j + o)

def ownTypeE (q s : Exp) : Exp := at_ q 4 ⊞ .shl 4 s

def recurP (x : Nat) (q : Exp) : Stmt :=
  x ≔ flagE (at_ (at_ q 4) 11) 1 ;;
  forP (x + 1) (at_ q 3) (x + 2 ≔ ownTypeE q (&(x + 1)) ;; need (flagE (at_ (&(x + 2)) 11) 1 ≐ &x) ;;
    when (&x ≐ #0) (forP (x + 3) (at_ (&(x + 2)) 3) (x + 4 ≔ ownTypeE (&(x + 2)) (&(x + 3)) ;; forP (x + 5) (L .bs (&(x + 4)))
      (x + 6 ≔ L .bs (at_ (&(x + 4)) 2 ⊞ &(x + 5)) ;;
        need (L .bs (&(x + 6)) ≐ #0 ⋏ at_ (&(x + 6)) 4 ≐ #0 ⋏ at_ (&(x + 6)) 2 ≐ L .bs (at_ (&(x + 4)) 1 ⊞ .shl 1 (&(x + 5)))))))) ;;
  when (.not (&x ≐ #0)) (hint (x + 1) ;; hint (x + 2) ;; hint (x + 3) ;; need (&(x + 1) ≺ at_ q 3) ;; x + 4 ≔ ownTypeE q (&(x + 1)) ;;
    need (&(x + 2) ≺ at_ (&(x + 4)) 3) ;; x + 5 ≔ ownTypeE (&(x + 4)) (&(x + 2)) ;; need (&(x + 3) ≺ L .bs (&(x + 5))) ;;
    readsP (x + 6) (L .bs (at_ (&(x + 5)) 1 ⊞ .shl 1 (&(x + 3)))) (&(x + 3)) (at_ q 3))

theorem at_is (hb : ∀ i, rd m .bs i = b i) (hq : Is m l x qe q) (i : Nat) : Is m l x (at_ qe i) (b (q + i)) := ⟨fun _ L => by
  ev [at_, hq.get _ L]; simp only [hb]⟩

theorem own_is (hb : ∀ i, rd m .bs i = b i) (hq : Is m l x qe q) {e : Exp} {s : Nat} (hs : Is m l x e s) (h32 : s < 2 ^ 32) :
    Is m l x (ownTypeE qe e) (b (q + 4) + 16 * s) := ⟨fun _ L => by
  have : b (q + 4) < 2 ^ 32 := hb _ ▸ rd_lt m .bs _
  simp only [ownTypeE, Exp.eval, (at_is hb hq 4).get _ L, hs.get _ L]; omega⟩

theorem cell_is (hb : ∀ i, rd m .bs i = b i) {e e' : Exp} {u v : Nat} (h : Is m l x e u) (h' : Is m l x e' v) : Is m l x (L .bs (e ⊞ e')) (b (u + v)) :=
  ⟨fun _ L => by ev [h.get _ L, h'.get _ L]; simp only [hb]⟩

theorem twice_is {e : Exp} {v : Nat} (h : Is m l x e v) (h32 : v < 2 ^ 32) : Is m l x (.shl 1 e) (2 * v) :=
  ⟨fun _ L => by simp only [Exp.eval, h.get _ L]; omega⟩

theorem recurP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hM : ∀ c ∈ fileCols, ∀ i, rd m c i = rd M c i) (hb : ∀ i, rd m .bs i = b i)
    (hx : x + 9 < 99) (hq : Is m l x qe q) : Shows P m x (recurP x qe) l (RecurSays M G.term b q) := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => hM .gc (by decide) _
  have fl : ∀ j i, flagAt m j i = flagAt M j i := fun j i => by rw [flagAt, gc]; rfl
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .def_ (v := flagAt M (typeRow b (b (q + 4)) 0) 1) ⟨fun l' L => ?_⟩ fun l₁ L₁ x₀ => ?_
  · rw [flagE_eval, fl, ((at_is hb (at_is hb hq 4) 11)).get _ L]; rfl
  have q₁ : Is m l₁ (x + 1) qe q := hq.mono L₁ (Nat.le_succ _)
  generalize hr₀ : flagAt M (typeRow b (b (q + 4)) 0) 1 = r at x₀
  refine Shows.weaken (F := (∀ s < b (q + 3), flagAt M (typeRow b (b (q + 4)) s) 1 = r ∧ (r = 0 → ∀ c < b (ownType b q s + 3), ∀ j < b (ownCtor b q s c),
    PlainField b (ownCtor b q s c) j)) ∧ (r ≠ 0 → ∃ s < b (q + 3), ∃ c < b (ownType b q s + 3), ∃ j < b (ownCtor b q s c),
    ∃ o < b (q + 3), (tmAt G.term (b (b (ownCtor b q s c + 1) + 2 * j))).reads (j + o))) ?_ ?_
  · refine .both (.all (Nat.le_refl _) (at_is hb q₁ 3).get (by have := b32 (q + 3); omega) fun s hs l₂ L₂ e₂ => ?_) fun l₂ L₂ _ => ?_
    · have s32 : s < 2 ^ 32 := Nat.lt_trans hs (b32 _)
      have q₂ : Is m l₂ (x + 2) qe q := q₁.mono L₂ (Nat.le_succ _)
      have x₀ := x₀.mono L₂ (Nat.le_succ _)
      refine .def_ (own_is hb q₂ (.var (by omega) e₂) s32) fun l₃ L₃ x₂ => .both (.need fun h => ?_) fun l₄ L₄ _ => ?_
      · have x₀ := x₀.mono L₃ (Nat.le_succ _)
        simp only [Cnd.holds, flagE_eval, fl, (at_is hb x₂ 11).self, x₀.self] at h
        exact h
      · have x₀ := (x₀.mono L₃ (Nat.le_succ _)).mono L₄ (Nat.le_refl _)
        have x₂ := x₂.mono L₄ (Nat.le_refl _)
        refine (Shows.when fun _ => .all (Nat.le_refl _) (at_is hb x₂ 3).get (by have := b32 (b (q + 4) + 16 * s + 3); omega) fun c hc l₅ L₅ e₅ => ?_).weaken
          fun h (hr : r = 0) => h (show l₄ x = 0 from x₀.s.trans hr)
        have c32 : c < 2 ^ 32 := Nat.lt_trans hc (b32 _)
        have x₂ := x₂.mono L₅ (Nat.le_succ _)
        refine .def_ (own_is hb x₂ (.var (by omega) e₅) c32) fun l₆ L₆ x₄ => .all (Nat.le_refl _) (N := b (ownCtor b q s c)) (fun l' L => ?_)
          (by have := b32 (ownCtor b q s c); omega) fun j hj l₇ L₇ e₇ => ?_
        · ev [x₄.loc L]; simp only [hb]; rfl
        have j32 : j < 2 ^ 32 := Nat.lt_trans hj (b32 _)
        have x₄ := x₄.mono L₇ (Nat.le_succ _)
        have x₅ : Is m l₇ (x + 5 + 1) (&(x + 5)) j := .var (by omega) e₇
        refine .def_ (cell_is hb (at_is hb x₄ 2) x₅) fun l₈ L₈ x₆ => .need fun ⟨g1, g2, g3⟩ => ?_
        have x₄ := x₄.mono L₈ (Nat.le_succ _)
        have x₅ := x₅.mono L₈ (Nat.le_succ _)
        simp only [Cnd.holds, (at_is hb x₆ 4).self, (at_is hb x₆ 2).self, (cell_is hb (at_is hb x₄ 1) (twice_is x₅ j32)).self] at g1 g2 g3
        ev [x₆.s] at g1; simp only [hb] at g1
        exact ⟨g1, g2, g3⟩
    · have x₀ := x₀.mono L₂ (Nat.le_refl _)
      have q₂ := q₁.mono L₂ (Nat.le_refl _)
      refine (Shows.when (k := x + 1) (l := l₂) fun _ => ?_).weaken fun h (hr : r ≠ 0) => h (show ¬ l₂ x = 0 from x₀.s ▸ hr)
      refine .hint (Nat.le_refl _) (by omega) fun s s32 l₃ L₃ e₃ => .hint (Nat.le_refl _) (by omega) fun c c32 l₄ L₄ e₄ =>
        .hint (Nat.le_refl _) (by omega) fun j j32 l₅ L₅ e₅ => ?_
      have q₅ := ((q₂.mono L₃ (Nat.le_succ _)).mono L₄ (Nat.le_succ _)).mono L₅ (Nat.le_succ _)
      have x₁ : Is m l₅ (x + 1 + 1 + 1 + 1) (&(x + 1)) s := .var (by omega) ((L₅ _ (by omega)).trans ((L₄ _ (by omega)).trans e₃))
      have x₂ : Is m l₅ (x + 1 + 1 + 1 + 1) (&(x + 2)) c := .var (by omega) ((L₅ _ (by omega)).trans e₄)
      have x₃ : Is m l₅ (x + 1 + 1 + 1 + 1) (&(x + 3)) j := .var (by omega) e₅
      refine .need' fun g1 => .def_ (own_is hb q₅ x₁ s32) fun l₆ L₆ x₄ => .need' fun g2 => .def_ (own_is hb x₄ (x₂.mono L₆ (Nat.le_succ _)) c32) fun l₇ L₇ x₅ =>
        .need' fun g3 => ?_
      simp only [Cnd.holds, x₁.self, (at_is hb q₅ 3).self] at g1
      simp only [Cnd.holds, (x₂.mono L₆ (Nat.le_succ _)).self, (at_is hb x₄ 3).self] at g2
      have x₃ := (x₃.mono L₆ (Nat.le_succ _)).mono L₇ (Nat.le_succ _)
      have g3 : l₇ (x + 3) < (L .bs (&(x + 5))).eval m l₇ := g3
      rw [x₃.s] at g3; ev [x₅.s] at g3; simp only [hb] at g3
      have q₇ := (q₅.mono L₆ (Nat.le_succ _)).mono L₇ (Nat.le_succ _)
      refine (reads_ok N hI (by omega) (cell_is hb (at_is hb x₅ 1) (twice_is x₃ j32)) x₃ (at_is hb q₇ 3)).weaken fun h => ⟨s, g1, c, g2, j, g3, h⟩
  · rintro ⟨h1, h2⟩
    subst hr₀
    exact ⟨fun s hs => (h1 s hs).1, fun hr s hs => (h1 s hs).2 hr, h2⟩

def FlagsFit (f : Nat → Nat) (nt ni nc nx nf eta w z p a : Nat) : Prop :=
  f 2 = 1 ∧ (¬ eta = 0 ∧ f 6 = 1 ∧ f 5 = 1 ∧ f 1 = 0 ∧ nt = 1 ∨ eta = 0 ∧ f 6 = 0) ∧ (f 5 = 0 ∨ nc = 1 ∧ nx = 0 ∧ (¬ z = 1 ∨ w = 0)) ∧
    (f 4 = 0 ∨ z = 1 ∧ nc = 1 ∧ nf = 0) ∧
    (f 7 = 0 ∨ ¬ p = 0 ∨ ni = 0 ∧ nt = 1 ∧ (nc = 0 ∨ nc = 1 ∧ (f 6 = 1 ∨ f 4 = 1))) ∧ (z = 1 ∧ f 3 = 1 ∧ f 5 = 0 ∧ f 7 = 0 ∨ f 3 = 0 ∧ (a = 1 ∨ ¬ z = 1)) ∨
  f 2 = 0 ∧ (¬ eta = 0 ∧ f 1 = 0 ∨ eta = 0 ∧ (f 1 = 1 ∨ ¬ nc = 1 ∨ ¬ nx = 0 ∨ z = 1 ∧ ¬ w = 0))

def flagsC (f : Nat → Exp) (nt ni nc nx nf eta w z p a : Exp) : Cnd :=
  f 2 ≐ #1 ⋏ (.not (eta ≐ #0) ⋏ f 6 ≐ #1 ⋏ f 5 ≐ #1 ⋏ f 1 ≐ #0 ⋏ nt ≐ #1 ⋎ eta ≐ #0 ⋏ f 6 ≐ #0) ⋏
    (f 5 ≐ #0 ⋎ nc ≐ #1 ⋏ nx ≐ #0 ⋏ (.not (z ≐ #1) ⋎ w ≐ #0)) ⋏ (f 4 ≐ #0 ⋎ z ≐ #1 ⋏ nc ≐ #1 ⋏ nf ≐ #0) ⋏
    (f 7 ≐ #0 ⋎ .not (p ≐ #0) ⋎ ni ≐ #0 ⋏ nt ≐ #1 ⋏ (nc ≐ #0 ⋎ nc ≐ #1 ⋏ (f 6 ≐ #1 ⋎ f 4 ≐ #1))) ⋏
    (z ≐ #1 ⋏ f 3 ≐ #1 ⋏ f 5 ≐ #0 ⋏ f 7 ≐ #0 ⋎ f 3 ≐ #0 ⋏ (a ≐ #1 ⋎ .not (z ≐ #1))) ⋎
  f 2 ≐ #0 ⋏ (.not (eta ≐ #0) ⋏ f 1 ≐ #0 ⋎ eta ≐ #0 ⋏ (f 1 ≐ #1 ⋎ .not (nc ≐ #1) ⋎ .not (nx ≐ #0) ⋎ z ≐ #1 ⋏ .not (w ≐ #0)))

def TargetsFit (T : Nat → Option Tree) (b : Nat → Nat) (c w nx : Nat) : Prop :=
  ∃ (e : Tree) (args : List Tree), args.length = nx ∧ tmAt T (b (c + 3)) = e.apps args ∧ ∀ j < b c, b (w + j) = 0 ∨ ∃ i : Nat, args[i]? = some (.bvar (b c - 1 - j))

def InstPlain (M : Mem) (b : Nat → Nat) (q g : Nat) : Prop :=
  flagAt M (typeRow b (b (b (q + 7) + 16 * g + 4)) 0) 2 = 1 ∧ flagAt M (typeRow b (b (b (q + 7) + 16 * g + 4)) 0) 3 = 0

def NoMarks (M : Mem) (b : Nat → Nat) (q a : Nat) : Prop := a = 1 → (∀ s < b (q + 3), ∀ c < b (ownType b q s + 3), markAt b q s c = 0) ∧
  ∀ g < b (q + 6), InstPlain M b q g

def AllFit (M : Mem) (b : Nat → Nat) (q z p a : Nat) : Prop := ∀ s < b (q + 3),
  FlagsFit (flagAt M (typeRow b (b (q + 4)) s)) (b (q + 3)) (b (q + 6)) (b (ownType b q s + 3)) (b (ownType b q s + 1)) (b (ownCtor b q s 0))
    (b (ownType b q s + 5)) (markAt b q s 0) z p a

def LargeFit (T : Nat → Option Tree) (b : Nat → Nat) (q p e : Nat) : Prop :=
  e = 0 ∨ ¬ p = 0 ∨ (b (q + 6) = 0 ∧ b (q + 3) = 1 ∧ b (ownType b q 0 + 3) < 2) ∧
    (b (ownType b q 0 + 3) = 1 → b (ownType b q 0 + 5) = 0 → ¬ markAt b q 0 0 = 0 → TargetsFit T b (ownCtor b q 0 0) (markAt b q 0 0) (b (ownType b q 0 + 1)))

def KFit (M : Mem) (b : Nat → Nat) (q z : Nat) : Prop := ∀ i < b (q + 9), flagAt M (recRow b (b (q + 10)) i) 1 = 0 ∨
  z = 1 ∧ b (q + 9) = 1 ∧ b (ownType b q 0 + 3) = 1 ∧ gcAt M (ctorRow b (b (q + 4)) 0 0) 12 = 0

structure FlagsSay (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q z p e : Nat) : Prop where
  types : ∃ a, NoMarks M b q a ∧ AllFit M b q z p a
  large : LargeFit T b q p e
  k : KFit M b q z

def markE (q s c : Exp) : Exp := L .bs (at_ q 18 ⊞ L .bs (at_ q 16 ⊞ s) ⊞ c)

def targetsP (x : Nat) (c w nx : Exp) : Stmt :=
  x + 3 ≔ w ⊞ L .bs c ⊞ #1 ;; need (&(x + 3) ≺ #(2 ^ 32)) ;; x + 4 ≔ at_ c 3 ;; termP (&(x + 4)) ;; unappP (x + 4) (x + 4 + 1) (x + 4 + 2) nx (&(x + 3)) ;;
  forP (x + 5) (L .bs c) (x + 6 ≔ L .bs (w ⊞ &(x + 5)) ;; when (.not (&(x + 6) ≐ #0)) (x + 7 ≔ L .bs (&(x + 3) ⊞ &(x + 6) ⊟ #1) ;;
    need (&(x + 6) ⊟ #1 ≺ nx ⋏ nodeE (&(x + 7)) 48 ⋏ idxE (L .nd (&(x + 7))) ≐ L .bs c ⊟ #1 ⊟ &(x + 5))))

def flagsP (x : Nat) (q z p e : Exp) : Stmt :=
  hint x ;; when (&x ≐ #1) (forP (x + 1) (at_ q 3) (x + 2 ≔ ownTypeE q (&(x + 1)) ;; forP (x + 3) (at_ (&(x + 2)) 3) (need (markE q (&(x + 1)) (&(x + 3)) ≐ #0))) ;;
    forP (x + 1) (at_ q 6) (x + 2 ≔ at_ (at_ (at_ q 7 ⊞ .shl 4 (&(x + 1))) 4) 11 ;; need (flagE (&(x + 2)) 2 ≐ #1 ⋏ flagE (&(x + 2)) 3 ≐ #0))) ;;
  forP (x + 1) (at_ q 3) (x + 2 ≔ ownTypeE q (&(x + 1)) ;; x + 3 ≔ at_ (&(x + 2)) 11 ;;
    need (flagsC (flagE (&(x + 3))) (at_ q 3) (at_ q 6) (at_ (&(x + 2)) 3) (at_ (&(x + 2)) 1) (L .bs (at_ (&(x + 2)) 4)) (at_ (&(x + 2)) 5)
      (markE q (&(x + 1)) #0) z p (&x))) ;;
  x + 1 ≔ at_ q 4 ;; x + 2 ≔ at_ (&(x + 1)) 4 ;;
  when (.not (e ≐ #0) ⋏ p ≐ #0) (need (at_ q 6 ≐ #0 ⋏ at_ q 3 ≐ #1 ⋏ at_ (&(x + 1)) 3 ≺ #2) ;; x + 3 ≔ markE q #0 #0 ;;
    when (at_ (&(x + 1)) 3 ≐ #1 ⋏ at_ (&(x + 1)) 5 ≐ #0 ⋏ .not (&(x + 3) ≐ #0)) (targetsP (x + 4) (&(x + 2)) (&(x + 3)) (at_ (&(x + 1)) 1))) ;;
  forP (x + 3) (at_ q 9) (x + 4 ≔ L .bs (at_ q 10 ⊞ .shl 4 (&(x + 3)) ⊞ #2) ;;
    need (flagE (&(x + 4)) 1 ≐ #0 ⋎ z ≐ #1 ⋏ at_ q 9 ≐ #1 ⋏ at_ (&(x + 1)) 3 ≐ #1 ⋏ gcE (at_ (&(x + 2)) 12) 12 ≐ #0))

theorem cell0_is (hb : ∀ i, rd m .bs i = b i) {e : Exp} {u : Nat} (h : Is m l x e u) : Is m l x (L .bs e) (b u) :=
  ⟨fun _ L => by simp only [Exp.eval, h.get _ L, hb]⟩

theorem lit_is (v : Nat) : Is m l x (#v) v := ⟨fun _ _ => rfl⟩

theorem mark_is (hb : ∀ i, rd m .bs i = b i) (hq : Is m l x qe q) {es ec : Exp} {s c : Nat} (hs : Is m l x es s) (hc : Is m l x ec c) :
    Is m l x (markE qe es ec) (markAt b q s c) := ⟨fun _ L => by
  ev [markE, at_, hq.get _ L, hs.get _ L, hc.get _ L]; simp only [hb]; rfl⟩

theorem targetsP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {ce we ne : Exp} {c w nx : Nat} (hc : Is m l x ce c)
    (hw : Is m l x we w) (hn : Is m l x ne nx) (w32 : w < 2 ^ 32) (n32 : nx < 2 ^ 32) :
    Shows P m x (targetsP x ce we ne) l (TargetsFit G.term b c w nx) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .let_ (by omega) fun l₁ L₁ e₁ => .need' fun hsum => .set' (Nat.le_refl _) fun l₂ L₂ e₂ => .term N hI fun u hu => ?_
  have e₁ : l₁ (x + 3) = w + b c + 1 := by
    rw [e₁]; simp only [Exp.eval, hw.self, hc.self, hb]; have := b32 c; omega
  have hsum : w + b c + 1 < 2 ^ 32 := e₁ ▸ show l₁ (x + 3) < 2 ^ 32 from hsum
  have e₂ : l₂ (x + 4) = b (c + 3) := by rw [e₂]; exact (at_is hb hc 3).get _ L₁
  have L₁₂ : Below x l l₂ := L₁.trans (L₂.mono (by omega))
  have e₃ : l₂ (x + 3) = w + b c + 1 := (L₂ _ (by omega)).trans e₁
  have hu : G.term (l₂ (x + 4)) = some u := hu
  refine .head hI hb (Nat.le_refl _) hu (N := nx) (a := w + b c + 1) (fun l' L => hn.get _ (L₁₂.trans (L.mono (by omega))))
    (fun l' L => (L _ (by omega)).trans e₃) n32 hsum fun l₃ e L₃ _ hue => ?_
  have L₁₃ : Below x l l₃ := L₁₂.trans (L₃.mono (by omega))
  refine .weaken (.all (C := fun j => b (w + j) = 0 ∨ ∃ i : Nat, ((List.range nx).map fun j => tmAt G.term (b (w + b c + 1 + j)))[i]? = some (Tree.bvar (b c - 1 - j)))
    (by omega) (cell0_is hb (hc.mono L₁₃ (y := x + 5) (by omega))).get (by have := b32 c; omega) fun j hj l₄ L₄ e₄ => ?_) fun h => ?_
  · have L₁₄ : Below x l l₄ := L₁₃.trans (L₄.mono (by omega))
    have x₅ : Is m l₄ (x + 5 + 1) (&(x + 5)) j := .var (by omega) e₄
    have x₃ : Is m l₄ (x + 5 + 1) (&(x + 3)) (w + b c + 1) := .var (by omega) ((L₄ _ (by omega)).trans ((L₃ _ (by omega)).trans e₃))
    refine .def_ (cell_is hb (hw.mono L₁₄ (by omega)) x₅) fun l₅ L₅ x₆ => ?_
    have L₁₅ : Below x l l₅ := L₁₄.trans (L₅.mono (by omega))
    have m32 := b32 (w + j)
    refine .ite (fun h0 => .let_ (Nat.le_refl _) fun l₆ L₆ e₆ => .need fun ⟨g1, g2, g3⟩ => .inr ?_) fun h0 => .skip (.inl ?_)
    · have h0 : ¬ l₅ (x + 6) = 0 := h0
      rw [x₆.s] at h0
      have a6 : l₆ (x + 6) = b (w + j) := (L₆ _ (by omega)).trans x₆.s
      have a5 : l₆ (x + 5) = j := (L₆ _ (by omega)).trans ((L₅ _ (by omega)).trans e₄)
      have a3 : l₅ (x + 3) = w + b c + 1 := x₃.loc L₅
      have a7 : l₆ (x + 7) = b (w + b c + 1 + (b (w + j) - 1)) := by
        rw [e₆]; simp only [Exp.eval, a3, x₆.s, hb]; refine congrArg b ?_; omega
      have hc₆ := (cell0_is hb hc).get _ (L₁₅.trans (L₆.mono (by omega)))
      obtain ⟨tt, h4, h5⟩ := nodeE_ok N hI (t := l₆ (x + 7)) rfl (by decide) g2
      have g1 : (l₆ (x + 6) + 2 ^ 64 - 1) % 2 ^ 64 < ne.eval m l₆ := g1
      have g3 : idxOf (rd m .nd (l₆ (x + 7))) = ((Exp.eval m l₆ (L .bs ce) + 2 ^ 64 - 1) % 2 ^ 64 + 2 ^ 64 - l₆ (x + 5)) % 2 ^ 64 := g3
      rw [a6, hn.get _ (L₁₅.trans (L₆.mono (by omega)))] at g1
      rw [hc₆, a5] at g3
      have := b32 c
      refine ⟨b (w + j) - 1, ?_⟩
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      rw [a7] at h4
      simp only [Option.map_some, tmAt, h4, Option.getD_some]
      cases (hI.terms _ _ (a7 ▸ h4)).node with
      | bvar _ => rw [← a7] at *; rw [g3]; congr 2; omega
      | _ => omega
    · exact x₆.s.symm.trans (Classical.not_not.mp h0)
  · exact ⟨e, _, by simp, by simpa [tmAt, e₂ ▸ hu] using hue, h⟩

theorem flagsP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hM : ∀ c ∈ fileCols, ∀ i, rd m c i = rd M c i) (hb : ∀ i, rd m .bs i = b i)
    (hx : x < 99) (hq : Is m l x qe q) {ze pe ee : Exp} {z p e : Nat} (hz : Is m l x ze z) (hp : Is m l x pe p) (he : Is m l x ee e) :
    Shows P m x (flagsP x qe ze pe ee) l (FlagsSay M G.term b q z p e) := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => hM .gc (by decide) _
  have fl : ∀ j i, flagAt m j i = flagAt M j i := fun j i => by rw [flagAt, gc]; rfl
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .hint (Nat.le_refl _) hx fun a _ l₁ L₁ e₁ => ?_
  have V : ∀ {l' y}, Below (x + 1) l₁ l' → x + 1 ≤ y → Is m l' y qe q ∧ Is m l' y ze z ∧ Is m l' y pe p ∧ Is m l' y ee e ∧ Is m l' y (&x) a :=
    fun L hy => have L' := L₁.trans (L.mono (Nat.le_succ _)); have hy : x ≤ _ := by omega
      ⟨hq.mono L' hy, hz.mono L' hy, hp.mono L' hy, he.mono L' hy, .var (by omega) ((L _ (by omega)).trans e₁)⟩
  refine .weaken (F := NoMarks M b q a ∧ AllFit M b q z p a ∧ LargeFit G.term b q p e ∧ KFit M b q z) (.both
    ((Shows.when (F := (∀ s < b (q + 3), ∀ c < b (ownType b q s + 3), markAt b q s c = 0) ∧ ∀ g < b (q + 6), InstPlain M b q g) fun _ => .both
      (.all (Nat.le_refl _) (at_is hb (V (.refl _ _) (Nat.le_refl _)).1 3).get (by have := b32 (q + 3); omega) fun s hs l₂ L₂ e₂ => ?_) fun l₂ L₂ _ =>
        .all (Nat.le_refl _) (at_is hb (V L₂ (Nat.le_refl _)).1 6).get (by have := b32 (q + 6); omega) fun g hg l₃ L₃ e₃ => ?_).weaken
      fun h (ha : a = 1) => h (show l₁ x = 1 from e₁.trans ha)) fun l₂ L₂ _ =>
    .both (.all (Nat.le_refl _) (at_is hb (V L₂ (Nat.le_refl _)).1 3).get (by have := b32 (q + 3); omega) fun s hs l₃ L₃ e₃ => ?_) fun l₃ L₃ _ => ?_)
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨a, h1, h2⟩, h3, h4⟩
  · have s32 : s < 2 ^ 32 := Nat.lt_trans hs (b32 _)
    have q₂ := (V (L₂.mono (Nat.le_refl _)) (y := x + 2) (by omega)).1
    have x₁ : Is m l₂ (x + 2) (&(x + 1)) s := .var (by omega) e₂
    refine .def_ (own_is hb q₂ x₁ s32) fun l₃ L₃ x₂ => .all (Nat.le_refl _) (at_is hb x₂ 3).get (by have := b32 (ownType b q s + 3); omega) fun c hc l₄ L₄ e₄ => .need fun h => ?_
    have L₃₄ := L₃.trans (L₄.mono (Nat.le_succ _))
    simp only [Cnd.holds, (mark_is hb (q₂.mono L₃₄ (y := x + 4) (by omega)) (x₁.mono L₃₄ (by omega)) (.var (by omega) e₄)).self] at h
    exact h
  · have g32 : g < 2 ^ 32 := Nat.lt_trans hg (b32 _)
    have q₃ := (V (L₂.trans L₃) (y := x + 2) (by omega)).1
    have x₁ : Is m l₃ (x + 2) (&(x + 1)) g := .var (by omega) e₃
    have i₃ : Is m l₃ (x + 2) (at_ qe 7 ⊞ .shl 4 (&(x + 1))) (b (q + 7) + 16 * g) := ⟨fun _ L => by
      have := b32 (q + 7)
      simp only [Exp.eval, (at_is hb q₃ 7).get _ L, x₁.loc L]; omega⟩
    refine .def_ (v := typeRow b (b (b (q + 7) + 16 * g + 4)) 0) (at_is hb (at_is hb i₃ 4) 11) fun l₄ L₄ x₂ => .need fun h => ?_
    simp only [Cnd.holds, flagE_eval, fl, x₂.self] at h
    exact h
  · have s32 : s < 2 ^ 32 := Nat.lt_trans hs (b32 _)
    obtain ⟨q₃, z₃, p₃, e₃', a₃⟩ := V (L₂.trans L₃) (y := x + 2) (by omega)
    have x₁ : Is m l₃ (x + 2) (&(x + 1)) s := .var (by omega) e₃
    refine .def_ (own_is hb q₃ x₁ s32) fun l₄ L₄ x₂ => .def_ (at_is hb x₂ 11) fun l₅ L₅ x₃ => .need fun h => ?_
    have L₄₅ := L₄.trans (L₅.mono (Nat.le_succ _))
    have q₅ := q₃.mono L₄₅ (y := x + 4) (by omega)
    have x₂ := x₂.mono L₅ (Nat.le_succ _)
    have f (k : Nat) : (flagE (&(x + 3)) k).eval m l₅ = flagAt M (typeRow b (b (q + 4)) s) k := by rw [flagE_eval, fl, x₃.self]; rfl
    simp only [flagsC, Cnd.holds, f, (at_is hb q₅ 3).self, (at_is hb q₅ 6).self, (at_is hb x₂ 3).self, (at_is hb x₂ 1).self, (at_is hb x₂ 5).self,
      (cell0_is hb (at_is hb x₂ 4)).self, (mark_is hb q₅ (x₁.mono L₄₅ (by omega)) (lit_is 0)).self, (z₃.mono L₄₅ (y := x + 4) (by omega)).self,
      (p₃.mono L₄₅ (y := x + 4) (by omega)).self, (e₃'.mono L₄₅ (y := x + 4) (by omega)).self, (a₃.mono L₄₅ (y := x + 4) (by omega)).self] at h
    exact h
  · obtain ⟨q₃, z₃, p₃, e₃, -⟩ := V (L₂.trans L₃) (Nat.le_refl _)
    refine .def_ (at_is hb q₃ 4) fun l₄ L₄ x₁ => .def_ (at_is hb x₁ 4) fun l₅ L₅ x₂ => ?_
    have L₄₅ := L₄.trans (L₅.mono (Nat.le_succ _))
    have q₅ := q₃.mono L₄₅ (y := x + 3) (by omega)
    have z₅ := z₃.mono L₄₅ (y := x + 3) (by omega)
    have p₅ := p₃.mono L₄₅ (y := x + 3) (by omega)
    have e₅ := e₃.mono L₄₅ (y := x + 3) (by omega)
    have x₁ := x₁.mono L₅ (Nat.le_succ _)
    refine .both ((Shows.when (F := (b (q + 6) = 0 ∧ b (q + 3) = 1 ∧ b (ownType b q 0 + 3) < 2) ∧ (b (ownType b q 0 + 3) = 1 → b (ownType b q 0 + 5) = 0 →
        ¬ markAt b q 0 0 = 0 → TargetsFit G.term b (ownCtor b q 0 0) (markAt b q 0 0) (b (ownType b q 0 + 1)))) fun _ => ?_).weaken fun h => ?_)
      fun l₆ L₆ _ => .all (Nat.le_refl _) (at_is hb (q₅.mono L₆ (Nat.le_refl _)) 9).get (by have := b32 (q + 9); omega) fun i hi l₇ L₇ e₇ => ?_
    · refine .both (.need fun h => ?_) fun l₆ L₆ _ => .def_ (mark_is hb (q₅.mono L₆ (Nat.le_refl _)) (lit_is 0) (lit_is 0)) fun l₇ L₇ x₃ => ?_
      · simp only [Cnd.holds, (at_is hb q₅ 6).self, (at_is hb q₅ 3).self, (at_is hb x₁ 3).self] at h
        exact h
      · have x₁ := (x₁.mono L₆ (Nat.le_refl _)).mono L₇ (Nat.le_succ _)
        refine (Shows.when fun _ => targetsP_ok N hI hb ((x₂.mono L₆ (Nat.le_refl _)).mono L₇ (Nat.le_succ _)) x₃ (at_is hb x₁ 1) (b32 _) (b32 _)).weaken
          fun h h1 h2 h3 => h ?_
        simp only [Cnd.holds, (at_is hb x₁ 3).self, (at_is hb x₁ 5).self, x₃.self]
        exact ⟨h1, h2, h3⟩
    · by_cases h1 : e = 0
      · exact .inl h1
      by_cases h2 : p = 0
      · refine .inr (.inr (h ?_))
        simp only [Cnd.holds, e₅.self, p₅.self]; exact ⟨h1, h2⟩
      · exact .inr (.inl h2)
    · have L₆₇ := L₆.trans L₇
      have i32 : i < 2 ^ 32 := Nat.lt_trans hi (b32 _)
      have x₃ : Is m l₇ (x + 3 + 1) (&(x + 3)) i := .var (by omega) e₇
      refine .def_ (v := recRow b (b (q + 10)) i) ⟨fun l' L => ?_⟩ fun l₈ L₈ x₄ => .need fun h => ?_
      · ev [(at_is hb (q₅.mono L₆₇ (y := x + 3 + 1) (by omega)) 10).get _ L, x₃.loc L]; simp only [hb]; rfl
      · have L₆₈ := L₆₇.trans (L₈.mono (Nat.le_succ _))
        simp only [Cnd.holds, flagE_eval, fl, x₄.self, (z₅.mono L₆₈ (y := x + 5) (by omega)).self, (at_is hb (q₅.mono L₆₈ (y := x + 5) (by omega)) 9).self,
          (at_is hb (x₁.mono L₆₈ (y := x + 5) (by omega)) 3).self, gcE_eval, gc, (at_is hb (x₂.mono L₆₈ (y := x + 5) (by omega)) 12).self] at h
        exact h

end Soulgem.R.Blk
