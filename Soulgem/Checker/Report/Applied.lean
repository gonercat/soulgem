module

public import Soulgem.Checker.Report.Tells
import all Init.Prelude

/-! `tell` on applications, and on every term. -/

@[expose] public section

namespace Soulgem.Report

open R

variable {P : Fn → Stmt} {n d : Nat} {m m' m'' M : Mem} {l l' : Loc} {Q : Mem → Loc → Prop} {U : Name → Prop} {Δ : Binders}

def suc : Tree := .const `Nat.succ []

def sucs : Nat → Tree → Tree
  | 0, u => u
  | k + 1, u => .app suc (sucs k u)

theorem sucs_succ : ∀ k u, sucs (k + 1) u = sucs k (.app suc u)
  | 0, _ => rfl
  | k + 1, u => congrArg (Tree.app suc) (sucs_succ k u)

def nums {Γ : List Ty} : Nat → Tm Op Γ .nat
  | 0 => .zero
  | k + 1 => .succ (nums k)

theorem nums_enc {Γ : List Ty} (σ) : ∀ k, (nums (Γ := Γ) k).expand.enc σ = sucs k (.const `Nat.zero [])
  | 0 => rfl
  | k + 1 => congrArg (Tree.app suc) (nums_enc σ k)

theorem nums_numeral {Γ : List Ty} : ∀ k, (nums (Γ := Γ) k).numeral = some k
  | 0 => rfl
  | k + 1 => by rw [nums, Tm.numeral, nums_numeral k]; rfl

/-- The word `i` and the types of its operands and of its value. -/
theorem op_at : ∀ i < 12, ∀ w, ops[i]? = some w → ∃ a c, ∃ o : Op (.fn a (.fn a c)), w = ((o.core (Γ := [])).enc id, o.word) ∧
    if i < 10 then a = .nat ∧ c = (if i < 7 then .nat else .prop) else a = .prop ∧ c = .prop := by
  intro i hi w hw
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hw
  exacts [⟨_, _, .add, rfl, rfl, rfl⟩, ⟨_, _, .sub, rfl, rfl, rfl⟩, ⟨_, _, .mul, rfl, rfl, rfl⟩, ⟨_, _, .div, rfl, rfl, rfl⟩,
    ⟨_, _, .mod, rfl, rfl, rfl⟩, ⟨_, _, .pow, rfl, rfl, rfl⟩, ⟨_, _, .gcd, rfl, rfl, rfl⟩, ⟨_, _, .le, rfl, rfl, rfl⟩,
    ⟨_, _, .lt, rfl, rfl, rfl⟩, ⟨_, _, .dvd, rfl, rfl, rfl⟩, ⟨_, _, .and, rfl, rfl, rfl⟩, ⟨_, _, .or, rfl, rfl, rfl⟩]

theorem ops_good : ∀ w ∈ ops, Good (w.2 ++ [' ']) := by decide

/-- What the head `f` of an application is, by its number `k`; the registers are those of `app`. -/
def Head (U : Name → Prop) (M m : Mem) (l : Loc) (f : Tree) (k : Nat) : Prop :=
  k = 0 ∨
  (k = 1 ∧ ∃ A x, f = .app (.app (.const `Eq [.succ .zero]) A) x ∧ U `Eq ∧ T M ((argE &11).eval m l) A ∧ T M ((argE &7).eval m l) x) ∨
  (k = 2 ∧ ∃ N A z s, f = .app (.app (.app (.const `Nat.rec [.succ .zero]) (.lam N A)) z) s ∧ U `Nat.rec ∧
    (T M ((fnE (L .nd (argE (L .nd (fnE &11))))).eval m l) N ∧ T M ((argE (L .nd (argE (L .nd (fnE &11))))).eval m l) A) ∧
    T M ((argE &11).eval m l) z ∧ T M ((argE &7).eval m l) s) ∨
  (∃ i h x, i < 12 ∧ k = i + 3 ∧ f = .app h x ∧ (ops.map (·.1))[i]? = some h ∧ Uses U h ∧ T M ((argE &7).eval m l) x) ∨
  (k = 15 ∧ (ops.map (·.1))[12]? = some f ∧ Uses U f)

variable (hP : Procs P)
include hP

theorem wp_search (O : Owns M U) (H : Stage M d m) {u : Tree} (hu : T M (l 10) u) (h11 : l 11 = 0) (h12 : l 12 = 0)
    (h : ∀ l', (∀ y < 11, l' y = l y) → (l' 12 = 1 → ∃ i < 13, l' 11 = i + 1 ∧ (ops.map (·.1))[i]? = some u ∧ Uses U u) → Q m l') :
    wp P n (.loop (&12 ≐ #0 ⋏ &11 ≺ #13) (.call 12 .isword [&10, &11] ;; 11 ≔ &11 ⊞ #1)) Q m l := by
  refine wp_loop (fun m' l' => m' = m ∧ (∀ y < 11, l' y = l y) ∧ l' 11 ≤ 13 ∧
    (l' 12 = 1 → ∃ i < 13, l' 11 = i + 1 ∧ (ops.map (·.1))[i]? = some u ∧ Uses U u))
    ⟨rfl, fun _ _ => rfl, by omega, fun h => absurd (h12.symm.trans h) (by decide)⟩ ?_ ?_
  · rintro k _ m' l' ⟨rfl, g, g11, -⟩ ⟨-, c⟩
    have c : l' 11 < 13 := c
    refine wp_seq (wp_call fun k hk => ?_)
    rw [hP.isword]
    refine wp_mono (isword_ok hP O H (t := u) (by show T M (l' 10) u; rw [g 10 (by decide)]; exact hu)) fun m' l2 ⟨e, r⟩ => wp_set ⟨e, fun y hy => ?_, ?_, fun h2 => ?_⟩
    · exact ((ite_eq_right (by omega) : R.set _ 11 _ y = _).trans (ite_eq_right (by omega) : R.set _ 12 _ y = _)).trans (g y hy)
    · show (l' 11 + 1) % 2 ^ 64 ≤ 13; omega
    · obtain ⟨h3, h4⟩ := r h2
      exact ⟨l' 11, c, by show (l' 11 + 1) % 2 ^ 64 = _; omega, h3, h4⟩
  · rintro m' l' ⟨rfl, g, -, r⟩ _
    exact h l' g r

theorem headP_ok (O : Owns M U) (H : Stage M d m) {f : Tree} (hf : T M (l 6) f) (h7 : l 7 = rd M .nd (l 6))
    (h : ∀ l', (∀ y < 9, l' y = l y) → Head U M m l' f (l' 9) → Q m l') : wp P n tellP.head Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_set ?_)))
  let J : Loc → Prop := fun l1 => (∀ y < 9, l1 y = l y) ∧ l1 9 = 0 ∧
    ∃ u, T M (l1 10) u ∧ ((isApp &7).holds m l ∧ (∃ x, f = .app u x ∧ T M ((argE &7).eval m l) x) ∨ ¬ (isApp &7).holds m l ∧ u = f)
  have go : ∀ l1, J l1 → wp P n (11 ≔ L .nd &10 ;;
    .ite (isLam &11) (11 ≔ #0 ;; 12 ≔ #0 ;; .loop (&12 ≐ #0 ⋏ &11 ≺ #13) (.call 12 .isword [&10, &11] ;; 11 ≔ &11 ⊞ #1) ;;
        when (&12 ≐ #1) (.ite (isApp &7) (when (&11 ≺ #13) (9 ≔ &11 ⊞ #2)) (when (&11 ≐ #13) (9 ≔ #15)))) (
      when (isApp &7 ⋏ isApp &11) (12 ≔ L .nd (fnE &11) ;; .ite (isOwn 5 true &12) (9 ≔ #1) (
        when (isApp &12 ⋏ isOwn 3 true (L .nd (fnE &12)) ⋏ isLam (L .nd (argE &12))) (9 ≔ #2))))) Q m l1 := by
    rintro l1 ⟨g, h9, u, hu, r⟩
    have g7 := g 7 (by decide)
    have a7 : ∀ l', l' 7 = l 7 → ((isApp &7).holds m l' ↔ (isApp &7).holds m l) := fun l' e => by show l' 7 < _ ↔ l 7 < _; rw [e]; rfl
    have t7 : ∀ l', l' 7 = l 7 → (argE &7).eval m l' = (argE &7).eval m l := fun l' e => by show l' 7 % _ = l 7 % _; rw [e]
    refine wp_seq (wp_set (wp_ite (fun c => ?_) fun _ => ?_))
    · refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_search hP O H (u := u) hu rfl rfl fun l2 g2 r2 => ?_)))))
      have q : ∀ y < 11, l2 y = l1 y := fun y hy => ((g2 y hy).trans (ite_eq_right (by omega) : R.set _ 12 _ y = _)).trans
        ((ite_eq_right (by omega) : R.set _ 11 _ y = _).trans (ite_eq_right (by omega) : R.set _ 11 _ y = _))
      have q9 : ∀ v y, y < 9 → R.set l2 9 v y = l y := fun v y hy => (ite_eq_right (by omega) : R.set _ 9 _ y = _).trans ((q y (by omega)).trans (g y hy))
      have q7 : l2 7 = l 7 := (q 7 (by decide)).trans g7
      have no : Q m l2 := h l2 (fun y hy => (q y (by omega)).trans (g y hy)) (.inl ((q 9 (by decide)).trans h9))
      refine wp_when (fun c => ?_) fun _ => no
      obtain ⟨i, hi, e, h1, h2⟩ := r2 c
      refine wp_ite (fun c => wp_when (fun c1 => wp_set (h _ (q9 _) ?_)) fun _ => no) fun c => wp_when (fun c1 => wp_set (h _ (q9 _) ?_)) fun _ => no
      · rcases r with ⟨-, x, rfl, h4⟩ | ⟨hn, -⟩
        · have c1 : l2 11 < 13 := c1
          refine .inr (.inr (.inr (.inl ⟨i, u, x, by omega, ?_, rfl, h1, h2, ?_⟩)))
          · show (l2 11 + 2) % 2 ^ 64 = _; omega
          · rw [t7 _ (q9 _ 7 (by decide))]; exact h4
        · exact absurd ((a7 _ q7).mp c) hn
      · rcases r with ⟨h7, -⟩ | ⟨-, rfl⟩
        · exact absurd ((a7 _ q7).mpr h7) c
        · have c1 : l2 11 = 13 := c1
          cases (by omega : i = 12)
          exact .inr (.inr (.inr (.inr ⟨rfl, h1, h2⟩)))
    · refine wp_when (fun c => ?_) fun _ => h _ (fun y hy => (ite_eq_right (by omega) : R.set _ 11 _ y = _).trans (g y hy)) (.inl h9)
      obtain ⟨c1, c2⟩ := c
      rcases r with ⟨-, x, rfl, h4⟩ | ⟨hn, -⟩
      · obtain ⟨g2, a, rfl, h5, h6⟩ := app_inv (w := &11) (m := m) (l := R.set l1 11 _) (H.at hu) hu c2
        refine wp_seq (wp_set (wp_ite (fun c => wp_set (h _ ?_ ?_)) fun _ => wp_when (fun c => wp_set (h _ ?_ ?_)) fun _ => h _ ?_ (.inl h9)))
        case refine_1 | refine_3 => exact fun y hy => (ite_eq_right (by omega) : R.set _ 9 _ y = _).trans ((ite_eq_right (by omega) : R.set _ 12 _ y = _).trans ((ite_eq_right (by omega) : R.set _ 11 _ y = _).trans (g y hy)))
        case refine_5 => exact fun y hy => (ite_eq_right (by omega) : R.set _ 12 _ y = _).trans ((ite_eq_right (by omega) : R.set _ 11 _ y = _).trans (g y hy))
        · have h7 := own_inv (w := &12) (m := m) (l := R.set (R.set l1 11 _) 12 _) (H.at h5) h5 O H (c := `Eq) rfl c
          cases h7.1
          exact .inr (.inl ⟨rfl, a, x, rfl, h7.2 _ (by simp [Tree.uses]), h6, by rw [t7 _ (by exact g7)]; exact h4⟩)
        · obtain ⟨c3, c4, c5⟩ := c
          obtain ⟨g3, b, rfl, h8, h9⟩ := app_inv (w := &12) (m := m) (l := R.set (R.set l1 11 _) 12 _) (H.at h5) h5 c3
          have h10 := own_inv (w := L .nd (fnE &12)) (H.at h8) h8 O H (c := `Nat.rec) rfl c4
          cases h10.1
          obtain ⟨N, A, rfl, h11, h12⟩ := lam_inv (w := L .nd (argE &12)) (H.at h9) h9 c5
          exact .inr (.inr (.inl ⟨rfl, N, A, a, x, rfl, h10.2 _ (by simp [Tree.uses]), ⟨h11, h12⟩, h6, by rw [t7 _ (by exact g7)]; exact h4⟩))
      · exact absurd ((a7 _ g7).mp c1) hn
  refine wp_seq (wp_when (fun c => wp_set (go _ ?_)) fun c => go _ ?_)
  · obtain ⟨g, x, rfl, h1, h2⟩ := app_inv (w := &7) (l := l) (m := m) h7 hf c
    exact ⟨fun y hy => ((ite_eq_right (by omega) : R.set _ 10 _ y = _).trans (ite_eq_right (by omega) : R.set _ 10 _ y = _)).trans (ite_eq_right (by omega) : R.set _ 9 _ y = _),
      rfl, g, h1, .inl ⟨c, x, rfl, h2⟩⟩
  · exact ⟨fun y hy => ((ite_eq_right (by omega) : R.set _ 10 _ y = _).trans (ite_eq_right (by omega) : R.set _ 9 _ y = _)), rfl, f, hf, .inr ⟨c, rfl⟩⟩

omit hP in
theorem opts {α : Type} (o : Option α) : o = none ∨ ∃ a, o = some a := by cases o <;> simp

theorem tell_succ (O : Owns M U) (ih : IH P U M n) (E : Env M Δ m l) {y : Tree} (hy : T M (l 8) y) (h5 : l 5 = 0) (hs : Uses U suc) :
    wp P n tellP.succ (fun m' l' => Tells U Δ (.app suc y) (l 3) m m' (l' 5)) m l := by
  let J : Loc → Prop := fun l1 => (∀ y < 9, l1 y = l y) ∧ (l 3 ≠ 2 → l1 9 ≤ 2 ^ 32 ∧ ∃ u, T M (l1 10) u ∧ sucs (l1 9) u = .app suc y ∧ 0 < l1 9 ∧ (Uses U u → Uses U (.app suc y)))
  have fin : ∀ l1, J l1 → wp P n (.ite (.not (&3 ≐ #2) ⋏ isOwn 1 false (L .nd &10)) (num &9 ;; say " " ;; 5 ≔ #2) (
      say "( succ " ;; .call 10 .tell [&8, &1, &2, #2] ;; when (&10 ≐ #2) (say ") " ;; 5 ≔ #2))) (fun m' l' => Tells U Δ (.app suc y) (l 3) m m' (l' 5)) m l1 := by
    rintro l1 ⟨g, r⟩
    refine wp_ite (fun c => ?_) fun _ => ?_
    · have c3 : ¬ l1 3 = 2 := c.1
      rw [g 3 (by decide)] at c3
      obtain ⟨h9, u, hu, e, h0, us⟩ := r c3
      have h := own_inv (w := L .nd &10) (E.at hu) hu O E.toStage (c := `Nat.zero) rfl c.2
      cases h.1
      refine wp_seq (wp_num hP E.toStage (by show l1 9 < _; omega) fun m1 v1 A1 => ?_)
      refine wp_seq (wp_say' hP (E.toStage.next A1.toKeeps) fun m2 l2 g2 A2 => wp_set ⟨(A1.trans A2).toKeeps, fun _ =>
        ⟨.nat, nums (l1 9), .nat, by rw [nums_enc]; exact e, us h.2, (A1.trans A2).to ?_, fun f2 => absurd f2 c3⟩⟩)
      show digits (l1 9) ++ _ = _
      obtain ⟨k, hk⟩ : ∃ k, l1 9 = k + 1 := ⟨l1 9 - 1, by omega⟩
      rw [hk]
      simp [nums, Tm.words, nums_numeral, sp_cons, sp_nil, digits]
    · refine wp_seq (wp_say' hP E.toStage fun m2 l2 g2 A2 => ?_)
      have q : ∀ y < 9, l2 y = l y := fun y h1 => (g2 y (by omega)).trans (g y h1)
      have E2 := E.next (l' := l2) A2.toKeeps (q 1 (by decide)) (q 2 (by decide))
      refine wp_seq (Procs.of_eq hP.tell ih (Δ := Δ) (t := y) ⟨E2.toStage, E2.ctx, E2.l1, E2.l2⟩ (by show T M (l2 8) y; rw [q 8 (by decide)]; exact hy) fun m3 r3 T3 => ?_)
      refine wp_when (fun c4 => ?_) fun _ => .fail (A2.toKeeps.trans T3.keeps) ((q 5 (by decide)).trans h5)
      have c4 : r3 = 2 := c4
      obtain ⟨d, s, t3, e3, u3, A3, n3⟩ := T3.says (by rw [c4]; decide)
      cases (c4 ▸ t3).two
      have A3 := A2.trans A3
      refine wp_seq (wp_say' hP (E.toStage.next A3.toKeeps) fun m4 l4 g4 A4 => wp_set ⟨(A3.trans A4).toKeeps, fun _ =>
        ⟨.nat, .succ s, .nat, by rw [← e3]; rfl, uses_pair hs u3, (A3.trans A4).to ?_, fun _ => by rw [Tm.numeral, n3 rfl]; rfl⟩⟩)
      rw [Tm.words, n3 rfl]
      simp [sp_cons, sp_append, sp_nil, word]
      rfl
  refine wp_seq (wp_set (wp_seq (wp_when (fun c => wp_seq (wp_set ?_)) fun c => fin _ ⟨fun y hy => ite_eq_right (by omega), fun h => absurd h c⟩)))
  refine wp_loop (fun m' l1 => m' = m ∧ J l1) ⟨rfl, fun y hy => (ite_eq_right (by omega) : R.set _ 10 _ y = _).trans (ite_eq_right (by omega)), fun _ =>
    ⟨by show 1 ≤ _; decide, y, hy, rfl, by show 0 < 1; decide, uses_pair hs⟩⟩ ?_ fun m' l1 ⟨e, j⟩ _ => e ▸ fin l1 j
  rintro k _ m' l1 ⟨rfl, g, r⟩ ⟨c1, c2⟩
  have c3 : ¬ l 3 = 2 := c
  obtain ⟨-, u, hu, e, h0, us⟩ := r c3
  obtain ⟨f, x, rfl, hf, hx⟩ := app_inv (w := L .nd &10) (E.at hu) hu c1
  have h := own_inv (w := L .nd (fnE (L .nd &10))) (E.at hf) hf O E.toStage (c := `Nat.succ) rfl c2
  cases h.1
  refine wp_seq (wp_need fun c4 => wp_seq (wp_set (wp_set ⟨rfl, fun y hy => (ite_eq_right (by omega) : R.set _ 9 _ y = _).trans ((ite_eq_right (by omega) : R.set _ 10 _ y = _).trans (g y hy)), fun _ => ?_⟩)))
  have c4 : l1 9 < 2 ^ 32 := c4
  have e9 : (l1 9 + 1) % 2 ^ 64 = l1 9 + 1 := by omega
  show (l1 9 + 1) % 2 ^ 64 ≤ _ ∧ ∃ u, T M _ u ∧ sucs ((l1 9 + 1) % 2 ^ 64) u = _ ∧ 0 < (l1 9 + 1) % 2 ^ 64 ∧ _
  rw [e9]
  exact ⟨c4, x, hx, by rw [sucs_succ]; exact e, by omega, fun ux => us (uses_pair h.2 ux)⟩

theorem recursor_ok (O : Owns M U) (ih : IH P U M n) (E : Env M Δ m l) {f y : Tree} (hy : T M (l 8) y) (h5 : l 5 = 0)
    {N A z s : Tree} (hf : f = .app (.app (.app (.const `Nat.rec [.succ .zero]) (.lam N A)) z) s) (hu : U `Nat.rec)
    (hN : T M ((fnE (L .nd (argE (L .nd (fnE &11))))).eval m l) N) (hA : T M ((argE (L .nd (argE (L .nd (fnE &11))))).eval m l) A)
    (hz : T M ((argE &11).eval m l) z) (hs : T M ((argE &7).eval m l) s) :
    wp P n tellP.recursor (fun m' l' => Tells U Δ (.app f y) (l 3) m m' (l' 5)) m l := by
  refine wp_seq (wp_say' hP E.toStage fun m1 l1 g1 A1 => wp_seq (wp_set ?_))
  have q1 : ∀ y < 13, R.set l1 13 ((L .nd (argE (L .nd (fnE &11)))).eval m1 l1) y = l y := fun y hy => (ite_eq_right (by omega) : R.set _ 13 _ y = _).trans (g1 y (by omega))
  have h13 : (L .nd (argE (L .nd (fnE &11)))).eval m1 l1 = (L .nd (argE (L .nd (fnE &11)))).eval m l := by
    have nd := A1.rest .nd (by decide) (by decide) (by decide)
    show rd m1 .nd (rd m1 .nd (l1 11 / 2 ^ 31 % 2 ^ 31) % 2 ^ 31) = _; rw [nd, nd, g1 11 (by decide)]; rfl
  rw [h13] at q1 ⊢
  generalize hl2 : R.set l1 13 _ = l2 at q1 ⊢
  have g13 : l2 13 = (L .nd (argE (L .nd (fnE &11)))).eval m l := by rw [← hl2]; rfl
  rw [show (fnE (L .nd (argE (L .nd (fnE &11))))).eval m l = l2 13 / 2 ^ 31 % 2 ^ 31 by rw [g13]; rfl] at hN
  rw [show (argE (L .nd (argE (L .nd (fnE &11))))).eval m l = l2 13 % 2 ^ 31 by rw [g13]; rfl] at hA
  clear hl2 g13 h13
  have E2 := E.next (l' := l2) A1.toKeeps (q1 1 (by decide)) (q1 2 (by decide))
  refine wp_seq (wp_sub hP.tell ih E2 (t := z) (by show T M (l2 11 % _) z; rw [q1 11 (by decide)]; exact hz) fun m3 r3 T3 => ?_)
  have K3 := A1.toKeeps.trans T3.keeps
  have h5' : l2 5 = 0 := (q1 5 (by decide)).trans h5
  refine wp_when (fun c3 => ?_) fun _ => .fail K3 h5'
  obtain ⟨a, z', t3, ez, uz, A3, -⟩ := T3.says c3
  have A3 := A1.trans A3
  have E3 := E.next (l' := R.set l2 10 r3) K3 (q1 1 (by decide)) (q1 2 (by decide))
  refine wp_seq (wp_sub hP.tell ih E3 (t := s) (by show T M (l2 7 % _) s; rw [q1 7 (by decide)]; exact hs) fun m4 r4 T4 => ?_)
  have K4 := K3.trans T4.keeps
  refine wp_when (fun c4 => ?_) fun _ => .fail K4 h5'
  have c4 : 2 < r4 := c4
  obtain ⟨b, s', t4, es, us, A4, -⟩ := T4.says (by omega)
  have A4 := A3.trans A4
  have t3 := t3.next T4.keeps
  have E4 := E.next (l' := R.set (R.set l2 10 r3) 11 r4) K4 (q1 1 (by decide)) (q1 2 (by decide))
  refine wp_seq (wp_sub hP.tell ih E4 (t := y) (by show T M (l2 8) y; rw [q1 8 (by decide)]; exact hy) fun m5 r5 T5 => ?_)
  have K5 := K4.trans T5.keeps
  refine wp_when (fun c5 => ?_) fun _ => .fail K5 h5'
  have c5 : r5 = 2 := c5
  obtain ⟨d, y', t5, ey, uy, A5, -⟩ := T5.says (by rw [c5]; decide)
  cases (c5 ▸ t5).two
  have A5 := A4.trans A5
  have t3 := t3.next T5.keeps
  have t4 := t4.next T5.keeps
  refine wp_seq (wp_set (wp_when (fun c6 => ?_) fun _ => .fail K5 h5'))
  obtain ⟨c6, c7, c8⟩ := c6
  have c6 : rd m5 .rp r4 % 2 ^ 32 = 2 := c6
  have c7 : 2 < rd m5 .rp r4 / 2 ^ 32 := c7
  have hNat := own_inv (w := L .nd (fnE &13)) (m := m5) (l := l2) (i := 0) (one := false) ((E.toStage.next K5).at hN) hN O (E.toStage.next K5) (c := `Nat) rfl (by exact c8)
  obtain ⟨b1, b2, rfl, t6, t7⟩ := t4.arrow c4
  cases (c6 ▸ t6).two
  obtain ⟨b3, b4, rfl, t8, t9⟩ := t7.arrow c7
  refine wp_seq (wp_set (wp_seq (wp_call fun k hk => ?_)))
  rw [hP.same]
  refine wp_mono (sameP_ok hP (a := b3) (b := a) (by exact t8) (by exact t3)) fun m' l6 ⟨e6, r6⟩ => ?_
  subst e6
  refine wp_seq (wp_call fun k hk => ?_)
  rw [hP.same]
  refine wp_mono (sameP_ok hP (a := b4) (b := a) (by exact t9) (by exact t3)) fun m' l7 ⟨e7, r7⟩ => ?_
  subst e7
  refine wp_seq (wp_call fun k hk => ?_)
  rw [hP.fits]
  refine wp_mono (fitsP_ok hP O (E.toStage.next K5) (t := A) (a := a) (by exact hA) (by exact t3)) fun m' l8 ⟨e8, r8⟩ => ?_
  subst e8
  refine wp_when (fun c9 => ?_) fun _ => .fail K5 h5'
  cases r6 c9.1
  cases r7 c9.2.1
  obtain ⟨rfl, uA⟩ := r8 c9.2.2
  refine wp_seq (wp_say' hP (E.toStage.next K5) fun m6 l9 g9 A6 => wp_set ⟨(A5.trans A6).toKeeps, fun _ =>
    ⟨a, .natRec z' s' y', ?_, ?_, ?_, (A5.trans A6).to ?_, fun _ => rfl⟩⟩)
  · show TyAt m6 (l9 10) a
    rw [g9 10 (by decide)]
    exact t3.next A6.toKeeps
  · rw [hf, hNat.1, ← ez, ← es, ← ey]; rfl
  · rw [hf]
    exact uses_pair (uses_pair (uses_pair (uses_pair (by simpa [Uses, Tree.uses] using hu) (uses_pair hNat.2 uA)) uz) us) uy
  · simp [Tm.words, sp_cons, sp_append, sp_nil, word]

def joint (k : Nat) (a : Ty) : List Char :=
  if k = 0 then "$ ".toList else if k = 1 then a.equals ++ [' '] else ((ops[k - 3]?).getD (.bvar 0, [])).2 ++ [' ']

omit hP in
theorem wp_words : ∀ (L : List (Tree × Word)) (i : Nat) (w : Tree × Word), i ≤ l 9 → L[l 9 - i]? = some w →
    Q m (R.set l 14 (pack (w.2 ++ [' ']))) → wp P n (tellP.words i L) Q m l
  | [], _, _, _, e, _ => by cases e
  | v :: L, i, w, hi, e, h => by
    refine wp_ite (fun c => wp_set ?_) fun c => ?_
    · have c : l 9 = i := c
      rw [c, Nat.sub_self] at e
      cases e; exact h
    · have c : ¬ l 9 = i := c
      refine wp_words L (i + 1) w (by omega) ?_ h
      rw [show l 9 - i = (l 9 - (i + 1)) + 1 by omega] at e
      exact e

omit hP in
theorem TyAt.one_iff {t : Nat} {a : Ty} (h : TyAt m t a) : t = 1 ↔ a = .prop :=
  ⟨fun e => (e ▸ h).one, fun e => by cases h <;> first | rfl | cases e⟩

/-- The program after the operands of `two`. -/
def ends : Stmt := .ite (&9 ≐ #0) (when (#2 ≺ &12) (6 ≔ L .rp &12 ;; .call 14 .same [.low 32 &6, &13] ;; when (&14 ≐ #1) (5 ≔ .shr 32 &6))) (
    .ite (&9 ≐ #1) (.call 14 .same [&12, &13] ;; .call 11 .fits [argE &11, &12] ;; when (&14 ≐ #1 ⋏ &11 ≐ #1) (5 ≔ #1)) (
    when (&12 ≐ &13) (.ite (&9 ≺ #13) (when (&12 ≐ #2) (.ite (&9 ≺ #10) (5 ≔ #2) (5 ≔ #1))) (when (&12 ≐ #1) (5 ≔ #1)))))

theorem two_ok (ih : IH P U M n) (E : Env M Δ m l) {t x y : Tree} (h5 : l 5 = 0)
    (hx : T M (if l 9 = 0 then l 6 else (argE &7).eval m l) x) (hy : T M (l 8) y)
    (hk : l 9 = 0 ∨ l 9 = 1 ∨ ∃ i w, l 9 = i + 3 ∧ ops[i]? = some w)
    (h : ∀ m1 l1 a b (s : Tm Op Δ.types a) (s' : Tm Op Δ.types b), (∀ y < 12, y ≠ 6 → l1 y = l y) → TyAt m1 (l1 12) a → TyAt m1 (l1 13) b →
      s.expand.enc Δ.raw = x → s'.expand.enc Δ.raw = y → Uses U x → Uses U y →
      Adds Δ.length m m1 ("( ".toList.map byte ++ sp (s.words true) ++ (joint (l 9) a).map byte ++ sp (s'.words true) ++ ") ".toList.map byte) →
      wp P n ends (fun m' l' => Tells U Δ t (l 3) m m' (l' 5)) m1 l1) :
    wp P n tellP.two (fun m' l' => Tells U Δ t (l 3) m m' (l' 5)) m l := by
  refine wp_seq (wp_say' hP E.toStage fun m1 l1 g1 A1 => ?_)
  have go : ∀ l2 : Loc, (∀ y < 15, y ≠ 6 → l2 y = l y) → T M (l2 6) x →
      wp P n (tellP.sub 12 &6 ;; tellP.known 12 (tellP.between ;; tellP.sub 13 &8 ;; tellP.known 13 (say ") " ;; ends)))
        (fun m' l' => Tells U Δ t (l 3) m m' (l' 5)) m1 l2 := by
    intro l2 q hx
    have E1 := E.next (l' := l2) A1.toKeeps (q 1 (by decide) (by decide)) (q 2 (by decide) (by decide))
    have h5 := (q 5 (by decide) (by decide)).trans h5
    refine wp_seq (wp_sub hP.tell ih E1 hx fun m2 r2 T2 => ?_)
    refine wp_when (fun c2 => ?_) fun _ => .fail (A1.toKeeps.trans T2.keeps) h5
    obtain ⟨a, s, t2, es, us, A2, -⟩ := T2.says c2
    have A2 := A1.trans A2
    have q2 : ∀ y < 12, y ≠ 6 → R.set l2 12 r2 y = l y := fun y hy h6 => (ite_eq_right (by omega) : R.set _ 12 _ y = _).trans (q y (by omega) h6)
    have rest : wp P n (tellP.put 14) (wp P n (tellP.sub 13 &8 ;; tellP.known 13 (say ") " ;; ends)) (fun m' l' => Tells U Δ t (l 3) m m' (l' 5))) m2
        (R.set (R.set l2 12 r2) 14 (pack (joint (l 9) a))) := by
      have gd : Good (joint (l 9) a) := by
        rcases hk with h | h | ⟨i, w, h, h'⟩
        · rw [joint, ite_eq_left h]; decide
        · rw [joint, h]; cases a <;> first | decide | exact (by decide : Good "= ".toList)
        · rw [joint, h, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, h']; exact ops_good w (List.mem_of_getElem? h')
      refine wp_put hP (E.toStage.next A2.toKeeps) gd rfl fun m3 v3 A3 => ?_
      have k3 := A3.toKeeps
      have A3 := A2.trans A3
      have q3 : ∀ y < 12, y ≠ 6 → R.set (R.set (R.set l2 12 r2) 14 (pack (joint (l 9) a))) 15 v3 y = l y := fun y hy h6 =>
        ((ite_eq_right (by omega) : R.set _ 15 _ y = _).trans (ite_eq_right (by omega) : R.set _ 14 _ y = _)).trans (q2 y hy h6)
      refine wp_seq (wp_sub hP.tell ih (E.next A3.toKeeps (q3 1 (by decide) (by decide)) (q3 2 (by decide) (by decide))) (t := y)
        (by show T M (l2 8) y; rw [q 8 (by decide) (by decide)]; exact hy) fun m4 r4 T4 => ?_)
      refine wp_when (fun c4 => ?_) fun _ => .fail (A3.toKeeps.trans T4.keeps) h5
      obtain ⟨b, s', t4, es', us', A4, -⟩ := T4.says c4
      have A5 := A3.trans A4
      refine wp_seq (wp_say' hP (E.toStage.next A5.toKeeps) fun m5 l5 g5 A6 => ?_)
      have k := T4.keeps.trans A6.toKeeps
      refine h m5 l5 a b s s' (fun y hy h6 => ((g5 y (by omega)).trans (ite_eq_right (by omega) : R.set _ 13 _ y = _)).trans (q3 y hy h6))
        ?_ ?_ es es' us us' (A5.trans A6)
      · rw [g5 12 (by decide)]; exact (t2.next k3).next k
      · rw [g5 13 (by decide)]; exact t4.next A6.toKeeps
    have q9 : R.set l2 12 r2 9 = l 9 := q2 9 (by decide) (by decide)
    refine wp_seq (wp_seq (wp_ite (fun c => wp_set ?_) fun c => wp_ite (fun c1 => wp_ite (fun c2 => wp_set ?_) fun c2 => wp_set ?_) fun c1 => ?_))
    all_goals
      have c : _ := c
    · have c : R.set l2 12 r2 9 = 0 := c
      have e : joint (l 9) a = "$ ".toList := by rw [joint, ← q9, c]; rfl
      rw [e] at rest; exact rest
    · have c1 : R.set l2 12 r2 9 = 1 := c1
      have e : joint (l 9) a = "<-> ".toList := by rw [joint, ← q9, c1, t2.one_iff.mp c2]; rfl
      rw [e] at rest; exact rest
    · have c1 : R.set l2 12 r2 9 = 1 := c1
      have c2 : ¬ a = .prop := fun e => c2 (t2.one_iff.mpr e)
      have e : joint (l 9) a = "= ".toList := by rw [joint, ← q9, c1]; cases a <;> first | rfl | exact absurd rfl c2
      rw [e] at rest; exact rest
    · have c : ¬ R.set l2 12 r2 9 = 0 := c
      have c1 : ¬ R.set l2 12 r2 9 = 1 := c1
      rw [q9] at c c1
      rcases hk with h | h | ⟨i, w, h, h'⟩
      · exact absurd h c
      · exact absurd h c1
      · refine wp_words ops 3 w (by rw [q9]; omega) (by rw [q9, h]; exact h') ?_
        have e : joint (l 9) a = w.2 ++ [' '] := by rw [joint, h, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, h']; rfl
        rw [e] at rest; exact rest
  have g9 := g1 9 (by decide)
  refine wp_seq (wp_when (fun c => wp_set (go _ (fun y _ h6 => (ite_eq_right h6 : R.set _ 6 _ y = _).trans (g1 y (by omega))) ?_)) fun c => go _ (fun y hy _ => g1 y hy) ?_)
  · have c : ¬ l1 9 = 0 := c
    rw [ite_eq_right (g9 ▸ c)] at hx
    show T M (l1 7 % _) x
    rw [g1 7 (by decide)]; exact hx
  · have c : ¬ ¬ l1 9 = 0 := c
    rw [ite_eq_left (g9 ▸ Decidable.not_not.mp c)] at hx
    rw [g1 6 (by decide)]; exact hx

theorem tell_app (O : Owns M U) (ih : IH P U M n) (E : Env M Δ m l) {t : Tree} {e : Nat} (ht : T M e t) (h4 : l 4 = rd M .nd e) (h5 : l 5 = 0)
    (c : (isApp &4).holds m l) : wp P n tellP.app (fun m' l' => Tells U Δ t (l 3) m m' (l' 5)) m l := by
  obtain ⟨f, y, rfl, hf, hy⟩ := app_inv (w := &4) h4 ht c
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set ?_)))))
  generalize hl0 : R.set (R.set (R.set l 6 _) 7 _) 8 _ = l0
  have h6 : l0 6 = (fnE &4).eval m l := by rw [← hl0]; rfl
  have h7 : l0 7 = rd M .nd (l0 6) := by rw [h6, ← hl0]; exact E.at hf
  have h8 : l0 8 = (argE &4).eval m l := by rw [← hl0]; rfl
  have q0 : ∀ y < 6, l0 y = l y := fun y hy => by
    rw [← hl0]; exact ((ite_eq_right (by omega) : R.set _ 8 _ y = _).trans (ite_eq_right (by omega) : R.set _ 7 _ y = _)).trans (ite_eq_right (by omega) : R.set _ 6 _ y = _)
  clear hl0
  rw [← h6] at hf
  rw [← h8] at hy
  have E0 : Env M Δ m l0 := E.next (.refl _ m) (q0 1 (by decide)) (q0 2 (by decide))
  have h5 := (q0 5 (by decide)).trans h5
  rw [← q0 3 (by decide)]
  refine wp_ite (fun c => ?_) fun _ => ?_
  · have h := own_inv (w := &7) h7 hf O E.toStage (c := `Nat.succ) rfl c
    cases h.1
    exact tell_succ hP O ih E0 hy h5 h.2
  refine wp_seq (headP_ok hP O E.toStage hf h7 fun l1 g1 H => ?_)
  have E1 : Env M Δ m l1 := E0.next (.refl _ m) (g1 1 (by decide)) (g1 2 (by decide))
  have h5 := (g1 5 (by decide)).trans h5
  rw [← g1 6 (by decide)] at hf
  rw [← g1 8 (by decide)] at hy
  rw [← g1 3 (by decide)]
  refine wp_ite (fun c => ?_) fun c => wp_ite (fun c1 => ?_) fun c1 => ?_
  · have c : l1 9 = 2 := c
    rcases H with h | ⟨h, -⟩ | ⟨-, N, A, z, s, h1, h2, ⟨h3, h4⟩, h5', h6'⟩ | ⟨i, _, _, _, h, -⟩ | ⟨h, -⟩
    case inr.inr.inl => exact recursor_ok hP O ih E1 hy h5 h1 h2 h3 h4 h5' h6'
    all_goals omega
  · have c1 : l1 9 = 15 := c1
    rcases H with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨i, _, _, _, h, -⟩ | ⟨-, h1, h2⟩
    case inr.inr.inr.inr =>
      refine wp_seq (wp_say' hP E.toStage fun m2 l2 g2 A2 => ?_)
      refine wp_seq (wp_sub hP.tell ih (E1.next (l' := l2) A2.toKeeps (g2 1 (by decide)) (g2 2 (by decide))) (t := y)
        (by show T M (l2 8) y; rw [g2 8 (by decide)]; exact hy) fun m3 r3 T3 => ?_)
      refine wp_when (fun c3 => wp_set ?_) fun _ => .fail (A2.toKeeps.trans T3.keeps) ((g2 5 (by decide)).trans h5)
      have c3 : r3 = 2 := c3
      obtain ⟨d, s, t3, e3, u3, A3, -⟩ := T3.says (by rw [c3]; decide)
      cases (c3 ▸ t3).two
      have A3 := A2.trans A3
      refine ⟨A3.toKeeps, fun _ => ⟨.prop, .un .prime s, .prop, ?_, uses_pair h2 u3, A3.to ?_, fun _ => rfl⟩⟩
      · rw [← e3, ← Option.some.inj h1]
        exact congrArg (Tree.app · _) (Op.core_enc .prime _)
      · simp [Tm.words, Op.word, sp_cons, word]
    all_goals omega
  · have c : ¬ l1 9 = 2 := c
    have c1 : ¬ l1 9 = 15 := c1
    rcases H with h | ⟨h, A, x, rfl, h1, h2, h3⟩ | ⟨h, -⟩ | ⟨i, g, x, hi, h, rfl, h1, h2, h3⟩ | ⟨h, -⟩
    · refine two_ok hP ih E1 h5 (x := f) (by rw [ite_eq_left h]; exact hf) hy (.inl h) fun m2 l2 a b s s' g2 t1 t2 es es' us us' A => ?_
      have h' : l2 9 = 0 := (g2 9 (by decide) (by decide)).trans h
      have h5 := (g2 5 (by decide) (by decide)).trans h5
      refine wp_ite (fun _ => wp_when (fun c => ?_) fun _ => .fail A.toKeeps h5) fun c => absurd h' c
      obtain ⟨a1, a2, rfl, t3, t4⟩ := t1.arrow c
      refine wp_seq (wp_set (wp_seq (wp_call fun k hk => ?_)))
      rw [hP.same]
      refine wp_mono (sameP_ok hP (a := a1) (b := b) (by exact t3) (by exact t2)) fun m' l3 ⟨e3, r3⟩ => ?_
      subst e3
      refine wp_when (fun c => wp_set ⟨A.toKeeps, fun _ => ?_⟩) fun _ => .fail A.toKeeps h5
      cases r3 c
      refine ⟨a2, .app s s', t4, by rw [← es, ← es']; rfl, uses_pair us us', A.to ?_, fun _ => rfl⟩
      rw [h]; simp [Tm.words, sp_cons, sp_append, sp_nil, word, joint]
    · refine two_ok hP ih E1 h5 (x := x) (by rw [ite_eq_right (by omega)]; exact h3) hy (.inr (.inl h)) fun m2 l2 a b s s' g2 t1 t2 es es' us us' A' => ?_
      have h' : l2 9 = 1 := (g2 9 (by decide) (by decide)).trans h
      have h5 := (g2 5 (by decide) (by decide)).trans h5
      refine wp_ite (fun c => absurd (h'.symm.trans c) (by show ¬ 1 = 0; decide)) fun _ => wp_ite (fun _ => ?_) fun c => absurd h' c
      refine wp_seq (wp_call fun k hk => ?_)
      rw [hP.same]
      refine wp_mono (sameP_ok hP (a := a) (b := b) (by exact t1) (by exact t2)) fun m' l3 ⟨e3, r3⟩ => ?_
      subst e3
      refine wp_seq (wp_call fun k hk => ?_)
      rw [hP.fits]
      refine wp_mono (fitsP_ok hP O (E.toStage.next A'.toKeeps) (t := A) (a := a) (by show T M (l2 11 % _) A; rw [g2 11 (by decide) (by decide)]; exact h2) (by exact t1)) fun m' l4 ⟨e4, r4⟩ => ?_
      subst e4
      refine wp_when (fun c => wp_set ⟨A'.toKeeps, fun _ => ?_⟩) fun _ => .fail A'.toKeeps h5
      cases r3 c.1
      obtain ⟨rfl, uA⟩ := r4 c.2
      refine ⟨.prop, .eq s s', .prop, by rw [← es, ← es']; rfl, uses_pair (uses_pair (uses_pair (by simpa [Uses, Tree.uses] using h1) uA) us) us', A'.to ?_, fun _ => rfl⟩
      rw [h]; simp [Tm.words, sp_cons, sp_append, sp_nil, word, joint]
    · exact absurd h c
    · obtain ⟨w, hw⟩ : ∃ w, ops[i]? = some w := by
        rcases opts ops[i]? with e | e
        · rw [List.getElem?_map, e] at h1; cases h1
        · exact e
      have hg : g = w.1 := by rw [List.getElem?_map, hw] at h1; exact (Option.some.inj h1).symm
      obtain ⟨a0, c0, o, ew, ho⟩ := op_at i hi w hw
      refine two_ok hP ih E1 h5 (x := x) (by rw [ite_eq_right (by omega)]; exact h3) hy (.inr (.inr ⟨i, w, h, hw⟩)) fun m2 l2 a b s s' g2 t1 t2 es es' us us' A => ?_
      have h' : l2 9 = i + 3 := (g2 9 (by decide) (by decide)).trans h
      have h5 := (g2 5 (by decide) (by decide)).trans h5
      have good : ∀ r, a = a0 → b = a0 → TyAt m2 r c0 → Tells U Δ (.app (.app g x) y) (l1 3) m m2 r := by
        rintro r rfl rfl tr
        refine ⟨A.toKeeps, fun _ => ⟨c0, .bin o s s', tr, ?_, uses_pair (uses_pair h2 us) us', A.to ?_, fun _ => rfl⟩⟩
        · rw [← es, ← es', hg, ew]
          exact congrArg (fun g => Tree.app (.app g _) _) (Op.core_enc o _)
        · rw [h, joint, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, hw, ew]
          simp [Tm.words, sp_cons, sp_append, sp_nil, word]
      refine wp_ite (fun c => absurd (h'.symm.trans c) (by show ¬ i + 3 = 0; omega)) fun _ => wp_ite (fun c => absurd (h'.symm.trans c) (by show ¬ i + 3 = 1; omega)) fun _ =>
        wp_when (fun c2 => ?_) fun _ => .fail A.toKeeps h5
      have c2 : l2 12 = l2 13 := c2
      have eab := t1.eq (c2 ▸ t2)
      refine wp_ite (fun c3 => wp_when (fun c4 => ?_) fun _ => .fail A.toKeeps h5) fun c3 => wp_when (fun c4 => wp_set ?_) fun _ => .fail A.toKeeps h5
      · have c3 : l2 9 < 13 := c3
        have c4 : l2 12 = 2 := c4
        rw [ite_eq_left (by omega)] at ho
        have ea := (c4 ▸ t1).two
        refine wp_ite (fun c5 => wp_set ?_) fun c5 => wp_set ?_
        · have c5 : l2 9 < 10 := c5
          rw [ite_eq_left (show i < 7 by omega)] at ho
          exact good 2 (ea.trans ho.1.symm) ((eab.symm.trans ea).trans ho.1.symm) (ho.2 ▸ .nat)
        · have c5 : ¬ l2 9 < 10 := c5
          rw [ite_eq_right (show ¬ i < 7 by omega)] at ho
          exact good 1 (ea.trans ho.1.symm) ((eab.symm.trans ea).trans ho.1.symm) (ho.2 ▸ .prop)
      · have c3 : ¬ l2 9 < 13 := c3
        have c4 : l2 12 = 1 := c4
        rw [ite_eq_right (by omega)] at ho
        have ea := (c4 ▸ t1).one
        exact good 1 (ea.trans ho.1.symm) ((eab.symm.trans ea).trans ho.1.symm) (ho.2 ▸ .prop)
    · exact absurd h c1

theorem tellP_ok (O : Owns M U) {t : Tree} (E : Env M Δ m l) (ht : T M (l 0) t) :
    wp P n tellP (fun m' l' => Tells U Δ t (l 3) m m' (l' 0)) m l := by
  induction n using Nat.strongRecOn generalizing m l Δ t with
  | _ n ih =>
  have ih : IH P U M n := fun k hk m l Δ t E ht => ih k hk E ht
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  have e4 : rd m .nd (l 0) = rd M .nd (l 0) := E.at ht
  have E' : Env M Δ m (R.set (R.set l 4 (rd m .nd (l 0))) 5 0) := ⟨E.toStage, E.ctx, E.l1, E.l2⟩
  refine wp_mono (Q' := fun m' l' => Tells U Δ t (l 3) m m' (l' 5)) ?_ fun m' l' h => wp_set h
  refine wp_when (fun _ => wp_ite (fun c => ?_) fun _ => wp_ite (fun c => ?_) fun _ => wp_ite (fun c => ?_) fun _ => ?_) fun _ => .fail (.refl _ m) rfl
  · exact tell_app hP O ih E' ht e4 rfl c
  · exact tell_lam hP O ih E' ht e4 rfl c
  · exact tell_all hP O ih E' ht e4 rfl c
  · exact tell_leaf hP O E' ht e4 rfl

end Soulgem.Report
