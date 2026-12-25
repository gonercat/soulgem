module

public import Soulgem.Checker.Evaluate.SpineOk
public import Soulgem.Checker.Marks.Law
public import Soulgem.Checker.Marks.Prog
public import Soulgem.Checker.Levels.Bridge

@[expose] public section

namespace Soulgem

open Metalean

variable {Φ : Table}

def Tree.tail : Nat → Tree → Option Tree
  | 0, t => some t
  | k + 1, .pi _ b => b.tail k
  | _ + 1, _ => none

theorem tail_dom {k : Nat} : ∀ {A D b : Tree}, A.tail k = some (.pi D b) → DomAt A k D ∧ A.tail (k + 1) = some b := by
  induction k with
  | zero => intro A D b h; cases h; exact ⟨.zero, rfl⟩
  | succ k ih =>
    intro A D b h
    cases A <;> simp only [Tree.tail, reduceCtorEq] at h
    exact ⟨.succ (ih h).1, (ih h).2⟩

theorem tail_before {j k : Nat} (h : k < j) : ∀ {A t : Tree}, A.tail j = some t → ∃ D b, A.tail k = some (.pi D b) := by
  induction k generalizing j with
  | zero =>
    intro A t h'
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    cases A <;> simp only [Tree.tail, reduceCtorEq] at h'
    exact ⟨_, _, rfl⟩
  | succ k ih =>
    intro A t h'
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    cases A <;> simp only [Tree.tail, reduceCtorEq] at h'
    exact ih (by omega) h'

namespace R

variable {nm : Nat → Name} {B : Blocks Φ} {P : Fn → Stmt} {n : Nat} {m : Mem} {G : Ghost} {l : Loc}

def names (nm : Nat → Name) (m : Mem) (o : Nat) : List Name :=
  (List.range (rd m .dw o)).map fun j => nm (rd m .dw (o + (j + 1)))

structure Types (Φ : Table) (nm : Nat → Name) (m : Mem) (G : Ghost) : Prop where
  type : ∀ a c, G.name a = some c → rd m .ci a ≠ 0 → ∃ A,
    Φ.typeOf c = some (names nm m (rd m .cl (rd m .ci a)), A) ∧ G.term (rd m .ct (rd m .ci a)) = some A
  list : ∀ o us, G.list o = some us → us = (List.range (rd m .dw o)).map fun j =>
    (Levels.flev m (rd m .dw (o + (j + 1)))).raw nm
  sort : ∀ t tt, G.term t = some tt → rd m .nd t / 2 ^ 58 = 49 →
    tt = .sort ((Levels.flev m (idxOf (rd m .nd t))).raw nm)
  dom : ∀ t D b, G.term t = some (.pi D b) → rd m .nd t / 2 ^ 62 = 2 ∧ G.term (fnOf (rd m .nd t)) = some D

section
variable (hT : Types Φ nm m G) (hN : ∀ t tt, G.term t = some tt → NodeOk m G t tt)
include hT hN

theorem node_pi' {t : Nat} {tt : Tree} (h : G.term t = some tt) (h' : rd m .nd t / 2 ^ 62 = 2) :
    ∃ D b, tt = .pi D b ∧ G.term (fnOf (rd m .nd t)) = some D ∧ G.term (argOf (rd m .nd t)) = some b := by
  cases hN t tt h with
  | pi _ h2 => exact ⟨_, _, rfl, (hT.dom _ _ _ h).2, h2⟩
  | _ => omega

omit hT in
theorem node_app' {t : Nat} {tt : Tree} (h : G.term t = some tt) (h' : rd m .nd t < 2 ^ 62) :
    ∃ f a, tt = .app f a ∧ G.term (fnOf (rd m .nd t)) = some f := by
  cases hN t tt h with
  | app _ h2 _ => exact ⟨_, _, rfl, h2⟩
  | _ => omega

def Before (A : Tree) (j r k : Nat) : Prop := ∃ S, r < j ∧ DomAt A (j - 1 - r) S ∧ Ends .zero k S

def Ending (nm : Nat → Name) (z k : Nat) (T : Tree) : Prop :=
  Ends .zero k T ∨ ∃ p, z = p + 2 ^ 31 ∧ p < 2 ^ 31 ∧ Ends (.param (nm p)) k T

theorem head_ok {A f : Tree} {Q : Mem → Loc → Prop} (hA : G.term (l 2) = some A) (hj : l 5 < 48) {R : Tree}
    (hR : A.tail (l 5) = some R) (hd : l 8 ≤ 1024) (hf : G.term (l 6) = some f)
    (hQ : ∀ l', (∀ y, y < 9 → l' y = l y) → (l' 10 ≠ 0 → ∃ T, G.term (l' 9) = some T ∧
      ∀ as : List Tree, Ending nm (l' 13) as.length T → PropForm Φ (Before A (l 5)) (l 8) (f.apps as)) → Q m l') :
    wp P (fun _ => True) n headP Q m l := by
  have keep : ∀ {l' : Loc} {y x v : Nat}, y < 9 → 9 ≤ x → l' y = l y → set l' x v y = l y := fun h1 h2 h3 => by
    rw [set, ite_eq_right (by omega), h3]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_ite (fun h => ?_) fun _ => wp_when (fun h => ?_) fun _ => ?_))))))
  · have h1 := hN _ _ hf
    evloc at h
    cases h1 with
    | @const c us _ h2 h3 =>
      refine wp_seq (wp_set (wp_seq (wp_set (wp_when (fun h4 => wp_set ?_) fun _ => ?_))))
      · refine hQ _ (fun y h => keep h (by decide) (keep h (by decide) (keep h (by decide) (keep h (by decide)
          (keep h (by decide) (keep h (by decide) rfl)))))) fun h0 => ?_
        evloc [idxE, listE] at h4 h0 ⊢
        obtain ⟨T, h5, h6⟩ := hT.type _ _ h2 h0
        refine ⟨T, h6, fun as h7 => h7.elim (.const h5) fun ⟨p, h8, h9, h10⟩ => ?_⟩
        obtain ⟨h11, h12, h13⟩ := h4
        have hl := hT.list _ _ h3
        rw [h12] at hl
        have h14 : rd m .nd (l 6) % 2 ^ 27 + 1 < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt h14] at h13
        have hp := rd_lt m .dw ((rd m .cl (rd m .ci (rd m .nd (l 6) / 2 ^ 27 % 2 ^ 31)) + 1) % 2 ^ 64)
        have hc := rd_lt m .cl (rd m .ci (rd m .nd (l 6) / 2 ^ 27 % 2 ^ 31))
        simp only [Col.size] at hp hc
        rw [Nat.mod_eq_of_lt (show rd m .cl _ + 1 < 2 ^ 64 by omega)] at h8 hp
        rw [Nat.mod_eq_of_lt (by omega)] at h8
        have hz : us = [.zero] := by
          rw [hl]; simp only [List.range_one, List.map_cons, List.map_nil, Nat.zero_add, h13]
          rw [Levels.flev, Levels.tr_zero]; rfl
        rw [hz]
        refine .at (u := nm p) ?_ h10
        rw [h5, names, idxOf, h11, show p = rd m .dw (rd m .cl (rd m .ci (rd m .nd (l 6) / 2 ^ 27 % 2 ^ 31)) + 1) by omega]
        rfl
      · refine hQ _ (fun y h => keep h (by decide) (keep h (by decide) (keep h (by decide) (keep h (by decide)
          (keep h (by decide) rfl))))) fun h0 => ?_
        evloc [idxE] at h0 ⊢
        obtain ⟨T, h5, h6⟩ := hT.type _ _ h2 h0
        exact ⟨T, h6, fun as h7 => h7.elim (.const h5) fun ⟨p, h8, _⟩ => absurd h8 (by omega)⟩
    | _ => omega
  · obtain ⟨h1, h2, h3⟩ := h
    evloc [idxE] at h1 h2 h3
    rw [Nat.mod_eq_of_lt (by omega : l 8 + l 5 < 2 ^ 64)] at h3
    have ht := hN _ _ hf
    have hf' : f = .bvar (idxOf (rd m .nd (l 6))) := by
      cases ht with
      | bvar => rfl
      | _ => omega
    change ¬ idxOf (rd m .nd (l 6)) < l 8 at h2
    change idxOf (rd m .nd (l 6)) < l 8 + l 5 at h3
    generalize ei : idxOf (rd m .nd (l 6)) = i at *
    refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧ (∀ y, y < 9 → l' y = l y) ∧ l' 13 = 0 ∧
      l' 11 ≤ l 5 - 1 - (i - l 8) ∧ ∃ R, G.term (l' 9) = some R ∧ A.tail (l 5 - 1 - (i - l 8) - l' 11) = some R)
      ⟨rfl, fun y h => keep h (by decide) (keep h (by decide) (keep h (by decide) (keep h (by decide) (keep h (by decide)
        (keep h (by decide) rfl))))), rfl, ?_⟩ ?_ ?_)))))))
    · evloc
      have e12 : ∀ l' : Loc, l' 12 = rd m .nd (l 6) → (idxE &12).eval m l' = i := fun l' h => by
        rw [← ei]; evloc [idxE, h]; rfl
      rw [e12 _ rfl]
      rw [Nat.mod_eq_of_lt (by omega : l 8 + l 5 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64), sub_eval (by omega) (by omega)]
      exact ⟨by omega, A, hA, by rw [show l 5 - 1 - (i - l 8) - (l 8 + l 5 - (i + 1)) = 0 by omega]; rfl⟩
    · rintro _ _ m l₁ ⟨rfl, e, e13, h4, R', h5, h6⟩ h7
      evloc at h7
      refine wp_seq (wp_set (wp_set ⟨rfl, fun y h => keep h (by decide) (keep h (by decide) (e y h)), e13, ?_⟩))
      evloc [argE]
      obtain ⟨D, b, h8⟩ := tail_before (k := l 5 - 1 - (i - l 8) - l₁ 11) (by omega) hR
      cases h6.symm.trans h8
      rw [sub_eval (by omega) (by omega)]
      refine ⟨by omega, b, ?_, ?_⟩
      · obtain ⟨_, _, e, _, h⟩ := node_pi' hT hN h5 (hT.dom _ _ _ h5).1
        cases e; exact h
      · rw [show l 5 - 1 - (i - l 8) - (l₁ 11 - 1) = l 5 - 1 - (i - l 8) - l₁ 11 + 1 by omega]
        exact (tail_dom h8).2
    · rintro m l₁ ⟨rfl, e, e13, h4, R', h5, h6⟩ h7
      evloc [Decidable.not_not] at h7
      rw [h7, Nat.sub_zero] at h6
      obtain ⟨D, b, h8⟩ := tail_before (k := l 5 - 1 - (i - l 8)) (by omega) hR
      cases h6.symm.trans h8
      refine wp_set (hQ _ (fun y h => keep h (by decide) (e y h)) fun _ => ⟨D, ?_, fun as h9 => ?_⟩)
      · evloc [fnE]; exact (hT.dom _ _ _ h5).2
      · rw [hf', show i = l 8 + (i - l 8) by omega]
        refine h9.elim (fun h9 => .var ⟨D, by omega, (tail_dom h8).1, h9⟩) fun ⟨p, h10, _⟩ => absurd h10 ?_
        simp only [set, Nat.reduceEqDiff, ite_false, e13]; omega
  · refine hQ _ (fun y h => keep h (by decide) (keep h (by decide) (keep h (by decide) rfl))) fun h => absurd ?_ h
    evloc

theorem dom_ok {A D : Tree} {Q : Mem → Loc → Prop} (hA : G.term (l 2) = some A) (hj : l 5 < 48) {R : Tree}
    (hR : A.tail (l 5) = some R) (hD : G.term (l 6) = some D)
    (hQ : ∀ l', (∀ y, y < 6 → l' y = l y) → (l' 10 ≠ 0 → PropForm Φ (Before A (l 5)) 0 D) → Q m l') :
    wp P (fun _ => True) n domP Q m l := by
  have keep : ∀ {l' : Loc} {y x v : Nat}, y < 6 → 6 ≤ x → l' y = l y → set l' x v y = l y := fun h1 h2 h3 => by
    rw [set, ite_eq_right (by omega), h3]
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_loop (fun m' l' => m' = m ∧ (∀ y, y < 6 → l' y = l y) ∧ l' 7 = 0 ∧
    l' 8 ≤ 1024 ∧ ∃ t, G.term (l' 6) = some t ∧ (PropForm Φ (Before A (l 5)) (l' 8) t → PropForm Φ (Before A (l 5)) 0 D))
    ⟨rfl, fun y h => keep h (by decide) (keep h (by decide) rfl), rfl, Nat.zero_le _, D, hD, id⟩ ?_ ?_)))))
  · rintro _ _ m l₁ ⟨rfl, e, e7, h8, t, ht, h⟩ ⟨h1, h2⟩
    evloc at h1 h2
    obtain ⟨X, b, rfl, _, hb⟩ := node_pi' hT hN ht h1
    refine wp_seq (wp_set (wp_set ⟨rfl, fun y h => keep h (by decide) (keep h (by decide) (e y h)), e7, ?_⟩))
    evloc [argE]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨h2, b, hb, fun h' => h (.pi h')⟩
  rintro m l₁ ⟨rfl, e, e7, h8, t, ht, h⟩ -
  refine wp_seq (wp_loop (fun m' l' => m' = m ∧ (∀ y, y < 6 → l' y = l y) ∧ l' 7 ≤ 1024 ∧
    l' 8 ≤ 1024 ∧ ∃ f as, G.term (l' 6) = some f ∧ as.length = l' 7 ∧
      (PropForm Φ (Before A (l 5)) (l' 8) (f.apps as) → PropForm Φ (Before A (l 5)) 0 D))
    ⟨rfl, e, by omega, h8, t, [], ht, e7.symm, h⟩ ?_ ?_)
  · rintro _ _ m l₂ ⟨rfl, e, e7, h8, f, as, ht, hl, h⟩ ⟨h1, h2⟩
    evloc at h1 h2
    obtain ⟨f, a, rfl, hf⟩ := node_app' hN ht h1
    refine wp_seq (wp_set (wp_set ⟨rfl, fun y h => keep h (by decide) (keep h (by decide) (e y h)), ?_⟩))
    evloc [fnE]
    rw [Nat.mod_eq_of_lt (by omega : l₂ 7 + 1 < 2 ^ 64)]
    exact ⟨h2, h8, f, a :: as, hf, by simp [hl], h⟩
  rintro m l₂ ⟨rfl, e, e7, h8, f, as, hf, hl, h⟩ -
  rw [← e 2 (by decide)] at hA
  rw [← e 5 (by decide)] at hj hR h
  refine wp_seq (head_ok hT hN hA hj hR h8 hf fun l₃ e₃ h3 => ?_)
  have e' : ∀ y, y < 6 → l₃ y = l y := fun y hy => (e₃ y (by omega)).trans (e y hy)
  have hl : as.length = l₃ 7 := hl.trans (e₃ 7 (by decide)).symm
  have l7 : l₃ 7 ≤ 1024 := by rw [e₃ 7 (by decide)]; exact e7
  rw [← e 5 (by decide)] at hQ
  refine wp_seq (wp_loop (fun m' l' => m' = m ∧ (∀ y, y < 6 → l' y = l y) ∧ l' 7 ≤ 1024 ∧
    (l' 10 ≠ 0 → ∃ T, G.term (l' 9) = some T ∧ (Ending nm (l' 13) (l' 7) T → PropForm Φ (Before A (l₂ 5)) 0 D)))
    ⟨rfl, e', l7, fun h0 => ?_⟩ ?_ ?_)
  · obtain ⟨T, h4, h5⟩ := h3 h0
    exact ⟨T, h4, fun h6 => h (h5 as (hl ▸ h6))⟩
  · rintro _ _ m l₄ ⟨rfl, e, h7, h⟩ h1
    evloc [piC] at h1
    refine wp_seq (wp_set (wp_set ⟨rfl, fun y h => keep h (by decide) (keep h (by decide) (e y h)), ?_⟩))
    evloc [argE]
    rw [sub_eval (by omega) (by omega)]
    refine ⟨by omega, fun h0 => ?_⟩
    obtain ⟨T, h3, h4⟩ := h h0
    obtain ⟨X, b, rfl, _, hb⟩ := node_pi' hT hN h3 h1.2
    exact ⟨b, hb, fun h5 => h4 (by rw [show l₄ 7 = l₄ 7 - 1 + 1 by omega]; exact h5.imp .pi fun ⟨p, a, b, c⟩ => ⟨p, a, b, .pi c⟩)⟩
  rintro m l₄ ⟨rfl, e, _, h⟩ -
  refine wp_seq (wp_set (wp_when (fun _ => wp_set (hQ _ (fun y h => keep h (by decide) (keep h (by decide) (e y h)))
    fun h0 => absurd rfl h0)) fun h2 => hQ _ (fun y h => keep h (by decide) (e y h)) fun h0 => ?_))
  obtain ⟨h1, h2, h3⟩ := Decidable.not_not.mp h2
  obtain ⟨T, h4, h5⟩ := h h0
  evloc at h1
  rw [h1] at h5
  evloc [idxE] at h2 h3
  have h6 := hT.sort _ _ h4 h2
  refine h5 ?_
  rw [h6]
  change idxOf (rd m .nd (l₄ 9)) = 0 ∨ _ ∧ rd m .rl (idxOf (rd m .nd (l₄ 9))) / 2 ^ 31 = l₄ 13 at h3
  generalize idxOf (rd m .nd (l₄ 9)) = i at h3 ⊢
  by_cases hi : i = 0
  · rw [hi, Levels.flev, Levels.tr_zero]; exact .inl .sort
  · obtain ⟨h7, h8⟩ := h3.resolve_left hi
    refine .inr ⟨l₄ 13 - 2 ^ 31, by omega, by omega, ?_⟩
    rw [Levels.flev, Levels.tr_eq _ hi]
    have h9 : Levels.kd (rd m .rl i) = 1 := by unfold Levels.kd; omega
    have h10 : Levels.fa (rd m .rl i) = l₄ 13 - 2 ^ 31 := by unfold Levels.fa; omega
    simp only [Levels.mkNode, h9, h10]
    exact .sort

end

variable [Tabs B]

theorem pr_step (hI : Inv m G B) {r v : Nat} (h0 : rd m .pr r = 0) (hv : v < 2 ^ 64)
    (hm : ∀ a c, G.name a = some c → rd m .ci a = r → ∀ j < 48, v.testBit j → ∀ (w : World B) vs us,
      w.Good ((Tree.const c vs).apps us) → ∀ h : j < us.length, w.IsProof us[j]) (hr : r < 2 ^ 32) (F : Nat) :
    Step m G B (wr m .pr r v) G F := by
  have q : ∀ c, c ≠ .pr → ∀ i, rd (wr m .pr r v) c i = rd m c i := fun c h i => rd_wr_col h _ _ _ _
  have p : ∀ i < 2 ^ 32, i ≠ r → rd (wr m .pr r v) .pr i = rd m .pr i := fun i hi h =>
    rd_wr_ne _ _ _ (by rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hr])
  have p' : rd (wr m .pr r v) .pr r = v := by rw [rd_wr_same]; exact Nat.mod_eq_of_lt hv
  have K : Grow m G (wr m .pr r v) G := {
    ghost := .refl G
    nv := Nat.le_of_eq (q .gl (by decide) 0).symm
    nav := Nat.le_of_eq (q .gl (by decide) 1).symm
    val := fun _ c hc => q c (by rintro rfl; simp at hc) _
    arg := fun _ => q _ (by decide) _
    fixed := fun c hc => q c (by rintro rfl; simp at hc)
    marks := fun {i} h => rd_wr_ne _ _ _ fun h' => h (by
      rw [rd, h', ← rd, h0]) }
  have g := q .gl (by decide)
  have hs : ser (wr m .pr r v) = ser m := g 2
  have is : ∀ w, Is (wr m .pr r v) w → Is m w := fun _ hw => ⟨hw.1, by have := hw.2; rwa [R.nv, g 0] at this⟩
  refine {
    inv := hI.next K ⟨rfl, rfl, rfl, rfl, rfl⟩ (g 4) ⟨fun c hc => q c (by rintro rfl; exact hc (by decide)), fun i _ _ => g i,
      fun c hc w hw => .inl ⟨is _ hw, q c (by rintro rfl; simp at hc) w⟩⟩ ⟨Nat.le_of_eq hs.symm, fun _ _ => .inl⟩ <|
      hI.step' K ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ => .inl)
        (fun w hw => (hI.digs w (is _ hw)).keep (is _ hw) K (fun _ => id) (q _ (by decide) w) fun i _ _ => q _ (by decide) i) (fun a c ha h j hj => ?_) (q _ (by decide) 0)
        (fun w hw => .inl (is _ hw)) (fun _ _ => .inl) ⟨Nat.le_of_eq hs.symm, hs ▸ hI.ser⟩ (g 4) (fun i _ _ => g i)
        (fun i => .inl fun c hc => q c (by rintro rfl; simp at hc) i)
        (fun w hw => .inl ⟨is _ hw, q _ (by decide) w⟩)
        (fun i => .inl fun c hc => q c (by rintro rfl; simp at hc) i) (.inl fun c hc => q c (by rintro rfl; simp at hc))
        (by rw [R.nav, g 1]; exact hI.nav)
        (by rw [show R.nv (wr m .pr r v) = R.nv m from g 0, g 5]; exact hI.nv) (by rw [R.vsp, g 3]; exact hI.vsp)
    grow := K
    cx := fun i _ => q _ (by decide) i
    st := fun i _ => q _ (by decide) i
    vsp := g 3
    epoch := g 4 }
  rw [marked, q .ci (by decide)] at hj
  by_cases e : rd m .ci a = r
  · rw [e, p'] at hj; exact hm a c ha e j hj.1 hj.2
  · have := p _ (rd_lt m .ci a) e
    rw [q .ci (by decide), this] at h
    rw [this] at hj
    exact hI.proofs a c ha h j hj

theorem marks_ok (law : ConstOnly B) (hT : ∀ m G, Inv m G B → Types Φ nm m G) (hP : P .marks = marksP) :
    MarksSpec B P n := by
  intro m G a hI ha
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ha
  have T := hT m G hI
  have hN : ∀ t tt, G.term t = some tt → NodeOk m G t tt := fun t tt h => (hI.terms t tt h).node
  unfold Runs; rw [hP]
  refine wp_seq (wp_set (wp_when (fun h0 => wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))) fun h0 =>
    ⟨G, fun F => .refl hI F, h0⟩))
  evloc at h0
  have fin : ∀ l' : Loc, l' 1 = rd m .ci a → l' 3 < 2 ^ 48 → (∀ j < 48, (l' 3).testBit j → rd m .ci a ≠ 0 ∧
      ∀ A, G.term (rd m .ct (rd m .ci a)) = some A → ProofAt Φ A j) →
      wp P (fun _ => True) n (.store .pr &1 (&3 ⊞ #(2 ^ 59))) (fun m' _ => ∃ G', (∀ F, Step m G B m' G' F) ∧
        rd m' .pr (rd m' .ci a) ≠ 0) m l' := by
    intro l' h1 h3 h4
    refine wp_store ⟨G, ?_⟩
    evloc [h1]
    rw [Nat.mod_eq_of_lt (by omega : l' 3 + 2 ^ 59 < 2 ^ 64)]
    have hr : rd m .ci a < 2 ^ 32 := rd_lt m .ci a
    refine ⟨fun F => pr_step hI h0 (by omega) (fun b d hb e j hj h5 w vs us hw h6 => ?_) hr F, ?_⟩
    · obtain ⟨h7, h8⟩ := h4 j hj (by
        rw [add_bit (by omega)] at h5; exact h5.resolve_right (by omega))
      obtain ⟨A, h9, h10⟩ := T.type b d hb (by rw [e]; exact h7)
      exact (h8 A (e ▸ h10)).isProof law h9 w vs us hw h6
    · rw [rd_wr_col (c' := .ci) (by decide), rd_wr_same, Nat.mod_eq_of_lt (show _ < Col.size .pr from by simp only [Col.size]; omega)]
      omega
  refine wp_when (fun ⟨h1, _⟩ => ?_) fun _ => fin _ rfl (Nat.two_pow_pos _) fun j _ h => by simp [set, args] at h
  evloc at h1
  obtain ⟨A, _, hA⟩ := T.type a c hc h1
  refine wp_loop (fun m' l' => m' = m ∧ l' 1 = rd m .ci a ∧ l' 2 = rd m .ct (rd m .ci a) ∧ l' 5 ≤ 48 ∧ l' 3 < 2 ^ l' 5 ∧
    (∀ j, (l' 3).testBit j → ProofAt Φ A j) ∧ ∃ R, G.term (l' 4) = some R ∧ A.tail (l' 5) = some R)
    ⟨rfl, rfl, rfl, Nat.zero_le _, Nat.one_pos, fun j h => by simp [set, args] at h, A, hA, rfl⟩ ?_ ?_
  · rintro _ _ m l₁ ⟨rfl, e1, e2, h5, h3, hb, R, hR, hR'⟩ ⟨h6, h7⟩
    evloc [piC] at h6 h7
    obtain ⟨D, b, rfl, hD, hb'⟩ := node_pi' T hN hR h6
    refine wp_seq (wp_set (wp_seq (dom_ok T hN (A := A) (D := D) (by rw [set, ite_eq_right (by decide), e2]; exact hA) h7 hR' hD fun l₂ e h8 => ?_)))
    have e : ∀ y, y < 6 → l₂ y = l₁ y := fun y hy => (e y hy).trans (by rw [set, ite_eq_right (by omega)])
    have hlt : 2 ^ l₁ 5 ≤ 2 ^ 47 := Nat.pow_le_pow_right (by decide) (by omega)
    have done : ∀ (k : Nat) (l₃ : Loc), (∀ y, y < 6 → y ≠ 3 → l₃ y = l₁ y) → l₃ 3 < 2 ^ (l₁ 5 + 1) →
        (∀ j, (l₃ 3).testBit j → ProofAt Φ A j) → wp P (fun _ => True) k (4 ≔ argE (L .nd &4) ;; 5 ≔ &5 ⊞ #1)
        (fun m' l' => m' = m ∧ l' 1 = rd m .ci a ∧ l' 2 = rd m .ct (rd m .ci a) ∧ l' 5 ≤ 48 ∧ l' 3 < 2 ^ l' 5 ∧
          (∀ j, (l' 3).testBit j → ProofAt Φ A j) ∧ ∃ R, G.term (l' 4) = some R ∧ A.tail (l' 5) = some R) m l₃ := by
      intro k l₃ e h9 h10
      refine wp_seq (wp_set (wp_set ⟨rfl, ?_⟩))
      evloc [argE, e 1, e 2, e 4, e 5, ne_eq, not_false_iff, Nat.reduceLT]
      rw [Nat.mod_eq_of_lt (by omega : l₁ 5 + 1 < 2 ^ 64)]
      exact ⟨e1, e2, h7, h9, h10, b, hb', (tail_dom hR').2⟩
    refine wp_seq (wp_when (fun h9 => wp_set (done _ _ (fun y h h' => ?_) ?_ fun j hj => ?_)) fun _ =>
      done _ _ (fun y h _ => e y h) ?_ fun j hj => hb j (e 3 (by decide) ▸ hj))
    · rw [set, ite_eq_right h', e y h]
    · evloc [e 3, e 5, Nat.reduceLT, Nat.one_mul]
      rw [Nat.mod_eq_of_lt (by omega : l₁ 5 < 64), Nat.mod_eq_of_lt (by omega : 2 ^ l₁ 5 < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
        Nat.pow_succ]
      omega
    · evloc [e 3, e 5, Nat.reduceLT, Nat.one_mul] at hj
      rw [Nat.mod_eq_of_lt (by omega : l₁ 5 < 64), Nat.mod_eq_of_lt (by omega : 2 ^ l₁ 5 < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
        add_bit h3] at hj
      rcases hj with hj | rfl
      · exact hb j hj
      · exact ⟨D, (tail_dom hR').1, h8 h9⟩
    · rw [e 3 (by decide), Nat.pow_succ]; omega
  · rintro m l₁ ⟨rfl, e1, _, h5, h3, hb, _⟩ -
    exact fin l₁ e1 (Nat.lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) h5)) fun j _ h => ⟨h1, fun A' h' => by
      cases hA.symm.trans h'; exact hb j h⟩

end R

end Soulgem
