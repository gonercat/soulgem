module

public import Soulgem.Checker.Gate.Loop
/-! Tests of a tree of words. A test looks at one word, the local 0; it can go on to another word. Its program
keeps the words on the way in the locals from 131 on, so an address is written once, and leaves the answer in
local 130. -/

@[expose] public section

namespace Soulgem.GateW

open RO

inductive Tst
  | no
  | chk (c : Cnd)
  | and (a b : Tst)
  | at (e : Exp) (t : Tst)
  | ite (c : Cnd) (a b : Tst)

def yesC : Cnd := .eq (.lit 0) (.lit 0)

def Tst.yes : Tst := .chk yesC

def Tst.on (c : Cnd) (t : Tst) : Tst := .ite c t .no

section
variable (m : Mem) (z : Scr)

def Tst.holds : Tst → Loc → Prop
  | .no, _ => False
  | .chk c, l => c.holds m z l
  | .and a b, l => a.holds l ∧ b.holds l
  | .at e t, l => t.holds (updL l 0 (e.eval m z l))
  | .ite c a b, l => (c.holds m z l → a.holds l) ∧ (¬ c.holds m z l → b.holds l)

end

def _root_.Soulgem.RO.Exp.shift (d : Nat) : Exp → Exp
  | .lit w => .lit w
  | .var x => if x = 0 then .var d else if x < 130 then .var x else .lit 0
  | .load c i => .load c (i.shift d)
  | .peek a i => .peek a (i.shift d)
  | .add a b => .add (a.shift d) (b.shift d)
  | .sub a b => .sub (a.shift d) (b.shift d)
  | .and a b => .and (a.shift d) (b.shift d)
  | .mul a b => .mul (a.shift d) (b.shift d)

def _root_.Soulgem.RO.Cnd.shift (d : Nat) : Cnd → Cnd
  | .eq a b => .eq (a.shift d) (b.shift d)
  | .lt a b => .lt (a.shift d) (b.shift d)
  | .and a b => .and (a.shift d) (b.shift d)
  | .or a b => .or (a.shift d) (b.shift d)
  | .not a => .not (a.shift d)

def Tst.code : Tst → Nat → Stmt
  | .no, _ => .set 130 (.lit 0)
  | .chk c, d => .ite (c.shift d) .skip (.set 130 (.lit 0))
  | .and a b, d => a.code d ;; b.code d
  | .at e t, d => .set (d + 1) (e.shift d) ;; t.code (d + 1)
  | .ite c a b, d => .ite (c.shift d) (a.code d) (b.code d)

def test (e : Exp) (t : Tst) : Stmt := .set 130 (.lit 1) ;; .set 131 e ;; t.code 131

def seen (l : Loc) (w : Word) : Loc := fun x => if x = 0 then w else if x < 130 then l x else 0

section
variable {m : Mem} {z : Scr} {l : Loc}

theorem Exp.shift_eval (e : Exp) (d : Nat) : (e.shift d).eval m z l = e.eval m z (seen l (l d)) := by
  induction e <;> simp_all [Exp.shift, Exp.eval]
  next x => simp only [seen]; repeat' split
            all_goals simp_all [Exp.eval]

theorem Cnd.shift_holds (c : Cnd) (d : Nat) : (c.shift d).holds m z l ↔ c.holds m z (seen l (l d)) := by
  induction c <;> simp_all [Cnd.shift, Cnd.holds, Exp.shift_eval]

theorem Tst.code_ok (t : Tst) {d : Nat} (hd : 130 < d) {l : Loc} :
    (t.code d).wp T (fun m' z' l' => m' = m ∧ z' = z ∧ (∀ x ≤ d, x ≠ 130 → l' x = l x) ∧
      (l' 130 = 1 ↔ l 130 = 1 ∧ t.holds m z (seen l (l d)))) m z l := by
  induction t generalizing d l with
  | no => simp [Tst.code, wp_set, updL, Exp.eval, Tst.holds]; intro x _ h h'; exact absurd h' h
  | chk c =>
    simp only [Tst.code, wp_ite, wp_skip, wp_set, Cnd.shift_holds, Tst.holds]
    refine ⟨fun h => ⟨by trivial, by trivial, fun _ _ _ => by trivial, by simp [h]⟩,
      fun h => ⟨by trivial, by trivial, fun x _ hx => ?_, ?_⟩⟩
    · simp [updL, hx]
    · simp [updL, Exp.eval, h]
  | and a b iha ihb =>
    simp only [Tst.code, wp_seq, Tst.holds]
    refine wp_mono (fun m1 z1 l1 ⟨e1, e2, h1, h2⟩ => ?_) (iha hd)
    subst e1 e2
    have same : seen l1 (l1 d) = seen l (l d) := by
      funext x
      simp only [seen, h1 d (Nat.le_refl _) (by omega)]
      split; · rfl
      split; · exact h1 x (by omega) (by omega)
      rfl
    refine wp_mono (fun m2 z2 l2 ⟨e1, e2, h3, h4⟩ => ?_) (ihb hd)
    rw [same, h2, and_assoc] at h4
    exact ⟨e1, e2, fun x hx hx' => (h3 x hx hx').trans (h1 x hx hx'), h4⟩
  | «at» e t ih =>
    simp only [Tst.code, wp_seq, wp_set, Tst.holds, Exp.shift_eval]
    have same : seen (updL l (d + 1) (e.eval m z (seen l (l d)))) (updL l (d + 1) (e.eval m z (seen l (l d))) (d + 1)) =
        updL (seen l (l d)) 0 (e.eval m z (seen l (l d))) := by
      funext x
      simp only [seen, updL, ite_true]
      repeat' split
      all_goals first | rfl | omega
    refine wp_mono (fun m1 z1 l1 ⟨e1, e2, h1, h2⟩ => ?_) (ih (d := d + 1) (by omega) (l := updL l (d + 1) _))
    have e130 : ∀ w, updL l (d + 1) w 130 = l 130 := fun w => by simp only [updL]; rw [if_neg (by omega)]
    rw [same, e130] at h2
    refine ⟨e1, e2, fun x hx hx' => ?_, h2⟩
    rw [h1 x (by omega) hx']; simp [updL]; omega
  | ite c a b iha ihb =>
    simp only [Tst.code, wp_ite, Cnd.shift_holds, Tst.holds]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [h] using iha hd
    · simpa [h] using ihb hd

theorem test_ok {e : Exp} {t : Tst} : (test e t).wp T (fun m' z' l' => m' = m ∧ z' = z ∧ (∀ x < 130, l' x = l x) ∧
    (l' 130 = 1 ↔ t.holds m z (updL (seen l 0) 0 (e.eval m z (updL l 130 1))))) m z l := by
  simp only [test, wp_seq, wp_set, Exp.eval]
  have same : seen (updL (updL l 130 1) 131 (e.eval m z (updL l 130 1)))
      (updL (updL l 130 1) 131 (e.eval m z (updL l 130 1)) 131) = updL (seen l 0) 0 (e.eval m z (updL l 130 1)) := by
    funext x
    simp only [seen, updL, ite_true]
    repeat' split
    all_goals first | rfl | omega
  refine wp_mono (fun m1 z1 l1 ⟨e1, e2, h1, h2⟩ => ⟨e1, e2, fun x hx => ?_, h2.trans (by rw [same]; simp [updL])⟩)
    (Tst.code_ok t (by omega))
  rw [h1 x (by omega) (by omega)]
  simp only [updL]
  rw [if_neg (by omega), if_neg (by omega)]

theorem yes_holds : Tst.yes.holds m z l := by simp [Tst.yes, yesC, Tst.holds, Cnd.holds]

theorem on_holds {c : Cnd} {t : Tst} : (Tst.on c t).holds m z l ↔ c.holds m z l ∧ t.holds m z l := by
  by_cases h : c.holds m z l <;> simp [Tst.on, Tst.holds, h]

theorem updL_updL {x : Nat} {a b : Word} : updL (updL l x a) x b = updL l x b := by
  funext y; simp only [updL]; split <;> rfl

def Kept119 (x : Nat) (l l' : Loc) : Prop := ∀ y < 119, y ≠ x → l' y = l y

theorem wp_forAll119 {x : Nat} {n : Exp} {s : Stmt} (P : Word → Prop) (hx : x < 119)
    (hn : ∀ l', Kept119 x l l' → n.eval m z l' = n.eval m z l)
    (hs : ∀ l', Kept119 x l l' → l' x < n.eval m z l →
      s.wp T (fun m' z' l'' => m' = m ∧ z' = z ∧ Kept119 x l l'' ∧ P (l' x) ∧ l'' x = l' x) m z l') :
    (forAll x n s).wp T (fun m' z' l' => m' = m ∧ z' = z ∧ Kept119 x l l' ∧ ∀ i < n.eval m z l, P i) m z l := by
  have up {l' : Loc} (h : Kept119 x l l') (w : Word) : Kept119 x l (updL l' x w) := fun y hy hy' => by
    simpa [updL, hy'] using h y hy hy'
  simp only [forAll, wp_seq, wp_set]
  have h0 : Kept119 x l (updL l x ((Exp.lit 0).eval m z l)) := up (fun _ _ _ => rfl) _
  refine wp_loop (I := fun k m' z' l' => (m' = m ∧ z' = z ∧ Kept119 x l l' ∧ ∀ i < l' x, P i) ∧
    (l' x).toNat + k = (n.eval m z l).toNat) ?_ ?_ ?_
  · refine ⟨⟨by trivial, by trivial, h0, fun i hi => ?_⟩, ?_⟩
    · simp [updL, Exp.eval] at hi
    · rw [hn _ h0]; simp [updL, Exp.eval]
  · rintro k _ _ l' ⟨⟨rfl, rfl, h1, h2⟩, h3⟩ hc
    simp only [Cnd.holds, Exp.eval, v, hn _ h1] at hc
    rw [wp_seq]
    refine wp_mono (fun _ _ l'' ⟨e1, e2, h4, h5, h6⟩ => ?_) (hs l' h1 hc)
    subst e1 e2
    simp only [inc, wp_set, Exp.eval, v]
    refine ⟨⟨by trivial, by trivial, up h4 _, fun i hi => ?_⟩, ?_⟩
    · simp only [updL, ite_true, h6] at hi
      by_cases e : i = l' x
      · exact e ▸ h5
      · exact h2 i (by bv_omega)
    · simp only [updL, ite_true, h6]; bv_omega
  · rintro k _ _ l' ⟨⟨rfl, rfl, h1, h2⟩, h3⟩ hc
    simp only [Cnd.holds, Exp.eval, v, hn _ h1] at hc
    exact ⟨by trivial, by trivial, h1, fun i hi => h2 i (by rcases hc with hc | hc <;> bv_omega)⟩

def each {α : Type} (as : List α) (s : α → Stmt) : Stmt := as.foldr (fun a t => s a ;; t) .skip

theorem wp_each' {α : Type} {as : List α} {s : α → Stmt} (J : Loc → Prop) (Q : α → Loc → Prop)
    (hs : ∀ a ∈ as, ∀ l', J l' → (s a).wp T (fun m' z' l'' => m' = m ∧ z' = z ∧ J l'' ∧ Q a l'' ∧ ∀ b, Q b l' → Q b l'') m z l')
    {l : Loc} (hl : J l) :
    (each as s).wp T (fun m' z' l' => m' = m ∧ z' = z ∧ J l' ∧ (∀ a ∈ as, Q a l') ∧ ∀ b, Q b l → Q b l') m z l := by
  induction as generalizing l with
  | nil => simp [each, wp_skip, hl]
  | cons a as ih =>
    simp only [each, List.foldr, wp_seq] at ih ⊢
    refine wp_mono (fun m1 z1 l1 ⟨e1, e2, h1, h2, k1⟩ => ?_) (hs a (.head _) l hl)
    subst e1 e2
    refine wp_mono (fun m2 z2 l2 ⟨e1, e2, h3, h4, k2⟩ => ⟨e1, e2, h3, List.forall_mem_cons.mpr ⟨k2 a h2, h4⟩, fun b hb => k2 b (k1 b hb)⟩)
      (ih (fun a ha => hs a (.tail _ ha)) h1)

theorem wp_each {α : Type} {as : List α} {s : α → Stmt} (J : Loc → Prop) (Q : α → Prop)
    (hs : ∀ a ∈ as, ∀ l', J l' → (s a).wp T (fun m' z' l'' => m' = m ∧ z' = z ∧ J l'' ∧ Q a) m z l') {l : Loc} (hl : J l) :
    (each as s).wp T (fun m' z' l' => m' = m ∧ z' = z ∧ J l' ∧ ∀ a ∈ as, Q a) m z l :=
  wp_mono (fun _ _ _ ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩)
    (wp_each' J (fun a _ => Q a) (fun a ha l' h => wp_mono (fun _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, fun _ => id⟩) (hs a ha l' h)) hl)

end

end Soulgem.GateW
