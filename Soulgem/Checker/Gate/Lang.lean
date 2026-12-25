module

/-! The language of the gate: read-only arrays of 32-bit words, 32-bit locals and bounded loops. `Soulgem/Checker/Gate/Tr.lean` maps it
to R. -/

@[expose] public section

namespace Soulgem.RO

abbrev Word := BitVec 32

inductive Col | top | tag | left | right | row | list deriving DecidableEq

abbrev Mem := Col → Word → Word
abbrev Scr := Nat → Word → Word
abbrev Loc := Nat → Word

inductive Exp
  | lit (w : Word)
  | var (x : Nat)
  | load (c : Col) (i : Exp)
  | peek (z : Nat) (i : Exp)
  | add (a b : Exp)
  | sub (a b : Exp)
  | and (a b : Exp)
  | mul (a b : Exp)

inductive Cnd
  | eq (a b : Exp)
  | lt (a b : Exp)
  | and (a b : Cnd)
  | or (a b : Cnd)
  | not (a : Cnd)

inductive Stmt
  | skip
  | refuse
  | set (x : Nat) (e : Exp)
  | seq (s t : Stmt)
  | ite (c : Cnd) (s t : Stmt)
  | loop (n : Exp) (c : Cnd) (s : Stmt)    -- at most `n` times, while `c`

def updL (l : Loc) (x : Nat) (v : Word) : Loc := fun y => if y = x then v else l y

section
variable (m : Mem) (z : Scr) (l : Loc)

def Exp.eval : Exp → Word
  | lit w => w
  | var x => l x
  | load c i => m c i.eval
  | peek a i => z a i.eval
  | add a b => a.eval + b.eval
  | sub a b => a.eval - b.eval
  | and a b => a.eval &&& b.eval
  | mul a b => a.eval * b.eval

def Cnd.holds : Cnd → Prop
  | eq a b => a.eval m z l = b.eval m z l
  | lt a b => a.eval m z l < b.eval m z l
  | and a b => a.holds ∧ b.holds
  | or a b => a.holds ∨ b.holds
  | not a => ¬ a.holds

instance Cnd.dec : (c : Cnd) → Decidable (c.holds m z l)
  | eq _ _ | lt _ _ => by unfold Cnd.holds; infer_instance
  | and a b => have := a.dec; have := b.dec; by unfold Cnd.holds; infer_instance
  | or a b => have := a.dec; have := b.dec; by unfold Cnd.holds; infer_instance
  | not a => have := a.dec; by unfold Cnd.holds; infer_instance

end

structure Res where
  go : Bool
  l : Loc

section
variable (m : Mem) (z : Scr)

def iter (c : Cnd) (f : Loc → Res) : Nat → Loc → Res
  | 0, l => ⟨true, l⟩
  | k + 1, l => if c.holds m z l then if (f l).go then iter c f k (f l).l else f l else ⟨true, l⟩

def Stmt.exec : Stmt → Loc → Res
  | skip, l => ⟨true, l⟩
  | refuse, l => ⟨false, l⟩
  | set x e, l => ⟨true, updL l x (e.eval m z l)⟩
  | seq s t, l => if (s.exec l).go then t.exec (s.exec l).l else s.exec l
  | ite c s t, l => if c.holds m z l then s.exec l else t.exec l
  | loop n c s, l => iter m z c s.exec (n.eval m z l).toNat l

end

abbrev Post := Mem → Scr → Loc → Prop

def Stmt.wp (s : Stmt) (R : Mem → Prop) (Q : Post) (m : Mem) (z : Scr) (l : Loc) : Prop :=
  if (s.exec m z l).go then Q m z (s.exec m z l).l else R m

section
variable {R : Mem → Prop} {Q : Post} {m : Mem} {z : Scr} {l : Loc}

theorem wp_skip : Stmt.skip.wp R Q m z l ↔ Q m z l := by simp [Stmt.wp, Stmt.exec]

theorem wp_refuse : Stmt.refuse.wp R Q m z l ↔ R m := by simp [Stmt.wp, Stmt.exec]

theorem wp_set {x e} : (Stmt.set x e).wp R Q m z l ↔ Q m z (updL l x (e.eval m z l)) := by
  simp [Stmt.wp, Stmt.exec]

theorem wp_seq {s t : Stmt} : (Stmt.seq s t).wp R Q = s.wp R (t.wp R Q) := by
  funext m z l
  simp only [Stmt.wp, Stmt.exec]
  by_cases h : (s.exec m z l).go <;> simp [h]

theorem wp_ite {c : Cnd} {s t : Stmt} : (Stmt.ite c s t).wp R Q m z l ↔
    (c.holds m z l → s.wp R Q m z l) ∧ (¬ c.holds m z l → t.wp R Q m z l) := by
  simp only [Stmt.wp, Stmt.exec]
  by_cases h : c.holds m z l <;> simp [h]

theorem wp_loop {n : Exp} {c : Cnd} {s : Stmt} (I : Nat → Post)
    (h0 : I (n.eval m z l).toNat m z l)
    (hs : ∀ k m z l, I (k + 1) m z l → c.holds m z l → s.wp R (I k) m z l)
    (hq : ∀ k m z l, I k m z l → k = 0 ∨ ¬ c.holds m z l → Q m z l) :
    (Stmt.loop n c s).wp R Q m z l := by
  have : ∀ k l, I k m z l → if (iter m z c (s.exec m z) k l).go then
      Q m z (iter m z c (s.exec m z) k l).l else R m := by
    intro k
    induction k with
    | zero => intro l h0; simpa [iter] using hq _ _ _ _ h0 (.inl rfl)
    | succ k ih =>
      intro l h0
      by_cases h : c.holds m z l
      · have := hs k m z l h0 h
        simp only [Stmt.wp] at this
        by_cases hg : (s.exec m z l).go
        · simp only [hg, ite_true] at this
          simpa [iter, h, hg] using ih _ this
        · simp only [hg] at this
          simpa [iter, h, hg] using this
      · simpa [iter, h] using hq _ _ _ _ h0 (.inr h)
  exact this _ l h0

theorem wp_mono {s : Stmt} {Q' : Post} (h : ∀ m z l, Q m z l → Q' m z l) (hs : s.wp R Q m z l) :
    s.wp R Q' m z l := by
  simp only [Stmt.wp] at hs ⊢
  split <;> simp_all

end

def need (c : Cnd) : Stmt := .ite c .skip .refuse

theorem wp_need {R : Mem → Prop} {Q : Post} {m z l} {c : Cnd} (hr : R m) :
    (need c).wp R Q m z l ↔ (c.holds m z l → Q m z l) := by
  simp [need, wp_ite, wp_skip, wp_refuse, hr]

end Soulgem.RO
