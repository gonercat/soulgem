module

public import Soulgem.Checker.Evaluate.R

/-! Any choice of locals is right if the condition with them filled in is the given one, which the kernel checks. -/

@[expose] public section

namespace Soulgem.R

def Exp.fill (k : Nat) (ds : List Exp) : Exp → Exp
  | .lit n => .lit n
  | .var x => if x < k then .var x else ds.getD (x - k) (.var x)
  | .load c a => .load c (a.fill k ds)
  | .add a b => .add (a.fill k ds) (b.fill k ds)
  | .sub a b => .sub (a.fill k ds) (b.fill k ds)
  | .shl i a => .shl i (a.fill k ds)
  | .shr i a => .shr i (a.fill k ds)
  | .low i a => .low i (a.fill k ds)
  | .ctz a => .ctz (a.fill k ds)
  | .drop a => .drop (a.fill k ds)
  | .xor a b => .xor (a.fill k ds) (b.fill k ds)
  | .mul a b => .mul (a.fill k ds) (b.fill k ds)
  | .shrv a b => .shrv (a.fill k ds) (b.fill k ds)
  | .shlv a b => .shlv (a.fill k ds) (b.fill k ds)
  | .and a b => .and (a.fill k ds) (b.fill k ds)
  | .or a b => .or (a.fill k ds) (b.fill k ds)
  | .pop a => .pop (a.fill k ds)
  | .text i a => .text i (a.fill k ds)

def Cnd.fill (k : Nat) (ds : List Exp) : Cnd → Cnd
  | .eq a b => .eq (a.fill k ds) (b.fill k ds)
  | .lt a b => .lt (a.fill k ds) (b.fill k ds)
  | .and a b => .and (a.fill k ds) (b.fill k ds)
  | .or a b => .or (a.fill k ds) (b.fill k ds)
  | .not a => .not (a.fill k ds)

def fills (k : Nat) : List Exp → List Exp → List Exp
  | ds, [] => ds
  | ds, e :: es => fills k (ds ++ [e.fill k ds]) es

def setAll : Nat → List Exp → Stmt
  | _, [] => .skip
  | k, e :: es => .seq (.set k e) (setAll (k + 1) es)

variable {m : Mem} {l l' : Loc} {k n : Nat} {ds es : List Exp}

def over (m : Mem) (l : Loc) (k : Nat) (ds : List Exp) : Loc :=
  fun x => if x < k then l x else (ds.getD (x - k) (.var x)).eval m l

theorem Exp.fill_eval (e : Exp) : (e.fill k ds).eval m l = e.eval m (over m l k ds) := by
  induction e with
  | var x => simp only [Exp.fill, Exp.eval, over]; split <;> rfl
  | _ => simp_all [Exp.fill, Exp.eval]

theorem Cnd.fill_holds (c : Cnd) : (c.fill k ds).holds m l ↔ c.holds m (over m l k ds) := by
  induction c <;> simp_all [Cnd.fill, Cnd.holds, Exp.fill_eval]

theorem over_append (e : Exp) :
    over m l k (ds ++ [e.fill k ds]) = set (over m l k ds) (k + ds.length) (e.eval m (over m l k ds)) := by
  funext x
  simp only [over, set]
  by_cases h : x < k
  · simp only [h, ite_true]; rw [ite_eq_right (by omega)]
  · simp only [h, ite_false]
    split
    · next h1 => subst h1; simp [List.getD, Exp.fill_eval]
    · next h1 =>
      by_cases h2 : x - k < ds.length
      · simp [List.getD, List.getElem?_append_left h2]
      · rw [List.getD, List.getD, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem wp_setAll {P : Fn → Stmt} {I : Mem → Prop} {Q : Mem → Loc → Prop} {j : Nat} (hj : j = k + ds.length)
    (h : Q m (over m l k (fills k ds es))) : wp P I n (setAll j es) Q m (over m l k ds) := by
  induction es generalizing j ds with
  | nil => exact wp_skip h
  | cons e es ih =>
    subst hj
    refine wp_seq (wp_set ?_)
    rw [← over_append]
    exact ih (by simp [Nat.add_assoc]) h

structure Short (k : Nat) (c : Cnd) where
  es : List Exp
  ds : List Exp
  cnd : Cnd
  fills : fills k [] es = ds
  fill : cnd.fill k ds = c

def Short.code {c : Cnd} (s : Short k c) : Stmt := .seq (setAll k s.es) (.ite s.cnd .skip .refuse)

theorem Short.wp {P : Fn → Stmt} {I : Mem → Prop} {Q : Mem → Loc → Prop} {c : Cnd} (s : Short k c) (hI : I m)
    (h : c.holds m l → ∀ l' : Loc, (∀ x < k, l' x = l x) → Q m l') : R.wp P I n s.code Q m l := by
  have e : over m l k [] = l := by
    funext x; simp only [over, List.getD, List.getElem?_nil, Option.getD_none, Exp.eval, ite_self]
  refine wp_seq ?_
  rw [show R.wp P I n (setAll k s.es) _ m l = R.wp P I n (setAll k s.es) _ m (over m l k []) by rw [e]]
  refine wp_setAll (by simp) ?_
  rw [s.fills]
  refine wp_ite (fun h' => wp_skip (h ?_ _ fun x hx => by simp [over, hx])) fun _ => wp_refuse hI
  rw [← s.fill]; exact (Cnd.fill_holds _).mpr h'

end Soulgem.R
