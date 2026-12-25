module

public import Soulgem.Checker.Gate.OwnNames

@[expose] public section

namespace Soulgem.GateW

open RO

/-! ### What the arrays of levels and terms say

For a level: 80 its kind (0 zero, 1 `succ`, 2 a parameter, 3 `max`, 4 `imax`), 81 and 82 its parts. A
list of levels is the 84 entries of array 85 from 83 on. A term is a pair if its `top` is below 3; otherwise its `tag` is at least 48. A
let, a projection and a literal are given by the tag only. -/

section
variable (m : Mem) (z : Scr) (n : Nat) (N : Nat → Name)

inductive LevelAt : Word → RawLevel → Prop
  | zero {w} : z 80 w = 0 → LevelAt w .zero
  | succ {w a} : z 80 w = 1 → LevelAt (z 81 w) a → LevelAt w (.succ a)
  | max {w a b} : z 80 w = 3 → LevelAt (z 81 w) a → LevelAt (z 82 w) b → LevelAt w (.max a b)
  | imax {w a b} : z 80 w = 4 → LevelAt (z 81 w) a → LevelAt (z 82 w) b → LevelAt w (.imax a b)
  | param {w} : z 80 w = 2 → (z 81 w).toNat ≤ n → LevelAt w (.param (N (z 81 w).toNat))

inductive LevelsAt : Word → Nat → List RawLevel → Prop
  | nil {a} : LevelsAt a 0 []
  | cons {a k l ls} : LevelAt z n N (z 85 a) l → LevelsAt (a + 1) k ls → LevelsAt a (k + 1) (l :: ls)

inductive TermAt : Word → Tree → Prop
  | app {e f a} : m .top e = 0 → m .tag e < 48 → TermAt (m .left e) f → TermAt (m .right e) a → TermAt e (.app f a)
  | lam {e A b} : m .top e = 1 → m .tag e < 48 → TermAt (m .left e) A → TermAt (m .right e) b → TermAt e (.lam A b)
  | pi {e A b} : m .top e = 2 → m .tag e < 48 → TermAt (m .left e) A → TermAt (m .right e) b → TermAt e (.pi A b)
  | bvar {e} : m .top e = 3 → m .tag e = 48 → TermAt e (.bvar (m .row e).toNat)
  | sort {e l} : m .top e = 3 → m .tag e = 49 → LevelAt z n N (m .row e) l → TermAt e (.sort l)
  | const {e us} : m .top e = 3 → m .tag e = 50 → (m .row e).toNat ≤ n →
      LevelsAt z n N (z 83 (m .list e)) (z 84 (m .list e)).toNat us → TermAt e (.const (N (m .row e).toNat) us)
  | letE {e A v b} : m .top e = 3 → 50 < m .tag e → TermAt e (.letE A v b)
  | proj {e S i s} : m .top e = 3 → 50 < m .tag e → TermAt e (.proj S i s)
  | lit {e l} : m .top e = 3 → 50 < m .tag e → TermAt e (.lit l)

end

def here : Exp := .var 0

def isLevel (P : Name → Exp → Cnd) : RawLevel → Tst
  | .zero => .chk (is (.peek 80 here) 0)
  | .succ a => .on (is (.peek 80 here) 1) (.at (.peek 81 here) (isLevel P a))
  | .max a b => .on (is (.peek 80 here) 3) (.and (.at (.peek 81 here) (isLevel P a)) (.at (.peek 82 here) (isLevel P b)))
  | .imax a b => .on (is (.peek 80 here) 4) (.and (.at (.peek 81 here) (isLevel P a)) (.at (.peek 82 here) (isLevel P b)))
  | .param u => .chk (.and (is (.peek 80 here) 2) (P u (.peek 81 here)))

def isLevels (P : Name → Exp → Cnd) : List RawLevel → Tst
  | [] => .yes
  | l :: ls => .and (.at (.peek 85 here) (isLevel P l)) (.at (.add here (.lit 1)) (isLevels P ls))

def isTerm (P : Name → Exp → Cnd) : Tree → Tst
  | .app f a => .on (is (.load .top here) 0) (.and (.at (.load .left here) (isTerm P f)) (.at (.load .right here) (isTerm P a)))
  | .lam A b => .on (is (.load .top here) 1) (.and (.at (.load .left here) (isTerm P A)) (.at (.load .right here) (isTerm P b)))
  | .pi A b => .on (is (.load .top here) 2) (.and (.at (.load .left here) (isTerm P A)) (.at (.load .right here) (isTerm P b)))
  | .bvar i => .chk (.and (is (.load .tag here) 48) (is (.load .row here) i))
  | .sort l => .on (is (.load .tag here) 49) (.at (.load .row here) (isLevel P l))
  | .const c us => .on (.and (is (.load .tag here) 50) (.and (isName c (.load .row here))
      (is (.peek 84 (.load .list here)) us.length))) (.at (.peek 83 (.load .list here)) (isLevels P us))
  | _ => .no

def plainT : Tree → Bool
  | .app a b | .lam a b | .pi a b => plainT a && plainT b
  | .bvar i => decide (i < 2 ^ 32)
  | .sort _ => true
  | .const c us => own c && decide (us.length < 2 ^ 32)
  | _ => false

def renL (ρ : Name → Name) : RawLevel → RawLevel
  | .zero => .zero
  | .succ a => .succ (renL ρ a)
  | .max a b => .max (renL ρ a) (renL ρ b)
  | .imax a b => .imax (renL ρ a) (renL ρ b)
  | .param u => .param (ρ u)

def renT (ρ : Name → Name) : Tree → Tree
  | .app f a => .app (renT ρ f) (renT ρ a)
  | .lam A b => .lam (renT ρ A) (renT ρ b)
  | .pi A b => .pi (renT ρ A) (renT ρ b)
  | .sort l => .sort (renL ρ l)
  | .const c us => .const c (us.map (renL ρ))
  | t => t

section
variable {m : Mem} {z : Scr} {l : Loc} {n : Nat} {N : Nat → Name}
  {spell : String → List Nat} {P : Name → Exp → Cnd} {ρ : Name → Name}

def Params (m : Mem) (z : Scr) (l : Loc) (n : Nat) (N : Nat → Name) (P : Name → Exp → Cnd)
    (ρ : Name → Name) (us : List Name) : Prop :=
  ∀ u ∈ us, ∀ (w : Word) (e : Exp), (e.eval m z (updL l 0 w)).toNat ≤ n →
    ((P u e).holds m z (updL l 0 w) ↔ N (e.eval m z (updL l 0 w)).toNat = ρ u)

@[simp] theorem at_holds {e : Exp} {t : Tst} {w : Word} : (Tst.at e t).holds m z (updL l 0 w) ↔
    t.holds m z (updL l 0 (e.eval m z (updL l 0 w))) := by simp only [Tst.holds, updL_updL]

@[simp] theorem here_eval {w : Word} : here.eval m z (updL l 0 w) = w := by simp [here, Exp.eval, updL]

def paramsL : RawLevel → List Name
  | .zero => []
  | .succ a => paramsL a
  | .max a b | .imax a b => paramsL a ++ paramsL b
  | .param u => [u]

def paramsT : Tree → List Name
  | .app a b | .lam a b | .pi a b => paramsT a ++ paramsT b
  | .sort l => paramsL l
  | .const _ us => us.flatMap paramsL
  | _ => []

theorem isLevel_holds {t : RawLevel} (hP : Params m z l n N P ρ (paramsL t)) {w : Word} {t' : RawLevel}
    (h : LevelAt z n N w t') : (isLevel P t).holds m z (updL l 0 w) ↔ t' = renL ρ t := by
  induction t generalizing w t' with
  | zero =>
    simp only [isLevel, Tst.holds, is, Cnd.holds, Exp.eval, here_eval, renL]
    cases h <;> simp [*]
  | succ a ih =>
    simp only [isLevel, on_holds, at_holds, is, Cnd.holds, Exp.eval, here_eval, renL]
    cases h <;> simp [*]
    next h => exact ih hP h
  | max a b iha ihb | imax a b iha ihb =>
    simp only [paramsL, Params, List.mem_append] at hP
    have step : ∀ {t u : Tst} {w : Word}, (Tst.and t u).holds m z (updL l 0 w) ↔
      t.holds m z (updL l 0 w) ∧ u.holds m z (updL l 0 w) := Iff.rfl
    simp only [isLevel, on_holds, step, at_holds, is, Cnd.holds, Exp.eval, here_eval, renL]
    cases h <;> simp [*]
    next h1 h2 => exact and_congr (iha (fun u hu => hP u (.inl hu)) h1) (ihb (fun u hu => hP u (.inr hu)) h2)
  | param u =>
    simp only [isLevel, Tst.holds, is, Cnd.holds, Exp.eval, here_eval, renL]
    cases h <;> simp [*]
    next h =>
      have := hP u (.head _) w (.peek 81 here) (by simpa only [Exp.eval, here_eval] using h)
      simpa only [Exp.eval, here_eval] using this

theorem isLevels_holds {ts : List RawLevel} (hP : Params m z l n N P ρ (ts.flatMap paramsL)) {w : Word}
    {ts' : List RawLevel} (h : LevelsAt z n N w ts.length ts') :
    (isLevels P ts).holds m z (updL l 0 w) ↔ ts' = ts.map (renL ρ) := by
  induction ts generalizing w ts' with
  | nil => cases h; simp [isLevels, yes_holds]
  | cons t ts ih =>
    simp only [List.flatMap_cons, Params, List.mem_append] at hP
    cases h with
    | cons h1 h2 =>
      rw [isLevels, List.map_cons, List.cons.injEq]
      refine and_congr (at_holds.trans ?_) (at_holds.trans ?_)
      · simpa only [Exp.eval, here_eval] using isLevel_holds (fun u hu => hP u (.inl hu)) h1
      · simpa only [Exp.eval, here_eval] using ih (fun u hu => hP u (.inr hu)) h2

theorem LevelsAt.length {a : Word} {k : Nat} {ls : List RawLevel} (h : LevelsAt z n N a k ls) :
    ls.length = k := by induction h <;> simp [*]

theorem isTerm_holds (hC : Coded z n N) {t : Tree} (ht : plainT t) (hP : Params m z l n N P ρ (paramsT t)) {w : Word}
    {t' : Tree} (h : TermAt m z n N w t') : (isTerm P t).holds m z (updL l 0 w) ↔ t' = renT ρ t := by
  have step : ∀ {t u : Tst} {w : Word}, (Tst.and t u).holds m z (updL l 0 w) ↔
    t.holds m z (updL l 0 w) ∧ u.holds m z (updL l 0 w) := Iff.rfl
  induction t generalizing w t' with
  | app a b iha ihb | lam a b iha ihb | pi a b iha ihb =>
    simp only [plainT, Bool.and_eq_true] at ht
    simp only [paramsT, Params, List.mem_append] at hP
    simp only [isTerm, on_holds, step, at_holds, is, Cnd.holds, Exp.eval, here_eval, renT]
    cases h <;> simp [*]
    next h1 h2 =>
      exact and_congr (iha ht.1 (fun u hu => hP u (.inl hu)) h1) (ihb ht.2 (fun u hu => hP u (.inr hu)) h2)
  | bvar i =>
    simp only [plainT, decide_eq_true_eq] at ht
    simp only [isTerm, Tst.holds, Cnd.holds, is_holds ht, is_holds (show 48 < 2 ^ 32 by decide), Exp.eval, here_eval, renT]
    cases h <;> simp [*] <;> intro h <;> bv_omega
  | sort u =>
    simp only [isTerm, on_holds, at_holds, is_holds (show 49 < 2 ^ 32 by decide), Exp.eval, here_eval, renT]
    cases h
    case sort h1 h2 h => simp [h2, isLevel_holds hP h]
    all_goals simp only [reduceCtorEq, iff_false, not_and]; intro h; bv_omega
  | const c us =>
    simp only [plainT, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [isTerm, on_holds, at_holds, Cnd.holds, is_holds ht.2, is_holds (show 50 < 2 ^ 32 by decide), Exp.eval,
      here_eval, renT, and_assoc]
    cases h
    case const us' h0 h h1 h2 =>
      have hn := isName_holds (m := m) (l := updL l 0 w) hC ht.1 (e := .load .row here)
        (by simpa only [Exp.eval, here_eval] using h1)
      simp only [Exp.eval, here_eval] at hn
      simp only [h, Tree.const.injEq]
      refine (and_iff_right rfl).trans (and_congr hn ⟨fun ⟨h3, h4⟩ => ?_, fun h3 => ?_⟩)
      · exact (isLevels_holds hP (h3 ▸ h2)).mp h4
      · have h4 : (z 84 (m .list w)).toNat = us.length := by rw [← h2.length, h3, List.length_map]
        exact ⟨h4, (isLevels_holds hP (h4 ▸ h2)).mpr h3⟩
    all_goals simp only [reduceCtorEq, iff_false, not_and]; intro h; bv_omega
  | _ => simp [plainT] at ht

end

end Soulgem.GateW
