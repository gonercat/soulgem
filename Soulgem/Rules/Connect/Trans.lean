module

public import Soulgem.Rules.Connect.TermSub
public import Soulgem.Rules.Literals
public import Soulgem.Checker.Blocks.FlatNest
public import Soulgem.Rules.Connect.Adds

/-! The terms of a file as terms of the rules. -/

@[expose] public section

set_option autoImplicit false

namespace Port

open Lean (Name)
open LeanRules LeanRules.Term Laws
open Soulgem (RawLevel Tree RawBlock)

def lv (ps : List Name) : RawLevel → Level
  | .zero => .zero
  | .succ a => .succ (lv ps a)
  | .max a b => .max (lv ps a) (lv ps b)
  | .imax a b => .imax (lv ps a) (lv ps b)
  | .param u => .param (ps.idxOf u)

/-- The term of the rules that `t` stands for; `ps` are the level parameters in scope. -/
def tm (ps : List Name) : Tree → Term
  | .atom .. => .sort .zero
  | .bvar i => .var i
  | .sort l => .sort (lv ps l)
  | .const c ls => .const c (ls.map (lv ps))
  | .app f a => .app (tm ps f) (tm ps a)
  | .lam A b => .lam (tm ps A) (tm ps b)
  | .pi A b => .pi (tm ps A) (tm ps b)
  | .letE A v b => .letE (tm ps A) (tm ps v) (tm ps b)
  | .proj S i e => .proj S i (tm ps e)
  | .lit l => .lit l.term

variable {ps qs : List Name}

theorem LScoped_mono {t : Term} {k n : Nat} (h : t.LScoped k) (hk : k ≤ n) : t.LScoped n := by
  have lev {l : Level} (h : l.Scoped k) : l.Scoped n := by
    induction l with
    | zero => trivial
    | succ l ih => exact ih h
    | max a b iha ihb | imax a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
    | param i => exact Nat.lt_of_lt_of_le h hk
  exact h.mono (fun _ => lev) fun _ _ h l hl => lev (h l hl)

/-! ### Variables -/

theorem tm_lift {s : Nat} : ∀ {t : Tree} {c}, tm ps (t.lift s c) = (tm ps t).shift s c
  | .atom .., _ | .sort _, _ | .const .., _ | .lit _, _ => rfl
  | .bvar i, c => by simp only [Tree.lift, tm, Term.shift]; split <;> rfl
  | .app a b, c | .lam a b, _ | .pi a b, _ => by simp only [Tree.lift, tm, Term.shift, tm_lift (t := a), tm_lift (t := b)]
  | .letE a b e, _ => by simp only [Tree.lift, tm, Term.shift, tm_lift (t := a), tm_lift (t := b), tm_lift (t := e)]
  | .proj _ _ a, _ => by simp only [Tree.lift, tm, Term.shift, tm_lift (t := a)]

theorem tm_put {W : Nat → Tree} : ∀ {t : Tree} {d}, tm ps (t.put W d) = (tm ps t).subst (upn d fun i => tm ps (W i))
  | .atom .., _ | .sort _, _ | .const .., _ | .lit _, _ => rfl
  | .bvar i, d => by simp only [Tree.put, tm, Term.subst, upn_eq]; split <;> simp only [tm, tm_lift]
  | .app a b, _ | .lam a b, _ | .pi a b, _ => by simp only [Tree.put, tm, Term.subst, tm_put (t := a), tm_put (t := b), upn_add_one]
  | .letE a b e, _ => by simp only [Tree.put, tm, Term.subst, tm_put (t := a), tm_put (t := b), tm_put (t := e), upn_add_one]
  | .proj _ _ a, _ => by simp only [Tree.put, tm, Term.subst, tm_put (t := a)]

theorem tm_put0 {W : Nat → Tree} {t : Tree} : tm ps (t.put W 0) = (tm ps t).subst fun i => tm ps (W i) := by rw [tm_put, upn_zero]

theorem tm_apps {as : List Tree} : ∀ {f : Tree}, tm ps (f.apps as) = apps (tm ps f) (as.map (tm ps)) := by
  induction as with
  | nil => intro f; rfl
  | cons a as ih => intro f; exact ih (f := .app f a)

theorem tm_varsAt {D a k : Nat} : (Soulgem.varsAt D a k).map (tm ps) = (List.range k).map fun i => .var (D - 1 - (a + i)) := by
  simp [Soulgem.varsAt, tm]

theorem tm_argsAt {ts : List Tree} {i : Nat} : tm ps (Soulgem.argsAt ts i) = ((ts.map (tm ps)).reverse[i]?).getD (.var (i - ts.length)) := by
  simp only [Soulgem.argsAt, ← List.map_reverse, List.getElem?_map]
  cases ts.reverse[i]? <;> rfl

/-! ### Levels -/

theorem lv_scoped : ∀ {l : RawLevel}, l.levelsIn ps → (lv ps l).Scoped ps.length
  | .zero, _ => trivial
  | .succ a, h => lv_scoped (l := a) h
  | .max a b, h | .imax a b, h => by
    simp only [RawLevel.levelsIn, Bool.and_eq_true] at h
    exact ⟨lv_scoped h.1, lv_scoped h.2⟩
  | .param u, h => by
    simp only [RawLevel.levelsIn, decide_eq_true_eq] at h
    exact List.idxOf_lt_length_iff.2 h

/-- Levels `us` for the names `qs`, and then `rest`, which is not read. -/
theorem lv_subst {us : List RawLevel} {rest : List Level} (hl : us.length = qs.length) : ∀ {l : RawLevel}, l.levelsIn qs →
    lv ps (l.subst qs us) = (lv qs l).inst (us.map (lv ps) ++ rest)
  | .zero, _ => rfl
  | .succ a, h => congrArg Level.succ (lv_subst hl (l := a) h)
  | .max a b, h | .imax a b, h => by
    simp only [RawLevel.levelsIn, Bool.and_eq_true] at h
    simp only [RawLevel.subst, lv, Level.inst, lv_subst (rest := rest) hl h.1, lv_subst (rest := rest) hl h.2]
  | .param u, h => by
    simp only [RawLevel.levelsIn, decide_eq_true_eq] at h
    have h1 : qs.idxOf u < us.length := hl ▸ List.idxOf_lt_length_iff.2 h
    simp only [RawLevel.subst, lv, Level.inst]
    rw [List.getElem?_append_left (by simpa using h1)]
    simp [h1]

theorem tm_instL {us : List RawLevel} {rest : List Level} (hl : us.length = qs.length) : ∀ {t : Tree}, t.levelsIn qs →
    tm ps (t.instL qs us) = (tm qs t).instL (us.map (lv ps) ++ rest)
  | .atom .., _ | .bvar _, _ | .lit _, _ => rfl
  | .sort l, h => congrArg Term.sort (lv_subst hl h)
  | .const c ls, h => by
    simp only [Tree.levelsIn, List.all_eq_true] at h
    simp only [Tree.instL, tm, Term.instL, List.map_map]
    exact congrArg _ (List.map_congr_left fun l hl' => lv_subst hl (h l hl'))
  | .app a b, h | .lam a b, h | .pi a b, h => by
    simp only [Tree.levelsIn, Bool.and_eq_true] at h
    simp only [Tree.instL, tm, Term.instL, tm_instL (rest := rest) hl h.1, tm_instL (rest := rest) hl h.2]
  | .letE a b c, h => by
    simp only [Tree.levelsIn, Bool.and_eq_true] at h
    simp only [Tree.instL, tm, Term.instL, tm_instL (rest := rest) hl h.1.1, tm_instL (rest := rest) hl h.1.2, tm_instL (rest := rest) hl h.2]
  | .proj _ _ a, h => congrArg (Term.proj _ _) (tm_instL hl (t := a) h)

theorem tm_lscoped : ∀ {t : Tree}, t.levelsIn ps → (tm ps t).LScoped ps.length := by
  intro t h
  induction t with
  | sort l => exact lv_scoped h
  | const c ls =>
    simp only [Tree.levelsIn, List.all_eq_true] at h
    intro l hl
    obtain ⟨l', h1, rfl⟩ := List.mem_map.1 hl
    exact lv_scoped (h l' h1)
  | _ => first | trivial | simp_all [Tree.levelsIn, tm, All]

/-! ### Binders -/

/-- `c` is `pi` or `lam`, on both sides. -/
inductive Bind : (Tree → Tree → Tree) → (Term → Term → Term) → Prop
  | pi : Bind .pi .pi
  | lam : Bind .lam .lam

variable {c : Tree → Tree → Tree} {d : Term → Term → Term}

theorem Bind.tm (hc : Bind c d) {A b : Tree} : tm ps (c A b) = d (tm ps A) (tm ps b) := by cases hc <;> rfl

theorem tm_foldr (hc : Bind c d) {l : List Tree} {r : Tree} : tm ps (l.foldr c r) = (l.map (tm ps)).foldr d (tm ps r) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr, List.map_cons, hc.tm, ih]

/-- The first binders of `t` are those of its translation. -/
theorem tm_atEnd : ∀ {Δ : Tele} {t : Tree} {X : Term}, tm ps t = pis Δ X → ∃ t', tm ps t' = X ∧ (∃ g, t.cut Δ.length = some (g, t')) ∧
    ∀ {c d} {r : Tree → Tree}, Bind c d → tm ps (t.atEnd c Δ.length r) = Δ.foldr d (tm ps (r t'))
  | [], t, _, h => ⟨t, h, ⟨_, rfl⟩, fun _ => rfl⟩
  | A :: Δ, t, X, h => by
    cases t with
    | pi A' b =>
      injection h with h1 h2
      obtain ⟨t', h3, ⟨g, h5⟩, h4⟩ := tm_atEnd h2
      exact ⟨t', h3, ⟨_, by rw [List.length_cons, Tree.cut, h5]; rfl⟩, fun hc => by simp only [List.length_cons, Tree.atEnd, hc.tm, h4 hc, h1, List.foldr]⟩
    | _ => cases h

end Port
