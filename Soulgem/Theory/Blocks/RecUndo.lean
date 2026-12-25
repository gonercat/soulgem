module

public import Soulgem.Checker.Blocks.BlockTerm

/-! Back from the levels that a record's own names were given to these names. -/

@[expose] public section

namespace Soulgem

open Metalean

def Whole (ps : List Name) (us : List RawLevel) : Prop :=
  ∀ {ℓ : Nat} (lv : Name → Level ℓ), ∃ lv' : Name → Level ℓ, ∀ p ∈ ps, ((RawLevel.param p).subst ps us).eval lv' = lv p

variable {ps : List Name} {us : List RawLevel}

theorem RawLevel.eval_whole {ℓ : Nat} {lv lv' : Name → Level ℓ} (h : ∀ p ∈ ps, ((RawLevel.param p).subst ps us).eval lv' = lv p) :
    ∀ {l : RawLevel}, l.levelsIn ps → (l.subst ps us).eval lv' = l.eval lv
  | zero, _ => rfl
  | succ a, hl => congrArg Level.succ (eval_whole h (l := a) hl)
  | max a b, hl => by
    simp only [levelsIn, Bool.and_eq_true] at hl
    simp only [subst, eval, eval_whole h hl.1, eval_whole h hl.2]
  | imax a b, hl => by
    simp only [levelsIn, Bool.and_eq_true] at hl
    simp only [subst, eval, eval_whole h hl.1, eval_whole h hl.2]
  | param p, hl => h p (by simpa [levelsIn] using hl)

theorem Spelt.sim {A : Name → Nat → Prop} {t u : Tree} (h : Spelt t u) : Sim A t u := by
  induction h with
  | refl => exact .refl _
  | app _ _ h1 h2 => exact .app h1 h2
  | lam _ _ h1 h2 => exact .lam h1 h2
  | pi _ _ h1 h2 => exact .pi h1 h2
  | sort h => exact .sort h
  | const h => exact .const h
  | proj _ ih => exact .proj ih
  | letE _ h _ h1 _ h3 => exact .letE h1 h h3

namespace Whole

variable (h : Whole ps us)
include h

theorem level {a b : RawLevel} (ha : a.levelsIn ps) (hb : b.levelsIn ps)
    (e : ∀ {ℓ : Nat} (lv : Name → Level ℓ), (a.subst ps us).eval lv = (b.subst ps us).eval lv) {ℓ : Nat} (lv : Name → Level ℓ) : a.eval lv = b.eval lv := by
  obtain ⟨lv', h1⟩ := h lv
  rw [← RawLevel.eval_whole h1 ha, ← RawLevel.eval_whole h1 hb, e]

theorem levels {as bs : List RawLevel} (ha : ∀ a ∈ as, a.levelsIn ps) (hb : ∀ b ∈ bs, b.levelsIn ps)
    (e : ∀ {ℓ : Nat} (lv : Name → Level ℓ), (as.map (·.subst ps us)).map (·.eval lv) = (bs.map (·.subst ps us)).map (·.eval lv)) {ℓ : Nat}
    (lv : Name → Level ℓ) : as.map (·.eval lv) = bs.map (·.eval lv) := by
  obtain ⟨lv', h1⟩ := h lv
  have e1 := e lv'
  simp only [List.map_map, Function.comp_def] at e1
  rwa [List.map_congr_left (g := (·.eval lv)) fun a h2 => RawLevel.eval_whole h1 (ha a h2),
    List.map_congr_left (g := (·.eval lv)) fun a h2 => RawLevel.eval_whole h1 (hb a h2)] at e1

theorem eq : ∀ {t u : Tree}, t.levelsIn ps → u.levelsIn ps → t.instL ps us = u.instL ps us → Spelt t u := by
  intro t
  induction t with
  | atom | bvar | lit => intro u _ _ e; cases u <;> simp only [Tree.instL, reduceCtorEq] at e; cases e; exact .refl _
  | sort l =>
    intro u h1 h2 e
    cases u <;> simp only [Tree.instL, reduceCtorEq] at e
    injection e with e
    exact .sort (h.level h1 h2 fun lv => by rw [e])
  | const c ls =>
    intro u h1 h2 e
    cases u <;> simp only [Tree.instL, reduceCtorEq] at e
    injection e with e1 e
    subst e1
    simp only [Tree.levelsIn, List.all_eq_true] at h1 h2
    exact .const (h.levels h1 h2 fun lv => by rw [e])
  | app f a i1 i2 =>
    intro u h1 h2 e
    cases u <;> simp only [Tree.instL, reduceCtorEq] at e
    injection e with e1 e2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h1 h2
    exact .app (i1 h1.1 h2.1 e1) (i2 h1.2 h2.2 e2)
  | lam f a i1 i2 =>
    intro u h1 h2 e
    cases u <;> simp only [Tree.instL, reduceCtorEq] at e
    injection e with e1 e2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h1 h2
    exact .lam (i1 h1.1 h2.1 e1) (i2 h1.2 h2.2 e2)
  | pi f a i1 i2 =>
    intro u h1 h2 e
    cases u <;> simp only [Tree.instL, reduceCtorEq] at e
    injection e with e1 e2
    simp only [Tree.levelsIn, Bool.and_eq_true] at h1 h2
    exact .pi (i1 h1.1 h2.1 e1) (i2 h1.2 h2.2 e2)
  | letE a v b i1 i2 i3 =>
    intro u h1 h2 e
    cases u <;> simp only [Tree.instL, reduceCtorEq] at e
    injection e with e1 e2 e3
    simp only [Tree.levelsIn, Bool.and_eq_true] at h1 h2
    exact .letE (i1 h1.1.1 h2.1.1 e1) (i2 h1.1.2 h2.1.2 e2) (i3 h1.2 h2.2 e3)
  | proj S i a i1 =>
    intro u h1 h2 e
    cases u <;> simp only [Tree.instL, reduceCtorEq] at e
    injection e with e1 e2 e3
    subst e1 e2
    exact .proj (i1 h1 h2 e3)

set_option hygiene false in
macro "undo" : tactic => `(tactic| (
  intro t u h1 h2 e1 e2
  cases t <;> simp only [Tree.instL, reduceCtorEq] at e1
  cases u <;> simp only [Tree.instL, reduceCtorEq] at e2
  cases e1; cases e2
  simp only [Tree.levelsIn, Bool.and_eq_true, List.all_eq_true] at h1 h2))

theorem spelt {t' u' : Tree} (e : Spelt t' u') : ∀ {t u : Tree}, t.levelsIn ps → u.levelsIn ps → t.instL ps us = t' → u.instL ps us = u' → Spelt t u := by
  induction e with
  | refl => intro t u h1 h2 e1 e2; exact h.eq h1 h2 (e1.trans e2.symm)
  | sort h3 => undo; exact .sort (h.level h1 h2 h3)
  | const h3 => undo; exact .const (h.levels h1 h2 h3)
  | proj _ ih => undo; exact .proj (ih h1 h2 rfl rfl)
  | app _ _ i1 i2 => undo; exact .app (i1 h1.1 h2.1 rfl rfl) (i2 h1.2 h2.2 rfl rfl)
  | lam _ _ i1 i2 => undo; exact .lam (i1 h1.1 h2.1 rfl rfl) (i2 h1.2 h2.2 rfl rfl)
  | pi _ _ i1 i2 => undo; exact .pi (i1 h1.1 h2.1 rfl rfl) (i2 h1.2 h2.2 rfl rfl)
  | letE _ _ _ i1 i2 i3 => undo; exact .letE (i1 h1.1.1 h2.1.1 rfl rfl) (i2 h1.1.2 h2.1.2 rfl rfl) (i3 h1.2 h2.2 rfl rfl)

theorem sim {A : Name → Nat → Prop} {t' u' : Tree} (e : Sim A t' u') :
    ∀ {t u : Tree}, t.levelsIn ps → u.levelsIn ps → t.instL ps us = t' → u.instL ps us = u' → Sim A t u := by
  induction e with
  | refl => intro t u h1 h2 e1 e2; exact (h.eq h1 h2 (e1.trans e2.symm)).sim
  | sort h3 => intro t u h1 h2 e1 e2; exact (h.spelt (.sort h3) h1 h2 e1 e2).sim
  | const h3 => intro t u h1 h2 e1 e2; exact (h.spelt (.const h3) h1 h2 e1 e2).sim
  | proj _ ih => undo; exact .proj (ih h1 h2 rfl rfl)
  | app _ _ i1 i2 => undo; exact .app (i1 h1.1 h2.1 rfl rfl) (i2 h1.2 h2.2 rfl rfl)
  | lam _ _ i1 i2 => undo; exact .lam (i1 h1.1 h2.1 rfl rfl) (i2 h1.2 h2.2 rfl rfl)
  | pi _ _ i1 i2 => undo; exact .pi (i1 h1.1 h2.1 rfl rfl) (i2 h1.2 h2.2 rfl rfl)
  | letE _ hv _ i1 i3 => undo; exact .letE (i1 h1.1.1 h2.1.1 rfl rfl) (h.spelt hv h1.1.2 h2.1.2 rfl rfl) (i3 h1.2 h2.2 rfl rfl)
  | ann1 hA _ ih =>
    intro t u h1 h2 e1 e2
    cases t with
    | app f a =>
      cases f <;> simp only [Tree.instL, Tree.app.injEq, reduceCtorEq, false_and] at e1
      obtain ⟨e1, rfl⟩ := e1
      cases e1
      simp only [Tree.levelsIn, Bool.and_eq_true] at h1
      exact .ann1 hA (ih h1.2 h2 rfl e2)
    | _ => simp only [Tree.instL, reduceCtorEq] at e1
  | ann2 hA _ ih =>
    intro t u h1 h2 e1 e2
    cases t with
    | app f a =>
      cases f with
      | app g b =>
        cases g <;> simp only [Tree.instL, Tree.app.injEq, reduceCtorEq, false_and] at e1
        obtain ⟨⟨e1, rfl⟩, -⟩ := e1
        cases e1
        simp only [Tree.levelsIn, Bool.and_eq_true] at h1
        exact .ann2 hA (ih h1.1.2 h2 rfl e2)
      | _ => simp only [Tree.instL, Tree.app.injEq, reduceCtorEq, false_and] at e1
    | _ => simp only [Tree.instL, reduceCtorEq] at e1

end Whole

end Soulgem
