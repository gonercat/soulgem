module

public import Soulgem.Checker.Infer.App
public import Soulgem.Checker.Infer.State
public import Soulgem.Checker.Equality.Mean

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ} {W : Named B} {m : Mem} {G : Ghost} {n q k : Nat}

theorem exists_below (t : Tree) : ∃ N, t.Below N := by
  suffices h : ∃ N, ∀ x ∈ t.atoms, x.1 < N by
    obtain ⟨N, h⟩ := h; exact ⟨N, fun k A hk => h _ hk⟩
  have two : ∀ {a b : Set (Nat × Tree)}, (∃ N, ∀ x ∈ a, x.1 < N) → (∃ N, ∀ x ∈ b, x.1 < N) → ∃ N, ∀ x ∈ a ∪ b, x.1 < N := by
    rintro a b ⟨N, h⟩ ⟨M, h'⟩
    exact ⟨max N M, fun x hx => hx.elim (fun h1 => by have := h x h1; omega) fun h1 => by have := h' x h1; omega⟩
  induction t with
  | atom k A ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨max N (k + 1), fun x hx => ?_⟩
    rcases hx with rfl | hx
    · show k < _; omega
    · have := h x hx; omega
  | app f a h1 h2 | lam f a h1 h2 | pi f a h1 h2 => exact two h1 h2
  | letE A v b h1 h2 h3 => exact two (two h1 h2) h3
  | proj S i e h => exact h
  | _ => exact ⟨0, fun x hx => hx.elim⟩

theorem arg_typed {f a D C : Tree} (h : Std n q W f (if q = 2 then .pi D C else .lam D C)) (hq : q = 2 ∨ q = 1)
    (g : W.IsTyped (.app f a)) : W.HasType a D := by
  have hE := W.builds.envWF
  have hΓ := W.ctxWF
  obtain ⟨x, T, e, h1⟩ := g
  simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨f', e1, a', e2, rfl⟩ := e
  obtain ⟨D', C', hf, ha, _⟩ := h1.app_inv
  obtain ⟨-, -, h⟩ := h
  rcases hq with rfl | rfl
  · simp only [ite_true] at h
    obtain ⟨f₁, P, e3, e4, h3⟩ := h
    cases (show _ = _ from e1.symm.trans e3)
    obtain ⟨D₁, C₁, e5, rfl, -⟩ := World.tr_pi e4
    exact ⟨a', D₁, e2, e5, (TypeEq.forallE_inj hE hΓ (Defeq.uniqTy hE hΓ hf h3)).1.conv ha⟩
  · simp only [show (1 : Nat) ≠ 2 by decide, ite_false] at h
    obtain ⟨f₁, l, X, e3, e4, h3, h4⟩ := h
    cases (show _ = _ from e1.symm.trans e3)
    simp only [World.tr, go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e4
    obtain ⟨d, e5, c, -, rfl⟩ := e4
    obtain ⟨C₁, -, -, hT⟩ := h4.lam_inv
    exact ⟨a', d, e2, e5, (TypeEq.forallE_inj hE hΓ ((Defeq.uniqTy hE hΓ hf h3).trans hT)).1.conv ha⟩

theorem pi_sort {A b P : Tree} {P' : Expr W.ζ W.ℓ W.n} {l₁ l₂ : RawLevel} (g : W.IsTyped (.pi A b)) (h1 : W.HasType A (.sort l₁))
    (hP : W.env[W.Γ] ⊢ P' typ) (e : W.tr P = some P') (he : W.TyEq P A) (hb : (k, P) ∉ b.atoms)
    (h2 : (W.push k P hP).HasType (b.inst (.atom k P)) (.sort l₂)) : W.HasType (.pi A b) (.sort (.imax l₁ l₂)) := by
  obtain ⟨x, S, e1, h⟩ := g
  obtain ⟨A₁, b₁, e2, rfl, e3⟩ := World.tr_pi e1
  obtain ⟨A₂, _, e4, e5, hA⟩ := h1
  cases e2.symm.trans e4
  obtain ⟨b₂, _, e6, e7, hb₂⟩ := h2
  simp only [World.tr, go, Option.some.injEq] at e5 e7
  subst e5 e7
  cases ((go_open _ W.val hb).trans e3).symm.trans e6
  have h3 := Defeq.snocConvTy (he _ _ e e2 hP ⟨_, hA⟩) hb₂
  exact ⟨_, _, e1, rfl, .forallEDF hA h3 h3⟩

def projs (S : Name) (e : Tree) (i : Nat) : List Tree := (List.range i).map fun j => .proj S j e

structure ProjLaw (B : Blocks Φ) (S k : Name) (np : Nat) (big : Prop) : Prop where
  ctor : ∀ (w : World B) us ps e, ps.length = np → w.Sat e → w.HasType e ((Tree.const S us).apps ps) →
    w.IsTyped ((Tree.const k us).apps ps)
  field : ∀ (w : World B) us ps e i D C, ps.length = np → w.Sat e → w.HasType e ((Tree.const S us).apps ps) →
    w.HasType ((Tree.const k us).apps (ps ++ projs S e i)) (.pi D C) →
    big ∨ w.IsTyped (.proj S i e) ∨ w.HasType D (.sort .zero) → w.HasType (.proj S i e) D
  supp : ∀ us, Supp B (.const S us) (.const k us)

end Soulgem.R
