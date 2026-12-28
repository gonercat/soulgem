module

public import Soulgem.Rules.Connect.Reach

/-! The size of a term, and the declared types as constants that no text of the parameters mentions. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Soulgem.Conn

open Lean (Name)
open LeanRules LeanRules.Term LeanRules.Block OwnTheory Laws Needs
open Port (tm lv tm_lift tm_apps tm_put0)

/-! ### A substitution that only adds new types is injective -/

def tsize : Term → Nat
  | .var _ | .sort _ | .const .. | .lit _ => 1
  | .app a b | .lam a b | .pi a b => tsize a + tsize b + 1
  | .letE a b c => tsize a + tsize b + tsize c + 1
  | .proj _ _ a => tsize a + 1

theorem tsize_shift {t : Term} : ∀ {m k : Nat}, tsize (t.shift m k) = tsize t := by
  induction t with
  | var => intro m k; simp only [Term.shift]; split <;> rfl
  | _ => simp_all [Term.shift, tsize]

theorem tsize_apps {as : List Term} : ∀ {f : Term}, tsize f ≤ tsize (apps f as) ∧ ∀ a ∈ as, tsize a < tsize (apps f as) := by
  induction as with
  | nil => exact ⟨Nat.le_refl _, nofun⟩
  | cons b as ih =>
    intro f
    have h := (ih (f := .app f b)).1
    have h1 : tsize (.app f b) = tsize f + tsize b + 1 := rfl
    refine ⟨show _ ≤ tsize (apps (.app f b) as) by omega, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · show _ < tsize (apps (.app f a) as); omega
    · exact (ih (f := .app f b)).2 a ha

theorem term_apps {S S' : Name} {ls ls' : List Level} {as as' : List Term} (h : apps (.const S ls) as = apps (.const S' ls') as') : S = S' ∧ ls = ls' ∧ as = as' := by
  have := congrArg Term.spine h
  simp only [spine_apps, Term.spine, List.nil_append, Prod.mk.injEq, Term.const.injEq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

structure Fresh (Ts : List Name) (k : Nat) (τ : Nat → Term) : Prop where
  kind : ∀ i, (∃ j, τ i = .var j) ∨ ∃ S ls as, S ∈ Ts ∧ as.length = k ∧ τ i = apps (.const S ls) as
  inj : ∀ i j, τ i = τ j → i = j

theorem shift_inj {t u : Term} (h : t.shift 1 0 = u.shift 1 0) : t = u := by
  have back (t : Term) : (t.shift 1 0).subst (fun i => .var (i - 1)) = t := by
    rw [shift_eq_subst, subst_subst]
    exact (subst_congr fun i => by simp [Term.subst]).trans subst_var
  rw [← back t, h, back]

theorem Fresh.up {Ts : List Name} {k : Nat} {τ : Nat → Term} (h : Fresh Ts k τ) : Fresh Ts k (Term.up τ) where
  kind i := by
    cases i with
    | zero => exact .inl ⟨0, rfl⟩
    | succ i =>
      rcases h.kind i with ⟨j, e⟩ | ⟨S, ls, as, h1, h2, e⟩
      · exact .inl ⟨j + 1, by simp [Term.up, e, Term.shift]⟩
      · exact .inr ⟨S, ls, as.map (·.shift 1 0), h1, by simpa using h2, by simp only [Term.up, e, shift_apps]; rfl⟩
  inj i j := by
    have no (i : Nat) : Term.var 0 ≠ (τ i).shift 1 0 := fun e => by
      rcases h.kind i with ⟨j, e'⟩ | ⟨S, ls, as, h1, h2, e'⟩ <;> rw [e'] at e
      · simp [Term.shift] at e
      · rw [shift_apps] at e
        have := congrArg Term.spine e
        simp [spine_apps, Term.spine, Term.shift] at this
    cases i <;> cases j
    · exact fun _ => rfl
    · exact fun e => (no _ e).elim
    · exact fun e => (no _ e.symm).elim
    · exact fun e => congrArg _ (h.inj _ _ (shift_inj e))

theorem Fresh.headed {Ts : List Name} {k : Nat} {τ : Nat → Term} (h : Fresh Ts k τ) {S : Name} {ls : List Level} (hS : S ∈ Ts) :
    ∀ {b : Term} {as : List Term}, as.length ≤ k → b.subst τ = apps (.const S ls) as → (∃ j, b = .var j) ∨ b.Mentions Ts := by
  intro b
  induction b with
  | var j => exact fun _ _ => .inl ⟨j, rfl⟩
  | const c us =>
    intro as _ e
    obtain ⟨rfl, -⟩ := term_apps (as := ([])) (show apps (.const c us) ([]) = _ from e)
    exact .inr hS
  | app f x ih _ =>
    intro as hl e
    have e1 := congrArg Term.spine e
    simp only [Term.subst, Term.spine, spine_apps, List.nil_append] at e1
    cases as using List.reverseRecOn with
    | nil => simp at e1
    | append_singleton as y =>
      have e2 : Term.app (f.subst τ) (x.subst τ) = .app (apps (.const S ls) as) y := by
        rw [apps_append] at e; exact e
      injection e2 with e3 e4
      simp only [List.length_append, List.length_singleton] at hl
      rcases ih (by omega) e3 with ⟨j, rfl⟩ | h1
      · exfalso
        rcases h.kind j with ⟨j', e'⟩ | ⟨S', ls', as', h1, h2, e'⟩
        · have := congrArg Term.spine (e'.symm.trans e3)
          simp [spine_apps, Term.spine] at this
        · have := congrArg List.length (term_apps (e'.symm.trans e3)).2.2
          omega
      · exact .inr (.inl h1)
  | _ =>
    intro as _ e
    have := congrArg Term.spine e
    simp [Term.subst, spine_apps, Term.spine] at this

theorem Fresh.cancel {Ts : List Name} {k : Nat} : ∀ {a b : Term} {τ : Nat → Term}, Fresh Ts k τ → ¬ a.Mentions Ts → ¬ b.Mentions Ts → a.subst τ = b.subst τ → a = b := by
  have var_eq {b : Term} {τ : Nat → Term} {i : Nat} (h : Fresh Ts k τ) (hb : ¬ b.Mentions Ts) (e : τ i = b.subst τ) : Term.var i = b := by
    rcases h.kind i with ⟨j, e'⟩ | ⟨S, ls, as, h1, h2, e'⟩
    · cases b with
      | var j => rw [h.inj _ _ e]
      | _ => rw [e'] at e; cases e
    · rcases h.headed h1 (Nat.le_of_eq h2) (e.symm.trans e') with ⟨j, rfl⟩ | h3
      · rw [h.inj _ _ e]
      · exact (hb h3).elim
  intro a
  induction a with
  | var i => exact fun h _ hb e => var_eq h hb e
  | app a c h1 h2 =>
    intro b τ h ha hb e
    cases b with
    | var j => exact (var_eq h ha e.symm).symm
    | app a' c' => injection e with e1 e2; rw [h1 h (ha ∘ .inl) (hb ∘ .inl) e1, h2 h (ha ∘ .inr) (hb ∘ .inr) e2]
    | _ => cases e
  | lam a c h1 h2 =>
    intro b τ h ha hb e
    cases b with
    | var j => exact (var_eq h ha e.symm).symm
    | lam a' c' => injection e with e1 e2; rw [h1 h (ha ∘ .inl) (hb ∘ .inl) e1, h2 h.up (ha ∘ .inr) (hb ∘ .inr) e2]
    | _ => cases e
  | pi a c h1 h2 =>
    intro b τ h ha hb e
    cases b with
    | var j => exact (var_eq h ha e.symm).symm
    | pi a' c' => injection e with e1 e2; rw [h1 h (ha ∘ .inl) (hb ∘ .inl) e1, h2 h.up (ha ∘ .inr) (hb ∘ .inr) e2]
    | _ => cases e
  | letE a v c h1 h2 h3 =>
    intro b τ h ha hb e
    cases b with
    | var j => exact (var_eq h ha e.symm).symm
    | letE a' v' c' =>
      injection e with e1 e2 e3
      rw [h1 h (ha ∘ .inl) (hb ∘ .inl) e1, h2 h (ha ∘ .inr ∘ .inl) (hb ∘ .inr ∘ .inl) e2, h3 h.up (ha ∘ .inr ∘ .inr) (hb ∘ .inr ∘ .inr) e3]
    | _ => cases e
  | proj T i s h1 =>
    intro b τ h ha hb e
    cases b with
    | var j => exact (var_eq h ha e.symm).symm
    | proj T' i' s' => injection e with e1 e2 e3; rw [e1, e2, h1 h (ha ∘ .inr) (hb ∘ .inr) e3]
    | _ => cases e
  | _ =>
    intro b τ h ha hb e
    cases b with
    | var j => exact (var_eq h ha e.symm).symm
    | _ => first | exact e | cases e

/-! ### Levels -/

variable {Φ : Table} {D : Set Name} {c : Name} {r : RawBlock} {S F : DSkel} {Ms : List Nest} {Gs : Nat → List Tree} {E : LeanRules.Env}

section
variable (H : Delivered (rules Φ E) D c r S F Ms Gs) (hd : Φ.decl c = some (.block r))
include H hd

theorem selves_fresh : Fresh r.typeNames S.params.length fun i => (selves r S).reverse[i]?.getD (.var (i - (selves r S).length)) := by
  have hl : (selves r S).length = r.types.length := by simp [selves]
  have small {i : Nat} (hi : i < r.types.length) : ∃ t, r.types[r.types.length - 1 - i]? = some t ∧ (selves r S).reverse[i]?.getD (.var (i - (selves r S).length)) =
      apps (.const t.name (Level.params r.params.length)) (vars S.params.length 0) := by
    refine ⟨_, List.getElem?_eq_getElem (by omega), ?_⟩
    rw [List.getElem?_reverse (hl ▸ hi), hl]
    simp [selves, show r.types.length - 1 - i < r.types.length by omega]
  have large {i : Nat} (hi : ¬ i < r.types.length) : (selves r S).reverse[i]?.getD (.var (i - (selves r S).length)) = .var (i - r.types.length) := by
    rw [List.getElem?_eq_none (by simp [hl]; omega), hl]; rfl
  have no {n : Name} {ls : List Level} {as : List Term} {k : Nat} : apps (.const n ls) as ≠ .var k := fun e => by
    have := congrArg Term.spine e
    simp [spine_apps, Term.spine] at this
  constructor
  · intro i
    by_cases hi : i < r.types.length
    · obtain ⟨t, h1, h2⟩ := small hi
      exact .inr ⟨t.name, _, _, List.mem_map_of_mem (List.mem_of_getElem? h1), by simp [vars], h2⟩
    · exact .inl ⟨_, large hi⟩
  · intro i j e
    by_cases hi : i < r.types.length <;> by_cases hj : j < r.types.length
    · obtain ⟨t, h1, h2⟩ := small hi
      obtain ⟨u, h3, h4⟩ := small hj
      rw [h2, h4] at e
      have h5 := (term_apps e).1
      have nd := typeNames_nodup hd
      have h6 : r.typeNames[r.types.length - 1 - i]? = some t.name := by simp [RawBlock.typeNames, h1]
      have h7 : r.typeNames[r.types.length - 1 - j]? = some t.name := by simp [RawBlock.typeNames, h3, h5]
      obtain ⟨l6, h6⟩ := List.getElem?_eq_some_iff.1 h6
      obtain ⟨l7, h7⟩ := List.getElem?_eq_some_iff.1 h7
      have := (List.Nodup.getElem_inj nd (hi := l6) (hj := l7)).1 (h6.trans h7.symm)
      omega
    · obtain ⟨t, h1, h2⟩ := small hi
      rw [h2, large hj] at e; exact (no e).elim
    · obtain ⟨t, h1, h2⟩ := small hj
      rw [h2, large hi] at e; exact (no e.symm).elim
    · rw [large hi, large hj] at e
      injection e with e; omega

end

end Soulgem.Conn
