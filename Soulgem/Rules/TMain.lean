module

public import Soulgem.Rules.TVals
public import Soulgem.Rules.TPrem

/-! Injectivity and unique types for the rules, in every accepted environment. -/

@[expose] public section

set_option autoImplicit false

namespace Main

open LeanRules LeanRules.Term
open Lean (Name)
open Inj OwnTheory

/-- `c` is a type of a block of `E`, or `Quot`. -/
def IsTyCon (E : Env) (c : Name) : Prop := (∃ B, .induct B ∈ E ∧ ∃ f ∈ B.own, f.name = c) ∨ ∃ o, .quot o ∈ E ∧ c = `Quot

theorem IsTyCon.tyIn {H : Name → Nat} {E : Env} {c : Name} : IsTyCon E c → ∃ T, TyIn H E T ∧ T.name = c
  | .inl ⟨B, hB, f, hf, e⟩ => ⟨_, .inl ⟨B, hB, f, hf, rfl⟩, e⟩
  | .inr ⟨o, hq, e⟩ => ⟨_, .inr ⟨o, hq, rfl⟩, e.symm⟩

/-- Every accepted environment is typed within some heights, and within all that agree with them on its constants. -/
theorem data {o : Bool} {E : Env} (hE : Env.WF o E) : ∃ H, TE.Steps H E ∧ TE.TypedEnv H E ∧ TE.Uniform (TE.Agree H E.consts) H E :=
  let ⟨H, h⟩ := TE.heights (fun _ => Inj.model) hE
  ⟨H, (h H fun _ _ => rfl).1, (h H fun _ _ => rfl).2, h.uniform fun _ => Inj.model⟩

section
variable {H : Name → Nat} {E : Env} {n : Nat}

theorem args_pts {m : Nat} {Γ : Ctx} {Δ : Tele} (hE : ClosedEnv (TE.sg H m E)) : ∀ {σ : Nat → Term} {as bs : List Term}, Args (TE.sg H m E) n Γ σ Δ as bs → Pts (DefEq E n Γ) as bs := by
  induction Δ with
  | nil => intro σ as bs h; cases as <;> cases bs <;> first | exact ⟨rfl, nofun⟩ | exact h.elim
  | cons A Δ ih => intro σ as bs h; cases as <;> cases bs <;> first | exact h.elim | exact .cons (h.1.back hE).2.2 (ih h.2)

variable (F : TE.Uniform (TE.Agree H E.consts) H E)
include F

theorem ctx_large : ∀ {Γ : Ctx}, Needs.CtxOK E n Γ → Large fun m => CtxOK (TE.sg H m E) n Γ
  | _, .nil => .of_all fun _ => trivial
  | _, .cons h' ⟨_, h⟩ => ((h.toJ F).and (ctx_large h')).mono fun _ h => ⟨⟨_, h.1 H (fun _ _ => rfl) h.2⟩, h.2⟩

/-- A typed equation holds in every large budget. -/
theorem eqv_large {Γ : Ctx} {t u T : Term} (hΓ : Needs.CtxOK E n Γ) (h : DefEq E n Γ t u) (ht : HasType E n Γ t T) :
    Large fun m => CtxOK (TE.sg H m E) n Γ ∧ J (TE.sg H m E) n Γ t u T :=
  ((ctx_large F hΓ).and ((h.toJ F).and (ht.toJ F))).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2 H (fun _ _ => rfl) h1 _ (h3 H (fun _ _ => rfl) h1)⟩
end

end Main

namespace LeanRules.Env.WF
open LeanRules.Term
open Lean (Name)
open Inj OwnTheory Main

section
variable {o : Bool} {E : Env} (hE : Env.WF o E) {n : Nat} {Γ : Ctx} (hΓ : Needs.CtxOK E n Γ)
include hE hΓ

/-- What the rules equate is equated within some budget, at a type that is typed. -/
theorem in_budget {t u : Term} (h : DefEq E n Γ t u) : ∃ H m, TE.TypedEnv H E ∧ TE.Ready (TE.sg H m E) (TyIn H E) ∧ CtxOK (TE.sg H m E) n Γ ∧ ∃ T, TE.TT H m E n Γ t u T := by
  obtain ⟨H, hS, hT, F⟩ := data hE
  obtain ⟨m, hm⟩ := (ctx_large F hΓ).and (TE.to_eq F h)
  obtain ⟨h1, h2⟩ := hm m (Nat.le_refl _)
  exact ⟨H, m, hT, ready hS hT, h1, h2 H (fun _ _ => rfl) h1⟩

/-- Function types are injective. -/
theorem pi {A B A' B' : Term} (h : DefEq E n Γ (.pi A B) (.pi A' B')) : DefEq E n Γ A A' ∧ DefEq E n (A :: Γ) B B' := by
  obtain ⟨H, m, -, R, h1, _, h2, -⟩ := in_budget hE hΓ h
  obtain ⟨⟨_, h4⟩, _, h5⟩ := R.inj.pi h1 h2
  exact ⟨(h4.back R.cl).2.2, (h5.back R.cl).2.2⟩

theorem sort {l l' : Level} (h : DefEq E n Γ (.sort l) (.sort l')) : LevelsEquiv [l] [l'] := by
  obtain ⟨H, m, -, R, h1, _, h2, -⟩ := in_budget hE hΓ h
  exact R.inj.sort h1 h2

theorem pi_sort {A B : Term} {l : Level} : ¬ DefEq E n Γ (.pi A B) (.sort l) := fun h => by
  obtain ⟨H, m, -, R, h1, _, h2, -⟩ := in_budget hE hΓ h
  exact R.inj.pi_sort h1 h2

/-- Equal terms have a common type, which is a type. -/
theorem common {t u : Term} (h : DefEq E n Γ t u) : ∃ T, HasType E n Γ t T ∧ HasType E n Γ u T ∧ IsType E n Γ T := by
  obtain ⟨H, m, -, R, h1, T, h2, _, h3⟩ := in_budget hE hΓ h
  have h2 := h2.back R.cl
  exact ⟨T, h2.1, h2.2.1, _, (h3.back R.cl).1⟩

/-- Two types of a term are equal. -/
theorem uniq {e A A' : Term} (h : HasType E n Γ e A) (h' : HasType E n Γ e A') : DefEq E n Γ A A' := by
  obtain ⟨H, hS, hT, F⟩ := data hE
  obtain ⟨m, hm⟩ := (ctx_large F hΓ).and ((TE.to_ty F h).and (h'.toJ F))
  obtain ⟨h1, h2, h3⟩ := hm m (Nat.le_refl _)
  have R := ready (M := m) hS hT
  obtain ⟨h2, l, h4⟩ := h2 H (fun _ _ => rfl) h1
  rcases h2.uniq R h1 (h3 H (fun _ _ => rfl) h1) with ⟨_, h⟩ | ⟨_, _, rfl, rfl, s, s', hq⟩
  · exact (h.back R.cl).2.2
  · exact .sort s s' hq

/-- A type of a term is a type. -/
theorem isType {e A : Term} (h : HasType E n Γ e A) : IsType E n Γ A := by
  obtain ⟨H, hS, hT, F⟩ := data hE
  obtain ⟨m, hm⟩ := (ctx_large F hΓ).and (TE.to_ty F h)
  obtain ⟨h1, h2⟩ := hm m (Nat.le_refl _)
  obtain ⟨_, l, h4⟩ := h2 H (fun _ _ => rfl) h1
  exact ⟨l, (h4.back (hT.at _).closed).1⟩

/-- Equal applied types have one type constructor, equal levels and equal arguments. -/
theorem tycon {c c' : Name} {ls ls' : List Level} {Ps Ps' : List Term} (hc : IsTyCon E c) (hc' : IsTyCon E c') (h : DefEq E n Γ (apps (.const c ls) Ps) (apps (.const c' ls') Ps'))
    (ht : IsType E n Γ (apps (.const c ls) Ps)) : c = c' ∧ LevelsEquiv ls ls' ∧ Pts (DefEq E n Γ) Ps Ps' := by
  obtain ⟨H, hS, hT, F⟩ := data hE
  obtain ⟨_, ht⟩ := ht
  obtain ⟨m, hm⟩ := eqv_large F hΓ h ht
  obtain ⟨h1, h2⟩ := hm m (Nat.le_refl _)
  have R := ready (M := m) hS hT
  obtain ⟨T, hT, rfl⟩ := hc.tyIn (H := H)
  obtain ⟨T', hT', rfl⟩ := hc'.tyIn (H := H)
  have e := R.inj.tycon_head h1 hT hT' h2
  rw [← e] at h2
  obtain ⟨h3, h4⟩ := R.inj.tycon h1 hT h2
  exact ⟨e, h3, args_pts R.cl h4⟩

/-- An applied type equals neither a sort nor a function type. -/
theorem tycon_ne {c : Name} {ls : List Level} {Ps : List Term} (hc : IsTyCon E c) :
    (∀ l, ¬ DefEq E n Γ (apps (.const c ls) Ps) (.sort l)) ∧ ∀ A B, ¬ DefEq E n Γ (apps (.const c ls) Ps) (.pi A B) := by
  refine ⟨fun l h => ?_, fun A B h => ?_⟩ <;> obtain ⟨H, m, -, R, h1, _, h2, -⟩ := in_budget hE hΓ h <;> obtain ⟨T, hT, rfl⟩ := hc.tyIn (H := H)
  · exact R.inj.tycon_sort h1 hT h2
  · exact R.inj.tycon_pi h1 hT h2
end
end LeanRules.Env.WF

/-! The same under the names that readers are given. -/

namespace Main
open LeanRules LeanRules.Term
open Lean (Name)

section
variable {o : Bool} {E : Env} (hE : Env.WF o E) {n : Nat} {Γ : Ctx} (hΓ : Needs.CtxOK E n Γ)
include hE hΓ
theorem defEq_pi {A B A' B' : Term} (h : DefEq E n Γ (.pi A B) (.pi A' B')) : DefEq E n Γ A A' ∧ DefEq E n (A :: Γ) B B' := hE.pi hΓ h

theorem type_unique {e A A' : Term} (h : HasType E n Γ e A) (h' : HasType E n Γ e A') : DefEq E n Γ A A' ∧ ∃ l, HasType E n Γ A (.sort l) ∧ HasType E n Γ A' (.sort l) := by
  have h1 := hE.uniq hΓ h h'
  obtain ⟨T, h2, h3, -⟩ := hE.common hΓ h1
  obtain ⟨l, h4⟩ := hE.isType hΓ h
  exact ⟨h1, l, h4, .conv h3 (hE.uniq hΓ h2 h4)⟩

theorem defEq_tycon {c c' : Name} {ls ls' : List Level} {Ps Ps' : List Term} (hc : IsTyCon E c) (hc' : IsTyCon E c') (h : DefEq E n Γ (apps (.const c ls) Ps) (apps (.const c' ls') Ps'))
    (ht : IsType E n Γ (apps (.const c ls) Ps)) : c = c' ∧ LevelsEquiv ls ls' ∧ Pts (DefEq E n Γ) Ps Ps' := hE.tycon hΓ hc hc' h ht
end
end Main
