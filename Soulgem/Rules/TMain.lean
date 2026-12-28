module

public import Soulgem.Rules.TVals
public import Soulgem.Rules.THts

/-! Injectivity and unique types for the rules, in every accepted environment. A derivation within `m` gives the parts within `m + 2`. -/

@[expose] public section

set_option autoImplicit false

namespace Main

open LeanRules LeanRules.Term
open Lean (Name)
open Inj OwnTheory

/-- Every type in the context is typed within `m`. -/
def CtxB (H : Name → Nat) (m : Nat) (E : Env) (n : Nat) : Ctx → Prop
  | [] => True
  | A :: Γ => (∃ l, HTb H m E n Γ A (.sort l)) ∧ CtxB H m E n Γ

/-- `c` is a type of a block of `E`, or `Quot`. -/
def IsTyCon (E : Env) (c : Name) : Prop := (∃ B, .induct B ∈ E ∧ ∃ f ∈ B.own, f.name = c) ∨ ∃ o, .quot o ∈ E ∧ c = `Quot

/-- What equality within `m` gives, for every budget `m`. -/
structure Injective (H : Name → Nat) (E : Env) : Prop where
  pi : ∀ {m n Γ A B A' B'}, CtxB H m E n Γ → DEb H m E n Γ (.pi A B) (.pi A' B') →
    (∃ l, HTb H (m + 2) E n Γ A (.sort l) ∧ HTb H (m + 2) E n Γ A' (.sort l)) ∧ DEb H (m + 2) E n Γ A A' ∧
    (∃ l, HTb H (m + 2) E n (A :: Γ) B (.sort l) ∧ HTb H (m + 2) E n (A :: Γ) B' (.sort l)) ∧ DEb H (m + 2) E n (A :: Γ) B B'
  sort : ∀ {m n Γ l l'}, CtxB H m E n Γ → DEb H m E n Γ (.sort l) (.sort l') → LevelsEquiv [l] [l']
  pi_sort : ∀ {m n Γ A B l}, CtxB H m E n Γ → ¬ DEb H m E n Γ (.pi A B) (.sort l)
  uniq : ∀ {m n Γ e A A'}, CtxB H m E n Γ → HTb H m E n Γ e A → HTb H m E n Γ e A' →
    (∃ l, HTb H (m + 2) E n Γ A (.sort l) ∧ HTb H (m + 2) E n Γ A' (.sort l)) ∧ DEb H (m + 2) E n Γ A A'
  tycon : ∀ {m n Γ c c' ls ls' Ps Ps' l}, CtxB H m E n Γ → IsTyCon E c → IsTyCon E c' → DEb H m E n Γ (apps (.const c ls) Ps) (apps (.const c' ls') Ps') →
    HTb H m E n Γ (apps (.const c ls) Ps) (.sort l) → c = c' ∧ LevelsEquiv ls ls' ∧ Pts (DEb H (m + 2) E n Γ) Ps Ps'
  tycon_sort : ∀ {m n Γ c ls Ps l}, CtxB H m E n Γ → IsTyCon E c → ¬ DEb H m E n Γ (apps (.const c ls) Ps) (.sort l)
  tycon_pi : ∀ {m n Γ c ls Ps A B}, CtxB H m E n Γ → IsTyCon E c → ¬ DEb H m E n Γ (apps (.const c ls) Ps) (.pi A B)

theorem not_und {as : List Term} : ∀ {n : Nat} {f : Term}, ¬ TE.Und n f → (∀ A b, f ≠ .lam A b) → ¬ TE.Und n (apps f as) := by
  induction as with
  | nil => exact fun h _ => h
  | cons a as ih => exact fun _ _ => ih (f := .app _ a) id nofun

section
variable {H : Name → Nat} {E : Env}

theorem CtxB.mono {m m' n : Nat} (hm : m ≤ m') : ∀ {Γ : Ctx}, CtxB H m E n Γ → CtxB H m' E n Γ
  | [], _ => trivial
  | _ :: _, ⟨⟨l, h⟩, h'⟩ => ⟨⟨l, h.mono hm⟩, h'.mono hm⟩

theorem args_all {n m : Nat} {Γ : Ctx} (hT : ClosedEnv (TE.sg H m E)) (hK : TE.Keys H E) {Δ : Tele} : ∀ {σ : Nat → Term} {as bs : List Term}, Args (TE.sg H m E) n Γ σ Δ as bs → Pts (DEb H m E n Γ) as bs := by
  induction Δ with
  | nil => intro σ as bs h; cases as <;> cases bs <;> first | exact ⟨rfl, nofun⟩ | exact h.elim
  | cons A Δ ih =>
    intro σ as bs h
    cases as <;> cases bs <;> first | exact h.elim | exact .cons (h.1.back hT hK).2.2 (ih h.2)

theorem CtxB.toJ {H : Name → Nat} {E : Env} (hS : TE.Steps H E) (hT : TE.TypedEnv H E) {m n : Nat} : ∀ {Γ : Ctx}, CtxB H m E n Γ → CtxOK (TE.sg H (m + 2) E) n Γ
  | [], _ => trivial
  | _ :: _, h => have h1 := h.2.toJ hS hT; ⟨h.1.imp fun _ h => h.toJ hT hS.keys (ready hS hT) h1, h1⟩

/-- Equality within a budget is injective in an accepted environment. -/
theorem injective {o : Bool} (hE : Env.WF o E) (hC : Costs H E) (hH : TE.Heights H E) : Injective H E := by
  obtain ⟨hS, hT⟩ := TE.typed_of_wf Inj.model hE hC hH
  have hK := hS.keys
  have hR (m : Nat) : TE.Ready (TE.sg H (m + 2) E) (TyIn H E) := ready hS hT
  have hI (m : Nat) := (hR m).inj
  have ctx {m n : Nat} {Γ : Ctx} (h : CtxB H m E n Γ) : CtxOK (TE.sg H (m + 2) E) n Γ := h.toJ hS hT
  have back {m n : Nat} {Γ : Ctx} {e e' A : Term} (h : J (TE.sg H m E) n Γ e e' A) := h.back (hT.at m).closed hK
  have eq {m n : Nat} {Γ : Ctx} {e e' : Term} (hΓ : CtxB H m E n Γ) (h : DEb H m E n Γ e e') (hu : ¬ TE.Und n e) : ∃ T, J (TE.sg H (m + 2) E) n Γ e e' T := by
    obtain ⟨h1, h2, _⟩ := TE.to_eq hT hK (hR m) h (ctx hΓ)
    obtain ⟨T, h2, _⟩ := h2.resolve_right hu
    exact ⟨T, h1 T (.inl h2)⟩
  have con {c : Name} (h : IsTyCon E c) : ∃ T, TyIn H E T ∧ T.name = c := by
    rcases h with ⟨B, hB, f, hf, rfl⟩ | ⟨o, hq, rfl⟩
    · exact ⟨_, .inl ⟨B, hB, f, hf, rfl⟩, rfl⟩
    · exact ⟨_, .inr ⟨o, hq, rfl⟩, rfl⟩
  refine ⟨fun {m} _ _ _ _ _ _ hΓ h => ?_, fun {m n Γ l l'} hΓ h => ?_, fun {m} _ _ _ _ _ hΓ h => ?_, fun {m n Γ _ A A'} hΓ h h' => ?_,
    fun {m} _ _ _ _ _ _ _ _ _ hΓ hc hc' h ht => ?_, fun {m} _ _ _ _ _ _ hΓ hc h => ?_, fun {m} _ _ _ _ _ _ _ hΓ hc h => ?_⟩
  · obtain ⟨_, h1⟩ := eq hΓ h id
    obtain ⟨⟨l, h2⟩, l', h3⟩ := (hI m).pi (ctx hΓ) h1
    exact ⟨⟨l, (back h2).1, (back h2).2.1⟩, (back h2).2.2, ⟨l', (back h3).1, (back h3).2.1⟩, (back h3).2.2⟩
  · have hl : l.Scoped n := by
      rcases (TE.to_eq hT hK (hR m) h (ctx hΓ)).2.1 with ⟨_, h1, _⟩ | h1
      · exact h1.levels.1
      · exact h1
    have hm := Nat.le_max_left m (depth l)
    have h1 := TE.to_ty hT hK (hR _) (HTb.sort (H := H) (E := E) hl (.of_depth (Nat.le_succ_of_le (Nat.le_max_right m (depth l))))) (ctx (hΓ.mono hm))
    exact (hI _).sort (ctx (hΓ.mono hm)) ((TE.to_eq hT hK (hR _) (h.mono hm) (ctx (hΓ.mono hm))).1 _ (.inl h1.1))
  · obtain ⟨_, h1⟩ := eq hΓ h id
    exact (hI m).pi_sort (ctx hΓ) h1
  · obtain ⟨h1, l, h2⟩ := TE.to_ty hT hK (hR m) h (ctx hΓ)
    have h3 := (TE.to_ty hT hK (hR m) h' (ctx hΓ)).1
    have key : ∃ l, J (TE.sg H (m + 2) E) n Γ A A' (.sort l) := by
      rcases h1.uniq (hR m) (ctx hΓ) h3 with h | ⟨_, _, rfl, rfl, s, s', hq⟩
      · exact h
      · exact ⟨_, .sort s s' hq (h2.sort_inv (hR m).cl (ctx hΓ)).2⟩
    obtain ⟨l, h4⟩ := key
    exact ⟨⟨l, (back h4).1, (back h4).2.1⟩, (back h4).2.2⟩
  · obtain ⟨T, hT', rfl⟩ := con hc
    obtain ⟨T', hT'', rfl⟩ := con hc'
    have h1 := (TE.to_eq hT hK (hR m) h (ctx hΓ)).1 _ (.inl (TE.to_ty hT hK (hR m) ht (ctx hΓ)).1)
    have h2 := (hI m).tycon_head (ctx hΓ) hT' hT'' h1
    rw [← h2] at h1
    obtain ⟨h3, h4⟩ := (hI m).tycon (ctx hΓ) hT' h1
    exact ⟨h2, h3, args_all (hT.at _).closed hK h4⟩
  · obtain ⟨T, hT', rfl⟩ := con hc
    obtain ⟨_, h1⟩ := eq hΓ h (not_und id nofun)
    exact (hI m).tycon_sort (ctx hΓ) hT' h1
  · obtain ⟨T, hT', rfl⟩ := con hc
    obtain ⟨_, h1⟩ := eq hΓ h (not_und id nofun)
    exact (hI m).tycon_pi (ctx hΓ) hT' h1
end

/-- Every accepted environment has heights that satisfy the bounds of the consistency proof and make equality injective within every budget. -/
theorem accepted {o : Bool} {E : Env} (hE : Env.WF o E) : ∃ H, Costs H E ∧ Injective H E :=
  let ⟨H, h, h'⟩ := Costs.exists hE; ⟨H, h, injective hE h h'⟩

/-! ### The rules without a budget -/

theorem _root_.Needs.CtxOK.large {H : Name → Nat} {E : Env} {n : Nat} : ∀ {Γ : Ctx}, Needs.CtxOK E n Γ → Large fun m => CtxB H m E n Γ
  | _, .nil => .of_all fun _ => trivial
  | _, .cons h' ⟨l, h⟩ => ((HTb.large h).and h'.large).mono fun _ h => ⟨⟨l, h.1⟩, h.2⟩

/-- A typed equation holds in every large budget. -/
theorem eqv_large {H : Name → Nat} {E : Env} (hS : TE.Steps H E) (hT : TE.TypedEnv H E) {n : Nat} {Γ : Ctx} {t u T : Term} (hΓ : Needs.CtxOK E n Γ) (h : DefEq E n Γ t u)
    (ht : HasType E n Γ t T) : Large fun m => CtxOK (TE.sg H (m + 2) E) n Γ ∧ J (TE.sg H (m + 2) E) n Γ t u T :=
  ((hΓ.large (H := H)).and ((DEb.large (H := H) h).and (HTb.large (H := H) ht))).mono fun _ ⟨h1, h2, h3⟩ =>
    have h1 := h1.toJ hS hT
    ⟨h1, h2.toJ hT hS.keys (ready hS hT) h1 (h3.toJ hT hS.keys (ready hS hT) h1)⟩

section
variable {o : Bool} {E : Env} (hE : Env.WF o E) {n : Nat} {Γ : Ctx} (hΓ : Needs.CtxOK E n Γ)
include hE hΓ

/-- Function types are injective. -/
theorem defEq_pi {A B A' B' : Term} (h : DefEq E n Γ (.pi A B) (.pi A' B')) : DefEq E n Γ A A' ∧ DefEq E n (A :: Γ) B B' := by
  obtain ⟨H, _, hI⟩ := accepted hE
  obtain ⟨m, hm⟩ := (hΓ.large (H := H)).and (DEb.large h)
  obtain ⟨_, h1, _, h2⟩ := hI.pi (hm m (Nat.le_refl _)).1 (hm m (Nat.le_refl _)).2
  exact ⟨h1.toDefEq, h2.toDefEq⟩

theorem defEq_sort {l l' : Level} (h : DefEq E n Γ (.sort l) (.sort l')) : LevelsEquiv [l] [l'] := by
  obtain ⟨H, _, hI⟩ := accepted hE
  obtain ⟨m, hm⟩ := (hΓ.large (H := H)).and (DEb.large h)
  exact hI.sort (hm m (Nat.le_refl _)).1 (hm m (Nat.le_refl _)).2

theorem defEq_pi_sort {A B : Term} {l : Level} : ¬ DefEq E n Γ (.pi A B) (.sort l) := fun h => by
  obtain ⟨H, _, hI⟩ := accepted hE
  obtain ⟨m, hm⟩ := (hΓ.large (H := H)).and (DEb.large h)
  exact hI.pi_sort (hm m (Nat.le_refl _)).1 (hm m (Nat.le_refl _)).2

/-- Two types of a term are equal. -/
theorem type_unique {e A A' : Term} (h : HasType E n Γ e A) (h' : HasType E n Γ e A') : DefEq E n Γ A A' ∧ ∃ l, HasType E n Γ A (.sort l) ∧ HasType E n Γ A' (.sort l) := by
  obtain ⟨H, _, hI⟩ := accepted hE
  obtain ⟨m, hm⟩ := (hΓ.large (H := H)).and ((HTb.large h).and (HTb.large h'))
  obtain ⟨h1, h2, h3⟩ := hm m (Nat.le_refl _)
  obtain ⟨⟨l, h4, h5⟩, h6⟩ := hI.uniq h1 h2 h3
  exact ⟨h6.toDefEq, l, h4.toHasType, h5.toHasType⟩

/-- Equal applied types have one type constructor, equal levels and equal arguments. -/
theorem defEq_tycon {c c' : Name} {ls ls' : List Level} {Ps Ps' : List Term} (hc : IsTyCon E c) (hc' : IsTyCon E c') (h : DefEq E n Γ (apps (.const c ls) Ps) (apps (.const c' ls') Ps'))
    (ht : IsType E n Γ (apps (.const c ls) Ps)) : c = c' ∧ LevelsEquiv ls ls' ∧ Pts (DefEq E n Γ) Ps Ps' := by
  obtain ⟨H, _, hI⟩ := accepted hE
  obtain ⟨l, ht⟩ := ht
  obtain ⟨m, hm⟩ := (hΓ.large (H := H)).and ((DEb.large h).and (HTb.large ht))
  obtain ⟨h1, h2, h3⟩ := hm m (Nat.le_refl _)
  obtain ⟨h4, h5, h6, h7⟩ := hI.tycon h1 hc hc' h2 h3
  exact ⟨h4, h5, h6, fun i a b ha hb => (h7 i a b ha hb).toDefEq⟩

/-- An applied type equals neither a sort nor a function type. -/
theorem defEq_tycon_ne {c : Name} {ls : List Level} {Ps : List Term} (hc : IsTyCon E c) :
    (∀ l, ¬ DefEq E n Γ (apps (.const c ls) Ps) (.sort l)) ∧ ∀ A B, ¬ DefEq E n Γ (apps (.const c ls) Ps) (.pi A B) := by
  obtain ⟨H, _, hI⟩ := accepted hE
  refine ⟨fun l h => ?_, fun A B h => ?_⟩ <;> obtain ⟨m, hm⟩ := (hΓ.large (H := H)).and (DEb.large h)
  · exact hI.tycon_sort (hm m (Nat.le_refl _)).1 hc (hm m (Nat.le_refl _)).2
  · exact hI.tycon_pi (hm m (Nat.le_refl _)).1 hc (hm m (Nat.le_refl _)).2
end
end Main

