import Sgcheck.U.PiInj

/-! # Π-injectivity in chain form: the interface a glued model's exit has to meet

A glued model (layer 4 of the blueprint) reads Π-injectivity off a tag that names the class of a Π's domain and
body. The class has to be an equivalence relation that contains every conversion at a sort, and it cannot be built
without unique typing if it is also to lie inside single conversions: those three laws force types to have unique
sorts (S5, `tt_of_least_bot`). `TyChain`, the equivalence closure of `∃ u, Γ ⊢ A ≡ B : sort u`,
drops the third law, so a model can use it as its class with no uniqueness, and its exit gives inversion for chains
(`InjChain`).

This file shows the chain form is enough. `InjChain.uniqS` is uniqueness of typing up to a chain, by structural
induction on the term over stratified typing; its application case is where chain Π-inversion is used. A chain then
collapses to one conversion, because each middle type's two sorts are chain-related sorts, equal by chain sort
inversion (`InjChain.collapse`). That gives upstream's `uniq`, `sort_inv`, `sort_forallE_inv` and `forallE_inv` in
their production form (`IsDefEqU`), hence `MetaK`. Conversely `InjFacts` gives `InjChain` (`InjFacts.toChain`), so the
chain interface is equivalent to upstream's, not weaker. -/

namespace Lean4Lean
namespace VEnv

variable {env : VEnv} {U : Nat}
local notation:65 Γ " ⊢ " e " : " A:36 => HasType env U Γ e A
local notation:65 Γ " ⊢ " e1 " ≡ " e2 " : " A:36 => IsDefEq env U Γ e1 e2 A

/-- Types joined by a chain of conversions, each at some sort. -/
inductive TyChain (env : VEnv) (U : Nat) (Γ : List VExpr) : VExpr → VExpr → Prop where
  | one {A B : VExpr} {u : VLevel} : env.IsDefEq U Γ A B (.sort u) → TyChain env U Γ A B
  | trans {A B C : VExpr} : TyChain env U Γ A B → TyChain env U Γ B C → TyChain env U Γ A C

theorem TyChain.symm {Γ : List VExpr} {A B : VExpr} : TyChain env U Γ A B → TyChain env U Γ B A
  | .one h => .one h.symm
  | .trans h1 h2 => .trans h2.symm h1.symm

/-- Inversion for chains: what a glued model gives at its exit. -/
structure InjChain (env : VEnv) : Prop where
  sort_inv {U : Nat} {Γ : List VExpr} {u v : VLevel} : OnCtx Γ (env.IsType U) →
    TyChain env U Γ (.sort u) (.sort v) → u ≈ v
  sort_forallE_inv {U : Nat} {Γ : List VExpr} {u : VLevel} {A B : VExpr} : OnCtx Γ (env.IsType U) →
    ¬TyChain env U Γ (.sort u) (.forallE A B)
  forallE_inv {U : Nat} {Γ : List VExpr} {A A' B B' : VExpr} : OnCtx Γ (env.IsType U) →
    TyChain env U Γ (.forallE A B) (.forallE A' B') →
    TyChain env U Γ A A' ∧ TyChain env U (A::Γ) B B'

theorem TyChain.instN0 (henv : Ordered env) {Γ : List VExpr} {A X Y a : VExpr} (ha : Γ ⊢ a : A)
    (H : TyChain env U (A::Γ) X Y) : TyChain env U Γ (X.inst a) (Y.inst a) := by
  induction H with
  | one h => exact .one (h.instN henv ha .zero)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem TyChain.forallE {Γ : List VExpr} {A X Y : VExpr} {u : VLevel} (hA : Γ ⊢ A : .sort u)
    (H : TyChain env U (A::Γ) X Y) : TyChain env U Γ (.forallE A X) (.forallE A Y) := by
  induction H with
  | one h => exact .one (.forallEDF hA h)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem HasTypeStratified.refl_chain {Γ : List VExpr} {e A : VExpr} {b : Bool} {n : Nat}
    (H : env.HasTypeStratified U Γ e A b n) : TyChain env U Γ A A :=
  let ⟨_, h⟩ := H.isType; .one h.hasType

/-- Outer conversions stripped: a syntax-directed typing whose type is chain-related to the given one. -/
theorem HasTypeStratified.peel {Γ : List VExpr} {e A : VExpr} {b : Bool} {n : Nat}
    (H : env.HasTypeStratified U Γ e A b n) :
    ∃ A₀ m, env.HasTypeStratified U Γ e A₀ false m ∧ TyChain env U Γ A₀ A := by
  cases b with
  | false => exact ⟨A, n, H, H.refl_chain⟩
  | true =>
    generalize hb : true = b at H
    induction H with cases hb
    | base h _ => exact ⟨_, _, h, h.refl_chain⟩
    | defeq _ h2 _ _ _ _ _ ih3 =>
      obtain ⟨A₀, m, h, c⟩ := ih3 rfl
      exact ⟨A₀, m, h, .trans c (.one h2)⟩

/-- Uniqueness of typing up to a chain. -/
theorem InjChain.uniqS (H : InjChain env) (henv : Ordered env) (e : VExpr) :
    ∀ {Γ : List VExpr} {A B : VExpr} {b b' : Bool} {n n' : Nat}, OnCtx Γ (env.IsType U) →
    env.HasTypeStratified U Γ e A b n → env.HasTypeStratified U Γ e B b' n' → TyChain env U Γ A B := by
  induction e with
  | bvar i =>
    intro Γ A B b b' n n' hΓ H1 H2
    obtain ⟨A₀, _, h1, c1⟩ := H1.peel
    obtain ⟨B₀, _, h2, c2⟩ := H2.peel
    refine .trans c1.symm (.trans ?_ c2)
    cases h1 with | bvar l1 t1 => cases h2 with | bvar l2 t2 =>
    cases l1.uniq l2
    exact .one t1.hasType
  | sort l =>
    intro Γ A B b b' n n' hΓ H1 H2
    obtain ⟨A₀, _, h1, c1⟩ := H1.peel
    obtain ⟨B₀, _, h2, c2⟩ := H2.peel
    refine .trans c1.symm (.trans ?_ c2)
    cases h1 with | sort' a1 a2 a3 => cases h2 with | sort' b1 b2 b3 =>
    exact .one (.sortDF a2 b2 (VLevel.succ_congr (a3.symm.trans b3)))
  | const c ls =>
    intro Γ A B b b' n n' hΓ H1 H2
    obtain ⟨A₀, _, h1, c1⟩ := H1.peel
    obtain ⟨B₀, _, h2, c2⟩ := H2.peel
    refine .trans c1.symm (.trans ?_ c2)
    cases h1 with | const a1 _ _ a4 => cases h2 with | const b1 _ _ _ =>
    cases a1.symm.trans b1
    exact .one a4.hasType
  | app f a ihf _ =>
    intro Γ A B b b' n n' hΓ H1 H2
    obtain ⟨A₀, _, h1, c1⟩ := H1.peel
    obtain ⟨B₀, _, h2, c2⟩ := H2.peel
    refine .trans c1.symm (.trans ?_ c2)
    cases h1 with | app _ _ _ _ a5 a6 _ => cases h2 with | app _ _ _ _ b5 _ _ =>
    exact (H.forallE_inv hΓ (ihf hΓ a5 b5)).2.instN0 henv a6.hasType
  | lam A body _ ihb =>
    intro Γ T T' b b' n n' hΓ H1 H2
    obtain ⟨A₀, _, h1, c1⟩ := H1.peel
    obtain ⟨B₀, _, h2, c2⟩ := H2.peel
    refine .trans c1.symm (.trans ?_ c2)
    cases h1 with | lam a1 _ a3 _ => cases h2 with | lam _ _ b3 _ =>
    have hΓ' : OnCtx (A::Γ) (env.IsType U) := ⟨hΓ, _, a1.hasType⟩
    exact (ihb hΓ' a3 b3).forallE a1.hasType
  | forallE A body iha ihb =>
    intro Γ T T' b b' n n' hΓ H1 H2
    obtain ⟨A₀, _, h1, c1⟩ := H1.peel
    obtain ⟨B₀, _, h2, c2⟩ := H2.peel
    refine .trans c1.symm (.trans ?_ c2)
    cases h1 with | forallE a1 a2 a3 a4 => cases h2 with | forallE b1 b2 b3 b4 =>
    have e1 := H.sort_inv hΓ (iha hΓ a3 b3)
    have hΓ' : OnCtx (A::Γ) (env.IsType U) := ⟨hΓ, _, a3.hasType⟩
    have e2 := H.sort_inv hΓ' (ihb hΓ' a4 b4)
    exact .one (.sortDF ⟨a1, a2⟩ ⟨b1, b2⟩ (VLevel.imax_congr e1 e2))

/-- A type's sorts are equal: types have unique sorts. -/
theorem InjChain.tt (H : InjChain env) (henv : Ordered env) {Γ : List VExpr} {X : VExpr} {u v : VLevel}
    (hΓ : OnCtx Γ (env.IsType U)) (h1 : Γ ⊢ X : .sort u) (h2 : Γ ⊢ X : .sort v) : u ≈ v :=
  let ⟨_, s1⟩ := (IsDefEq.strong henv hΓ h1).hasType'.1.stratify
  let ⟨_, s2⟩ := (IsDefEq.strong henv hΓ h2).hasType'.1.stratify
  H.sort_inv hΓ (H.uniqS henv X hΓ s1 s2)

/-- A chain collapses to one conversion. -/
theorem InjChain.collapse (H : InjChain env) (henv : Ordered env) {Γ : List VExpr} {A B : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (C : TyChain env U Γ A B) : ∃ u, Γ ⊢ A ≡ B : .sort u := by
  induction C with
  | one h => exact ⟨_, h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨u, d1⟩ := ih1
    obtain ⟨v, d2⟩ := ih2
    have e : u ≈ v := H.tt henv hΓ d1.hasType.2 d2.hasType.1
    exact ⟨u, d1.trans (.defeqDF (.sortDF (d2.sort_r henv hΓ) (d1.sort_r henv hΓ) e.symm) d2)⟩

/-- Upstream's `IsDefEq.uniq`. -/
theorem InjChain.uniq (H : InjChain env) (henv : Ordered env) {Γ : List VExpr} {e₁ e₂ e₃ A B : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (h1 : Γ ⊢ e₁ ≡ e₂ : A) (h2 : Γ ⊢ e₂ ≡ e₃ : B) :
    ∃ u, Γ ⊢ A ≡ B : .sort u :=
  let ⟨_, s1⟩ := (h1.strong henv hΓ).hasType'.2.stratify
  let ⟨_, s2⟩ := (h2.strong henv hΓ).hasType'.1.stratify
  H.collapse henv hΓ (H.uniqS henv e₂ hΓ s1 s2)

/-- A conversion at any type is one at another type of its left side. -/
theorem InjChain.retype (H : InjChain env) (henv : Ordered env) {Γ : List VExpr} {e₁ e₂ T S : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (h : Γ ⊢ e₁ ≡ e₂ : T) (hS : Γ ⊢ e₁ : S) : Γ ⊢ e₁ ≡ e₂ : S :=
  let ⟨_, d⟩ := H.uniq henv hΓ h.symm hS
  .defeqDF d h

theorem InjChain.sort_inv' (H : InjChain env) (henv : Ordered env) {Γ : List VExpr} {u v : VLevel}
    (hΓ : OnCtx Γ (env.IsType U)) (h : env.IsDefEqU U Γ (.sort u) (.sort v)) : u ≈ v :=
  let ⟨_, h⟩ := h
  have w := h.sort_inv_l henv
  H.sort_inv hΓ (.one (H.retype henv hΓ h (.sortDF w w rfl)))

theorem InjChain.sort_forallE_inv' (H : InjChain env) (henv : Ordered env) {Γ : List VExpr} {u : VLevel}
    {A B : VExpr} (hΓ : OnCtx Γ (env.IsType U)) : ¬env.IsDefEqU U Γ (.sort u) (.forallE A B) :=
  fun ⟨_, h⟩ =>
    have w := h.sort_inv_l henv
    H.sort_forallE_inv hΓ (.one (H.retype henv hΓ h (.sortDF w w rfl)))

/-- Upstream's `IsDefEqU.forallE_inv`. -/
theorem InjChain.forallE_inv' (H : InjChain env) (henv : Ordered env) {Γ : List VExpr} {A A' B B' : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (h : env.IsDefEqU U Γ (.forallE A B) (.forallE A' B')) :
    (∃ u, Γ ⊢ A ≡ A' : .sort u) ∧ ∃ u, A::Γ ⊢ B ≡ B' : .sort u := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, s⟩ := (h.strong henv hΓ).hasType'.1.stratify
  obtain ⟨_, _, s, _⟩ := s.peel
  cases s with | forallE _ _ a3 a4 =>
  have hΓ' : OnCtx (A::Γ) (env.IsType U) := ⟨hΓ, _, a3.hasType⟩
  obtain ⟨c1, c2⟩ := H.forallE_inv hΓ (.one (H.retype henv hΓ h (.forallEDF a3.hasType a4.hasType)))
  exact ⟨H.collapse henv hΓ c1, H.collapse henv hΓ' c2⟩

/-- Upstream's open lemmas give the chain form: the two interfaces are equivalent. -/
theorem InjFacts.collapse (H : InjFacts env) (henv : Ordered env) {Γ : List VExpr} {A B : VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) (C : TyChain env U Γ A B) : ∃ u, Γ ⊢ A ≡ B : .sort u := by
  induction C with
  | one h => exact ⟨_, h⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨u, d1⟩ := ih1
    obtain ⟨v, d2⟩ := ih2
    obtain ⟨_, s⟩ := H.uniq henv hΓ d1.hasType.2 d2.hasType.1
    have e : u ≈ v := H.sort_inv hΓ ⟨_, s⟩
    exact ⟨u, d1.trans (.defeqDF (.sortDF (d2.sort_r henv hΓ) (d1.sort_r henv hΓ) e.symm) d2)⟩

theorem InjFacts.toChain (H : InjFacts env) (henv : Ordered env) : InjChain env where
  sort_inv hΓ C := let ⟨_, d⟩ := H.collapse henv hΓ C; H.sort_inv hΓ ⟨_, d⟩
  sort_forallE_inv hΓ C := let ⟨_, d⟩ := H.collapse henv hΓ C; H.sort_forallE_inv hΓ ⟨_, d⟩
  forallE_inv hΓ C :=
    let ⟨_, d⟩ := H.collapse henv hΓ C
    let ⟨⟨_, a⟩, _, b⟩ := H.forallE_inv henv hΓ ⟨_, d⟩
    ⟨.one a, .one b⟩

end VEnv
end Lean4Lean

