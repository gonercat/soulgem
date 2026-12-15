import Soulgem.SpecK.Sound

/-! # `inferK` and `whnfK` are monotone in the constants' types

The sweep's environment reads a definition's type lazily (`Sweep.Lazy`, `trF`), which may give no result where the walk's
environment has the exact type. A result the sweep's `typeOf` supports is the walk's: `inferK`, `whnfK` with a larger
`typeOf` (every `some` kept) return the same. -/

namespace Soulgem.SpecK
open Lean Lean4Lean Soulgem Soulgem.Spec

theorem inferW_monoT {w w' : List Expr → Expr → Option Expr} (hw : ∀ Γ e, OLe (w Γ e) (w' Γ e))
    (small : Name → Bool) {typeOf typeOf' : Name → Option (List Name × Expr)}
    (hT : ∀ c, OLe (typeOf c) (typeOf' c)) (site : Name → Option (Name × Nat × Nat)) :
    ∀ (n : Nat) Γ e, OLe (inferW w small typeOf site n Γ e) (inferW w' small typeOf' site n Γ e) := by
  intro n
  induction n with
  | zero => intro Γ e; exact OLe.none' _
  | succ n ih =>
    intro Γ e
    have hm1 := ih
    have hm2 := hw
    have hm3 := asSort_mono hw
    have hm4 := instParamsK_mono hw
    have hm5 := fieldTypeK_mono hw
    have hm6 := hT
    cases e with
    | lit l => cases l <;> exact OLe.refl _
    | _ => first | (simp only [inferW]; omono) | exact OLe.none' _

theorem whnfAt_monoT {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : ∀ c, OLe (typeOf c) (typeOf' c))
    {site : Name → Option (Name × Nat × Nat)} :
    ∀ (d n : Nat) Γ e, OLe (whnfAt look kv typeOf site d n Γ e) (whnfAt look kv typeOf' site d n Γ e) := by
  intro d
  induction d with
  | zero => intro n Γ e; exact OLe.refl _
  | succ d ih =>
    intro n Γ e
    exact whnfS_mono (fun Γ e => inferW_monoT (ih n) _ hT _ n Γ e) (Nat.le_refl n) Γ e

theorem whnfK_monoT {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : ∀ c, OLe (typeOf c) (typeOf' c))
    {site : Name → Option (Name × Nat × Nat)} (n : Nat) (Γ : List Expr) (e : Expr) :
    OLe (whnfK look kv typeOf site n Γ e) (whnfK look kv typeOf' site n Γ e) :=
  whnfAt_monoT hT n n Γ e

theorem inferK_monoT {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : ∀ c, OLe (typeOf c) (typeOf' c))
    {site : Name → Option (Name × Nat × Nat)} (n : Nat) (Γ : List Expr) (e : Expr) :
    OLe (inferK look kv typeOf site n Γ e) (inferK look kv typeOf' site n Γ e) :=
  inferW_monoT (whnfK_monoT hT n) _ hT _ n Γ e

/-- `trGo` with a larger `typeOf` that agrees on which literal constants exist (`litImage` reads only those). -/
theorem trGo_monoT {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : ∀ c, OLe (typeOf c) (typeOf' c))
    (hl : ∀ s, (typeOf (litName s)).isSome = (typeOf' (litName s)).isSome ∧
      (typeOf (litNameQ s)).isSome = (typeOf' (litNameQ s)).isSome ∧
      (typeOf (litNameV s)).isSome = (typeOf' (litNameV s)).isSome)
    {rec : List RBlock} {Us : List Name} {n : Nat} {tr tr' : List Expr → Expr → Option VExpr}
    (htr : ∀ Γ e, OLe (tr Γ e) (tr' Γ e)) :
    ∀ Γ e, OLe (trGo look kv typeOf rec Us n tr Γ e) (trGo look kv typeOf' rec Us n tr' Γ e) := by
  intro Γ e
  induction e generalizing Γ with
  | app f a hm1 hm2 => simp only [trGo]; omono
  | lam _ t b _ hm1 hm2 => simp only [trGo]; omono
  | forallE _ t b _ hm1 hm2 => simp only [trGo]; omono
  | mdata _ e hm1 => simp only [trGo]; omono
  | letE _ t v b _ hm1 hm2 _ => have hm3 := htr; simp only [trGo]; omono
  | proj S i e hm1 =>
    have hm2 := htr; have hm3 := whnfK_monoT (look := look) (kv := kv) hT (site := siteInfo kv.core rec) n
    have hm4 := inferK_monoT (look := look) (kv := kv) hT (site := siteInfo kv.core rec) n
    simp only [trGo]; omono
  | lit l =>
    refine ⟨fun r h => ?_⟩
    simp only [trGo, Option.some.injEq] at h ⊢
    subst h
    cases l with
    | natVal m => rfl
    | strVal s =>
      obtain ⟨h1, h2, h3⟩ := hl s
      simp only [litImage, litRoot, h1, h2, h3]
  | _ => first | exact OLe.none' _ | (simp only [trGo]; omono)

theorem trF_monoT {look : Name → Option (List Name × Expr)} {kv : RecView}
    {typeOf typeOf' : Name → Option (List Name × Expr)} (hT : ∀ c, OLe (typeOf c) (typeOf' c))
    (hl : ∀ s, (typeOf (litName s)).isSome = (typeOf' (litName s)).isSome ∧
      (typeOf (litNameQ s)).isSome = (typeOf' (litNameQ s)).isSome ∧
      (typeOf (litNameV s)).isSome = (typeOf' (litNameV s)).isSome)
    {rec : List RBlock} {Us : List Name} :
    ∀ (n : Nat) Γ e, OLe (trF look kv typeOf rec Us n Γ e) (trF look kv typeOf' rec Us n Γ e) := by
  intro n
  induction n with
  | zero => intro Γ e; exact OLe.none' _
  | succ n ih => intro Γ e; exact trGo_monoT hT hl (ih) Γ e

end Soulgem.SpecK
