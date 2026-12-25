module

public import Soulgem.Theory.Blocks.TheBlocks

/-! Two blocks that read one record agree, except for the container instances, the forms, and the spelling of the indices. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {Φ : Table}

theorem pi_inj {ℓ a b : Nat} {Δ Δ' : Ctx ζ ℓ a b} {e e' : Expr ζ ℓ b} (h : Δ.pi e = Δ'.pi e') : Δ = Δ' ∧ e = e' := by
  induction Δ with
  | nil =>
    cases Δ' with
    | nil => exact ⟨rfl, h⟩
    | snoc Δ' A => exact absurd (Tele.le Δ') (by omega)
  | snoc Δ A ih =>
    cases Δ' with
    | nil => exact absurd (Tele.le Δ) (by omega)
    | snoc Δ' A' =>
      obtain ⟨rfl, h'⟩ := ih h
      cases h'
      exact ⟨rfl, rfl⟩

theorem apps_inj {ℓ n k : Nat} {f f' : Expr ζ ℓ n} {as as' : Fin k → Expr ζ ℓ n} (h : f.apps as = f'.apps as') :
    f = f' ∧ as = as' := by
  induction k with
  | zero => exact ⟨by simpa using h, funext fun i => i.elim0⟩
  | succ k ih =>
    rw [Expr.apps_last, Expr.apps_last] at h
    injection h with _ h1 h2
    obtain ⟨rfl, h3⟩ := ih h1
    refine ⟨rfl, funext fun i => ?_⟩
    cases i using Fin.lastCases with
    | last => exact h2
    | cast i => exact congrFun h3 i

theorem ofEntries_inj {ℓ n k : Nat} {ts ts' : (i : Fin k) → Expr ζ ℓ (n + i.val)}
    (h : Ctx.ofEntries ts = Ctx.ofEntries ts') : ts = ts' :=
  funext fun f => by rw [← Ctx.proj_ofEntries ts f, h, Ctx.proj_ofEntries]

theorem TypeEq.pi_result {ℓ n m : Nat} {E : Env ζ} (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} {Δ Δ' : Ctx ζ ℓ n m} {X X' : Expr ζ ℓ m}
    (hok : E[Γ ++ Δ] ⊢ ok) (h : E[Γ] ⊢ Δ.pi X ≡ Δ'.pi X' typ) : E[Γ ++ Δ] ⊢ X ≡ X' typ := by
  induction Δ with
  | nil =>
    cases Δ' with
    | nil => exact h
    | snoc Δ' A => exact absurd (Tele.le Δ') (by omega)
  | snoc Δ A ih =>
    cases Δ' with
    | nil => exact absurd (Tele.le Δ) (by omega)
    | snoc Δ' A' =>
      have hok' : E[Γ ++ Δ] ⊢ ok := match hok with | .snoc h _ => h
      exact ((ih hok' h).forallE_inj hE hok').2.1

theorem TypeEq.defeq {ℓ n : Nat} {E : Env ζ} (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {A B : Expr ζ ℓ n}
    (h : E[Γ] ⊢ A ≡ B typ) : ∃ u, E[Γ] ⊢ A ≡ B : .sort u := by
  induction h with
  | single h => exact h
  | tail _ h ih =>
    obtain ⟨u, h1⟩ := ih
    obtain ⟨v, h2⟩ := h
    obtain rfl := (Defeq.uniqTy hE hΓ h1.right h2.left).sort_inj hE hΓ
    exact ⟨u, h1.trans h2⟩

theorem TeleEq.ofTypes {ℓ n k : Nat} {E : Env ζ} {Γ : Ctx ζ ℓ 0 n} {ts₁ ts₂ : Fin k → Expr ζ ℓ n}
    (h : ∀ i, ∃ u, E[Γ] ⊢ ts₁ i ≡ ts₂ i : .sort u) : TeleEq E Γ (Ctx.ofTypes ts₁) (Ctx.ofTypes ts₂) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have ⟨v, ht⟩ := h (Fin.last k)
    have ht := ht.wkN (Δ := Ctx.ofTypes fun i => ts₁ i.castSucc)
    simp at ht
    exact .snoc (ih fun i => h i.castSucc) ⟨v, ht⟩

theorem TeleWF.refl_eq {ℓ n m : Nat} {E : Env ζ} {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}
    (h : TeleWF E P Γ Δ) : TeleEq E Γ Δ Δ := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih =>
    obtain ⟨u, _, ht⟩ := h
    exact .snoc ih ⟨u, ht⟩

theorem theBlocks_some {E : Env ζ} {pl c b x} (h : Reads Φ E pl c b x) (hw : InductiveWF E x.2) :
    ∃ y, (theBlocks Φ).entry E pl c b = some y ∧ Reads Φ E pl c b y ∧ InductiveWF E y.2 := by
  have h' : ∃ x, Reads Φ E pl c b x ∧ InductiveWF E x.2 := ⟨x, h, hw⟩
  have := Classical.choose_spec h'
  exact ⟨_, dite_eq_left h', this⟩

end Soulgem
