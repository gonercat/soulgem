/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Pi

@[expose] public noncomputable section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k p : Nat} {Δ : Ctx ζ ℓ 0 n}
  {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

theorem eval_apps (f : Expr ζ ℓ m) (xs : Fin k → Expr ζ ℓ m) :
    eval E Δ (f.apps xs) σ ρ =
      apps (eval E Δ f σ ρ) (fun i => (xs i).subst σ) (fun i => eval E Δ (xs i) σ ρ) := by
  induction k with
  | zero => simp [apps]
  | succ k ih => simp [Expr.apps_last, eval_app, ih, apps_last, Fin.init_def]

theorem apps_lam (Θ : Ctx ζ ℓ m (m + k)) (e : Expr ζ ℓ (m + k))
    (ts us : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k)
    (h : ∀ i, let A := Θ.proj i
      let τ := Fin.append σ (fun j : Fin i.val => us (j.castLE i.isLt.le))
      let y := Fin.append ρ (fun j : Fin i.val => xs (j.castLE i.isLt.le))
      E[Δ] ⊢ ts i : A.subst τ ∧ name E Δ (A.subst τ) (ts i) = us i ∧
        project E Δ (us i) (eval E Δ A τ y, xs i) = xs i) :
    apps (eval E Δ (Θ.lam e) σ ρ) ts xs =
      eval E Δ e (Fin.append σ us) (Fin.append ρ xs) := by
  induction Θ using Tele.addInduction with
  | nil => simp [apps, Ctx.lam]
  | snoc k Θ A ih =>
    have ⟨ht, hn, hx⟩ := h (Fin.last k)
    have e' (j : Fin k) (h : k ≤ k + 1) : j.castLE h = j.castSucc := rfl
    simp [e', ← Fin.init_def] at ht hn hx
    have q := ih (.lam A e) (Fin.init ts) (Fin.init us) (Fin.init xs)
      (fun i => by simpa [Fin.init] using h i.castSucc)
    rw [← hn] at hx
    rw [apps_last, Ctx.lam, Tele.foldr_snoc, q, eval_lam, app_lam, body_apply ht hx, hn]
    simp [Subst.extend, ← Fin.append_snoc]

inductive Spine (σ : Subst ζ ℓ m n) (z : V ζ ℓ n) :
    {p : Nat} → Ctx ζ ℓ m p → Subst ζ ℓ p n → Subst ζ ℓ p n → V ζ ℓ n → V ζ ℓ n → Prop where
  | nil (τ : Subst ζ ℓ m n) : Spine σ z .nil σ τ z z
  | snoc {p : Nat} {Θ : Ctx ζ ℓ m p} {β γ : Subst ζ ℓ p n} {x y : V ζ ℓ n} (B : Expr ζ ℓ p)
    (a b : Expr ζ ℓ n) (d : V ζ ℓ n) :
    Spine σ z Θ β γ x y →
    Spine σ z (Θ.snoc B) (β.extend a) (γ.extend b) (app x a d) (app y b d)

variable {z x y : V ζ ℓ n} {β γ : Subst ζ ℓ p n}

theorem Spine.append {Θ : Ctx ζ ℓ m p} (h : Spine σ z Θ β γ x y)
    (Ξ : Ctx ζ ℓ p (p + k)) (ts us : Fin k → Expr ζ ℓ n) (xs : Val ζ ℓ n k) :
    Spine σ z (Θ ++ Ξ) (Fin.append β ts) (Fin.append γ us) (apps x ts xs) (apps y us xs) := by
  induction Ξ using Tele.addInduction with
  | nil => simpa [apps]
  | snoc k Ξ A ih =>
    have q := (ih (Fin.init ts) (Fin.init us) (Fin.init xs)).snoc A
      (ts (Fin.last k)) (us (Fin.last k)) (xs (Fin.last k))
    simp [Subst.extend, ← Fin.append_snoc] at q
    rwa [apps_last, apps_last]

theorem Spine.agree {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ m p}
    {t : Expr ζ ℓ n} {A : Expr ζ ℓ p} (s : Spine σ z Θ β γ x y)
    (h : E[Γ ++ Θ] ⊢ ok)
    (e : E[Δ] ⊢ β ≡ γ ⊣ Γ ++ Θ)
    (hf : project E Δ t (eval E Δ (Θ.pi A) σ ρ, z) = z) :
    x = y ∧ ∃ τ w u, E[Δ] ⊢ β ≡ τ ⊣ Γ ++ Θ ∧ project E Δ u (eval E Δ A τ w, x) = x := by
  induction s with
  | nil => exact ⟨rfl, σ, ρ, t, e.left, hf⟩
  | @snoc k Θ β γ x y B a b l s ih =>
    have .snoc hw hB := h
    have p : E[Δ] ⊢ β ≡ γ ⊣ Γ ++ Θ := by
      intro i
      simpa [Expr.wk_subst_extend] using e i.castSucc
    have ⟨eq, τ, w, u, d, f⟩ := ih (A := .forallE B A) hw p hf
    have g : E[Δ] ⊢ a ≡ b : B.subst β := by
      simpa [Expr.wk_subst_extend] using e (Fin.last k)
    have ad := hB.typeEq.substitution_congr hw d
    have bd := eq_typeName ad.right
    have g' := (ad.trans bd).conv g
    rw [eval_pi] at f
    have hf₁ := app_equation f g'.left l
    have hf₂ := app_equation f g'.right l
    dsimp only at hf₁ hf₂
    rw [← name_eq bd.right.typeEq g'] at hf₂
    refine ⟨by rw [← eq, hf₁, hf₂], ?_⟩
    have b := eq_name g'.left
    rw [hf₁]
    have hb := (name_eq bd.right.typeEq b).symm
    simp only [body, family, bind_typed _ b.right, hb,
      OmegaCompletePartialOrder.ContinuousHom.ofFun_apply, project_idempotent]
    exact ⟨_, _, _, d.extend ((ad.trans bd).symm.conv b), project_idempotent ..⟩

variable {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p} {Ξ : Ctx ζ ℓ m p}

def TeleJudgment (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (Γ : Ctx ζ ℓ 0 m) (Ξ : Ctx ζ ℓ m p) : Prop :=
  Ξ.Forall fun Φ A => ∃ u, Judgment E Δ (Γ ++ Φ) A A (.sort u)

theorem TeleJudgment.wf (h : TeleJudgment E Δ Γ Ξ) : TeleWF E (fun _ => True) Γ Ξ :=
  Tele.Forall.mono (fun _ ⟨u, ht⟩ => ⟨u, trivial, ht.eq⟩) h

theorem Context.substN {Ξ : Ctx ζ ℓ m (m + k)} {ψ : Subst ζ ℓ m p} (h : Context E Δ (Γ ++ Ξ))
    (j : ∀ i, Judgment E Δ Θ (ψ i) (ψ i) ((Γ.get i).subst ψ)) :
    TeleJudgment E Δ Θ (Ξ.substN ψ k) := by
  induction Ξ using Tele.addInduction with
  | nil => exact .nil
  | snoc k Ξ B ih =>
    have .snoc h ⟨u, hB⟩ := h
    have hw := Context.wf h
    have hΞ : TeleWF E (fun _ => True) Γ Ξ := by
      simpa using hw.teleWF.of_append.2
    exact .snoc (ih h) ⟨u, hB.substitution hw (Judgment.liftN hΞ j)⟩

theorem TeleJudgment.related {ξ ψ : Subst ζ ℓ p n} {x : Val ζ ℓ n p}
    (h : TeleJudgment E Δ Γ Ξ) (v : Admissible E Δ (Γ ++ Ξ) ξ x)
    (e : E[Δ] ⊢ ξ ≡ ψ ⊣ Γ ++ Ξ)
    (w : Related E Δ Γ (fun i => ξ (i.castLE Ξ.le)) (fun i => ψ (i.castLE Ξ.le))
      (fun i => x (i.castLE Ξ.le))) :
    Related E Δ (Γ ++ Ξ) ξ ψ x := by
  induction h with
  | nil => exact w
  | snoc _ ht ih =>
    have ⟨_, hB⟩ := ht
    exact v.related_snoc hB e (ih v.wk_comp e.wk_comp w)

theorem TeleJudgment.apps_lam {Ξ : Ctx ζ ℓ m (m + k)} (h : TeleJudgment E Δ Γ Ξ)
    {a : Expr ζ ℓ (m + k)} {ts : Subst ζ ℓ k n} {xs : Val ζ ℓ n k}
    (j : ∀ {σ τ ρ}, Related E Δ (Γ ++ Ξ) σ τ ρ → eval E Δ a σ ρ = eval E Δ a τ ρ)
    (v : Admissible E Δ (Γ ++ Ξ) (Fin.append σ ts) (Fin.append ρ xs)) :
    apps (eval E Δ (Ξ.lam a) σ ρ) ts xs =
      eval E Δ a (Fin.append σ ts) (Fin.append ρ xs) := by
  induction Ξ using Tele.addInduction with
  | nil => simp [apps, Ctx.lam]
  | snoc k Ξ B ih =>
    have .snoc h ⟨_, hB⟩ := h
    cases ts using Fin.snocCases
    cases xs using Fin.snocCases
    simp only [apps_last, Fin.init_snoc, Fin.snoc_last, Ctx.lam, Tele.foldr_snoc]
    rw [Fin.append_snoc, ← Subst.extend, Fin.append_snoc] at v ⊢
    have v' := v.wk_comp
    have ht := v.typed (Fin.last (m + k))
    have hf := v.fixed (Fin.last (m + k))
    simp [Expr.wk_subst_extend, eval_wk] at v' ht hf
    have q := ih h (fun w => by
      rw [eval_lam, eval_lam, typeName_eq (w.type hB.eq), body_agrees w hB j]) v'
    rw [q, eval_lam, app_lam, body_apply ht hf]
    exact (j (v'.refl.extend hB (eq_name ht) hf)).symm

end Metalean
