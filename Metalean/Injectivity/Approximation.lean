/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Telescope

@[expose] public noncomputable section

namespace Metalean

open OmegaCompletePartialOrder

variable {ζ : Sigs} {ℓ n m k p : Nat}

structure Approximates (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (r : Evaluation ζ ℓ n)
    (Γ : Ctx ζ ℓ 0 m) (a b : Expr ζ ℓ m) : Prop where
  le : ∀ {k} (ψ : Subst ζ ℓ m k) (σ : Subst ζ ℓ k n) (ρ : Val ζ ℓ n k) {τ : Subst ζ ℓ m n},
    let xs := fun i => eval E Δ (ψ i) σ ρ
    Related E Δ Γ (ψ.comp σ) τ xs →
    r k (a.subst ψ) σ ρ ≤ eval E Δ b τ xs ∧ r k (b.subst ψ) σ ρ ≤ eval E Δ a τ xs

variable {E : Env ζ} {Δ : Ctx ζ ℓ 0 n} {r r₁ r₂ : Evaluation ζ ℓ n}
  {Γ : Ctx ζ ℓ 0 m} {Θ : Ctx ζ ℓ 0 p} {a b A A₁ A₂ : Expr ζ ℓ m}

theorem Judgment.approximates (h : Judgment E Δ Γ a b A) (hr : r ≤ fun _ => eval E Δ) :
    Approximates E Δ r Γ a b := by
  constructor
  intro k ψ σ ρ τ xs w
  exact ⟨le_of_le_of_eq (hr _ _ σ ρ) ((eval_subst E Δ a ψ σ ρ).trans (h.agrees w)),
    le_of_le_of_eq (hr _ _ σ ρ) ((eval_subst E Δ b ψ σ ρ).trans (h.symm.agrees w))⟩

namespace Approximates

theorem agrees {σ τ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}
    (h : Approximates E Δ (fun _ => eval E Δ) Γ a b) (w : Related E Δ Γ σ τ ρ) :
    eval E Δ a σ ρ = eval E Δ b τ ρ := by
  apply le_antisymm
  · simpa using (h.le Subst.id σ ρ (by simpa using w)).1
  · simpa using (h.le Subst.id τ ρ (by simpa using w.symm)).2

private theorem family_le {τ : Subst ζ ℓ m n} {ψ : Subst ζ ℓ m k} {σ : Subst ζ ℓ k n}
    {ρ : Val ζ ℓ n k} {b₁ b₂ : Expr ζ ℓ (m + 1)} {u : Level ℓ}
    (hA : Judgment E Δ Γ A A (.sort u)) (hb : Approximates E Δ r (Γ.snoc A) b₁ b₂)
    (w : Related E Δ Γ (ψ.comp σ) τ (fun i => eval E Δ (ψ i) σ ρ)) :
    let T := typeName E Δ (A.subst (ψ.comp σ))
    let a := eval E Δ A (ψ.comp σ) (fun i => eval E Δ (ψ i) σ ρ)
    let f (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
      fun t => .ofFun fun x => r _ (b.subst ψ.lift) (σ.extend t) (Fin.snoc ρ x)
    let g (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
      fun t => .ofFun fun x => eval E Δ b (τ.extend t) (Fin.snoc (fun i => eval E Δ (ψ i) σ ρ) x)
    family E Δ T a (f b₁) ≤ family E Δ T a (g b₂) ∧
      family E Δ T a (f b₂) ≤ family E Δ T a (g b₁) := by
  intro T a f g
  have hbody (t : Expr ζ ℓ n) (d : V ζ ℓ n) :
      family E Δ T a (f b₁) t d ≤ family E Δ T a (g b₂) t d ∧
      family E Δ T a (f b₂) t d ≤ family E Δ T a (g b₁) t d := by
    by_cases ht : E[Δ] ⊢ t : T
    · have hn := eq_name ht
      have hv := w.projected hA hn.right (name_eq (IsType.typeEq ht.regular) hn).symm d
      let y := name E Δ T t
      let x := project E Δ y (a, d)
      have h := hb.le ψ.lift (σ.extend y) (Fin.snoc ρ x) (by
        rw [Subst.lift_comp_extend, lift_valuation]
        exact hv)
      rw [lift_valuation] at h
      simpa [family, bind, ht] using! h
    · simp [family, bind, ht]
  exact ⟨fun t d => (hbody t d).1, fun t d => (hbody t d).2⟩

theorem lambda {u : Level ℓ} {b₁ b₂ : Expr ζ ℓ (m + 1)}
    (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hA₁ : Judgment E Δ Γ A A₁ (.sort u)) (hA₂ : Judgment E Δ Γ A A₂ (.sort u))
    (hb : Approximates E Δ r (Γ.snoc A) b₁ b₂) :
    Approximates E Δ r Γ (.lam A₁ b₁) (.lam A₂ b₂) := by
  constructor
  intro k ψ σ ρ τ xs w
  let T := typeName E Δ (A.subst (ψ.comp σ))
  let a := eval E Δ A (ψ.comp σ) xs
  let f (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
    fun t => .ofFun fun x => r _ (b.subst ψ.lift) (σ.extend t) (Fin.snoc ρ x)
  let g (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
    fun t => .ofFun fun x => eval E Δ b (τ.extend t) (Fin.snoc xs x)
  have hle {C B : Expr ζ ℓ m} {b c : Expr ζ ℓ (m + 1)}
      (h₁ : Judgment E Δ Γ A C (.sort u)) (h₂ : Judgment E Δ Γ A B (.sort u))
      (h : family E Δ T a (f b) ≤ family E Δ T a (g c)) :
      r k ((Expr.lam C b).subst ψ) σ ρ ≤ eval E Δ (.lam B c) τ xs := by
    refine le_trans (hr _ _ σ ρ) ?_
    rw [eval_lam, body, ← typeName_eq (w.type h₂.eq), ← h₂.agrees w]
    simp only [evalStep, ContinuousHom.ofFun_apply, Expr.subst, evaluate, Expr.subst_subst,
      ← typeName_eq (w.left.refl.type h₁.eq)]
    have ha := (eval_subst E Δ C ψ σ ρ).trans (h₁.agrees w.left.refl).symm
    have hm : ωScottContinuous (fun y => lam T (family E Δ T y (f b))) := by scott
    exact le_trans (hm.monotone (le_of_le_of_eq (he _ _ σ ρ) ha)) ((ωScottContinuous_lam T).monotone h)
  have ⟨hb₁, hb₂⟩ := family_le hA₁.left hb w
  exact ⟨hle hA₁ hA₂ hb₁, hle hA₂ hA₁ hb₂⟩

theorem forallE {u v : Level ℓ} {b₁ b₂ : Expr ζ ℓ (m + 1)}
    (hr : r ≤ evalStep E Δ r) (he : r ≤ fun _ => eval E Δ)
    (hA : Judgment E Δ Γ A₁ A₂ (.sort u))
    (hB : E[Γ.snoc A₁] ⊢ b₁ ≡ b₂ : .sort v)
    (hb : Approximates E Δ r (Γ.snoc A₁) b₁ b₂) :
    Approximates E Δ r Γ (.forallE A₁ b₁) (.forallE A₂ b₂) := by
  constructor
  intro k ψ σ ρ τ xs w
  let T := typeName E Δ (A₁.subst (ψ.comp σ))
  let U := typeName E (Δ.snoc T) (b₁.subst (ψ.comp σ).lift)
  let a := eval E Δ A₁ (ψ.comp σ) xs
  let f (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
    fun t => .ofFun fun x => r _ (b.subst ψ.lift) (σ.extend t) (Fin.snoc ρ x)
  let g (b : Expr ζ ℓ (m + 1)) : Body ζ ℓ n :=
    fun t => .ofFun fun x => eval E Δ b (τ.extend t) (Fin.snoc xs x)
  have hn {ξ : Subst ζ ℓ m n} {b : Expr ζ ℓ (m + 1)}
      (w' : Related E Δ Γ (ψ.comp σ) ξ xs) (hb : E[Γ.snoc A₁] ⊢ b₁ ≡ b : .sort v) :
      typeName E (Δ.snoc (typeName E Δ (A₁.subst (ψ.comp σ)))) (b.subst ξ.lift) = U := by
    have ht : E[Γ] ⊢ A₁ typ := ⟨_, hA.eq.left⟩
    have hd := hb.substitution_congr (.snoc w'.left.source ht) (w'.eq.lift ht)
    exact (typeName_eq ((eq_typeName (w'.type hA.eq).left).snocConvTy (.ofDefEq hd))).symm
  have hle {A B : Expr ζ ℓ m} {b c : Expr ζ ℓ (m + 1)}
      (h₁ : Judgment E Δ Γ A₁ A (.sort u)) (h₂ : Judgment E Δ Γ A₁ B (.sort u))
      (hb₁ : E[Γ.snoc A₁] ⊢ b₁ ≡ b : .sort v) (hb₂ : E[Γ.snoc A₁] ⊢ b₁ ≡ c : .sort v)
      (h : family E Δ T a (f b) ≤ family E Δ T a (g c)) :
      r k ((Expr.forallE A b).subst ψ) σ ρ ≤ eval E Δ (.forallE B c) τ xs := by
    refine le_trans (hr _ _ σ ρ) ?_
    rw [eval_pi, body, ← typeName_eq (w.type h₂.eq), ← h₂.agrees w]
    simp only [evalStep, ContinuousHom.ofFun_apply, Expr.subst, evaluate, Expr.subst_subst,
      Subst.lift_comp, ← typeName_eq (w.left.refl.type h₁.eq), hn w.left.refl hb₁, hn w hb₂]
    have ha := (eval_subst E Δ A ψ σ ρ).trans (h₁.agrees w.left.refl).symm
    have hm : ωScottContinuous (fun y => pi T U y (family E Δ T y (f b))) := by scott
    have hp : ωScottContinuous (pi T U a) := by scott
    exact le_trans (hm.monotone (le_of_le_of_eq (he _ _ σ ρ) ha)) (hp.monotone h)
  have ⟨hb₁, hb₂⟩ := family_le hA.left hb w
  exact ⟨hle hA.left hA hB.left hB hb₁, hle hA hA.left hB hB.left hb₂⟩

end Approximates

end Metalean
