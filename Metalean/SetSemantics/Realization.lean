/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.SetSemantics.Denotation
public import Metalean.Typing.Env.Defs

@[expose] public section

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

section

variable {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}
  {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Slots n} {e₁ e₂ e₃ t : Expr ζ ℓ n}

def SemCtx (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat)
    (γ : Slots n) (Γ : Ctx ζ ℓ 0 n) : Prop :=
  Domains.Fits (fun i xs => ε[ν; xs]⟦Γ.entry (Nat.zero_le i.val) i.isLt⟧) γ

notation:65 ε:max "[" ν "]" " ⊨ " γ " : " Γ:lead => SemCtx ε ν γ Γ

theorem SemCtx.nil {γ : Slots 0} : ε[ν] ⊨ γ : #t[] := nofun

theorem SemCtx.snoc {t : Expr ζ ℓ n} {x : ZFSet}
    (hΓ : ε[ν] ⊨ γ : Γ) (hx : x ∈ ε[ν; γ]⟦t⟧) :
    ε[ν] ⊨ γ.snoc x : Γ.snoc t := by
  apply Domains.Fits.snoc
  · intro i
    simp only [Fin.init, Ctx.entry_snoc_of_lt _ _ _ _ i.isLt]
    exact hΓ i
  · simpa using hx

theorem SemCtx.get (hΓ : ε[ν] ⊨ γ : Γ) (v : Var n) :
    γ v ∈ ε[ν; γ]⟦Γ.get v⟧ := by
  rw [Ctx.get_eq_entry_rename Γ v v.val v.isLt rfl, Expr.denote_rename]
  exact hΓ v

structure SemDefeq (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) (γ : Slots n)
    (e₁ e₂ t : Expr ζ ℓ n) : Prop where
  eq : ε[ν; γ]⟦e₁⟧ = ε[ν; γ]⟦e₂⟧
  mem : ε[ν; γ]⟦e₁⟧ ∈ ε[ν; γ]⟦t⟧

notation:65 ε:max "[" ν "; " γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ν γ e₁ e₂ t
notation:65 ε:max "[" γ "]" " ⊨ " e₁ " ≡ " e₂ " : " t:lead => SemDefeq ε ![] γ e₁ e₂ t

namespace SemDefeq

theorem symm :
    ε[ν; γ] ⊨ e₁ ≡ e₂ : t →
    ε[ν; γ] ⊨ e₂ ≡ e₁ : t
  | ⟨heq, hmem⟩ => ⟨heq.symm, heq ▸ hmem⟩

theorem trans :
    ε[ν; γ] ⊨ e₁ ≡ e₂ : t →
    ε[ν; γ] ⊨ e₂ ≡ e₃ : t →
    ε[ν; γ] ⊨ e₁ ≡ e₃ : t
  | ⟨heq₁, hmem₁⟩, ⟨heq₂, _⟩ => ⟨heq₁.trans heq₂, hmem₁⟩

end SemDefeq

def SemSound (E : Env ζ) (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) : Prop :=
  ∀ {n} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ t}, E[Γ] ⊢ e₁ ≡ e₂ : t →
  ∀ γ, ε[ν] ⊨ γ : Γ → ε[ν; γ] ⊨ e₁ ≡ e₂ : t

end

variable {ζ : Sigs} {ℓ : Nat}
  {ε : SemEnv ζ ℓ} {ν : Param ℓ → Nat}
  {a k : Nat} {Γ : Ctx ζ ℓ 0 a}

/-- The domains of a telescope at given values of the variables before it. -/
noncomputable def Ctx.doms (ε : SemEnv ζ ℓ) (ν : Param ℓ → Nat) (Δ : Ctx ζ ℓ a (a + k)) (γ : Slots a) :
    Domains k :=
  fun i xs => ε[ν; Fin.append γ xs]⟦Δ.proj i⟧

theorem Ctx.doms_init (Δ : Ctx ζ ℓ a (a + k)) (t : Expr ζ ℓ (a + k)) (γ : Slots a) :
    Fin.init (Ctx.doms ε ν (Δ.snoc t) γ) = Ctx.doms ε ν Δ γ := by
  funext i xs
  simp [Ctx.doms, Fin.init]

theorem semCtx_snoc {t : Expr ζ ℓ a} {γ : Slots a} {x : ZFSet} :
    ε[ν] ⊨ γ.snoc x : Γ.snoc t ↔ ε[ν] ⊨ γ : Γ ∧ x ∈ ε[ν; γ]⟦t⟧ := by
  refine ⟨fun h => ⟨fun i => ?_, ?_⟩, fun h => h.1.snoc h.2⟩
  · have hi := h i.castSucc
    simp only [Slots.snoc, Fin.snoc_castSucc] at hi
    rw [Ctx.entry_snoc_of_lt _ _ _ _ i.isLt] at hi
    have e : (fun j : Fin i.val => Fin.snoc γ x (Fin.castLE (Nat.le_of_lt i.castSucc.isLt) j)) =
        fun j => γ (Fin.castLE i.isLt.le j) :=
      funext fun j => Fin.snoc_castSucc γ x (Fin.castLE i.isLt.le j)
    exact e ▸ hi
  · simpa [Slots.snoc] using h.get (Fin.last a)

theorem semCtx_append {Δ : Ctx ζ ℓ a (a + k)} {γ : Slots a} {xs : Slots k} :
    ε[ν] ⊨ Fin.append γ xs : (Γ ++ Δ) ↔ ε[ν] ⊨ γ : Γ ∧ (Ctx.doms ε ν Δ γ).Fits xs := by
  induction Δ using Tele.addInduction with
  | nil => exact ⟨fun h => ⟨by simpa using h, fun i => i.elim0⟩, fun h => by simpa using h.1⟩
  | snoc k Δ t ih =>
    rw [← Fin.snoc_init_self xs, Fin.append_snoc]
    refine semCtx_snoc.trans ((and_congr_left' ih).trans ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩)
    · refine Domains.Fits.snoc (by rwa [Ctx.doms_init]) ?_
      simpa [Ctx.doms] using h₃
    · have hi := h₂.init
      have hl := h₂.last
      simp only [Fin.init_snoc, Fin.snoc_last] at hi hl
      rw [Ctx.doms_init] at hi
      exact ⟨⟨h₁, hi⟩, by simpa [Ctx.doms] using hl⟩

theorem semCtx_iff_get {γ : Slots a} : ε[ν] ⊨ γ : Γ ↔ ∀ v, γ v ∈ ε[ν; γ]⟦Γ.get v⟧ := by
  refine ⟨fun h v => h.get v, fun h v => ?_⟩
  have := h v
  rw [Ctx.get_eq_entry_rename Γ v v.val v.isLt rfl, Expr.denote_rename] at this
  exact this

theorem Ctx.denote_foldr (Δ : Ctx ζ ℓ a (a + k)) (K : {n : Nat} → Expr ζ ℓ n → Expr ζ ℓ (n + 1) → Expr ζ ℓ n)
    (F : ZFSet → (ZFSet → ZFSet) → ZFSet)
    (hK : ∀ {n} (γ : Slots n) t e, ε[ν; γ]⟦K t e⟧ = F ε[ν; γ]⟦t⟧ fun x => ε[ν; γ.snoc x]⟦e⟧)
    (γ : Slots a) (e : Expr ζ ℓ (a + k)) :
    ε[ν; γ]⟦Tele.foldr K e Δ⟧ = (Ctx.doms ε ν Δ γ).fold F fun xs => ε[ν; Fin.append γ xs]⟦e⟧ := by
  induction Δ using Tele.addInduction with
  | nil =>
    change ε[ν; γ]⟦e⟧ = ε[ν; Fin.append γ ![]]⟦e⟧
    simp
  | snoc k Δ t ih =>
    refine (ih (K t e)).trans ?_
    simp only [Domains.fold, Ctx.doms_init]
    congr 1
    funext xs
    rw [hK]
    simp [Ctx.doms, Fin.append_snoc, Slots.snoc]

theorem Ctx.denote_pi (Δ : Ctx ζ ℓ a (a + k)) (γ : Slots a) (e : Expr ζ ℓ (a + k)) :
    ε[ν; γ]⟦Δ.pi e⟧ = (Ctx.doms ε ν Δ γ).fold Aczel.pi fun xs => ε[ν; Fin.append γ xs]⟦e⟧ :=
  Ctx.denote_foldr Δ Expr.forallE Aczel.pi (fun _ _ _ => rfl) γ e

theorem Ctx.denote_lam (Δ : Ctx ζ ℓ a (a + k)) (γ : Slots a) (e : Expr ζ ℓ (a + k)) :
    ε[ν; γ]⟦Δ.lam e⟧ = (Ctx.doms ε ν Δ γ).fold Aczel.lam fun xs => ε[ν; Fin.append γ xs]⟦e⟧ :=
  Ctx.denote_foldr Δ Expr.lam Aczel.lam (fun _ _ _ => rfl) γ e

theorem Ctx.doms_substN {n : Nat} (σ : Subst ζ ℓ a n) (Δ : Ctx ζ ℓ a (a + k)) (γ : Slots n) :
    Ctx.doms ε ν (Δ.substN σ k) γ = Ctx.doms ε ν Δ (ε[ν; γ]⟦σ ·⟧) := by
  funext i xs
  rw [Ctx.doms, Ctx.proj_substN, Expr.denote_substLiftN_append]
  rfl

theorem Ctx.doms_instL {ℓ' : Nat} {ε : SemEnv ζ ℓ'} {ν : Param ℓ' → Nat} (us : Param ℓ → Level ℓ')
    (Δ : Ctx ζ ℓ a (a + k)) (γ : Slots a) :
    Ctx.doms ε ν Δ{us} γ = Ctx.doms (ε.instL us) (Level.eval ν ∘ us) Δ γ := by
  funext i xs
  rw [Ctx.doms, Ctx.proj_instL, Expr.denote_instL]
  rfl

theorem Ctx.doms_map {ζ₁ ζ₂ : Sigs} {ε₁ : SemEnv ζ₁ ℓ} {ε₂ : SemEnv ζ₂ ℓ} (pre : Sigs.Prefix ζ₁ ζ₂)
    (hm : SemEnv.Agrees pre ε₁ ε₂) (Δ : Ctx ζ₁ ℓ a (a + k)) (γ : Slots a) :
    Ctx.doms ε₂ ν (Δ.map pre) γ = Ctx.doms ε₁ ν Δ γ := by
  funext i xs
  simp only [Ctx.doms]
  rw [← Ctx.map_proj, Expr.denote_map pre hm]

end Metalean
