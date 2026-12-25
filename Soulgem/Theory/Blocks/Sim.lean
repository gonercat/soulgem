module

public import Soulgem.Theory.Blocks.RecType
public import Soulgem.Checker.Blocks.BlockTerm

/-! Terms that differ in the annotations `outParam`, `semiOutParam`, `optParam` and `autoParam`. -/

@[expose] public section

namespace Soulgem

open Metalean

variable {ζ : Sigs} {ℓ n m : Nat} {E : Env ζ} {I : Interp ζ ℓ} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n}

structure Annots (E : Env ζ) (I : Interp ζ ℓ) (A : Name → Nat → Prop) : Prop where
  one : ∀ c us e, A c 1 → I.const c us = some e → ∃ X T, E[.nil] ⊢ e ≡ .lam X (.var (Fin.last 0)) : T
  two : ∀ c us e, A c 2 → I.const c us = some e → ∃ X Y T, E[.nil] ⊢ e ≡ .lam X (.lam Y (.var (Fin.castSucc (Fin.last 0)))) : T

theorem beta_to (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {f X a T : Expr ζ ℓ n} {b : Expr ζ ℓ (n + 1)} {F}
    (h : E[Γ] ⊢ f ≡ .lam X b : F) (hT : E[Γ] ⊢ .app f a : T) : E[Γ] ⊢ .app f a ≡ b.inst a : T := by
  obtain ⟨_, _, hf, ha, ht⟩ := hT.app_inv
  have h1 := ht.symm.conv ((h.retype hE hΓ hf).app ha)
  exact h1.trans (WHRed.beta_defeq hE hΓ h1.right)

theorem id_beta {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) (a : Expr ζ ℓ n) :
    ((Expr.var (Fin.last m) : Expr ζ ℓ (m + 1)).rename ρ.lift).inst a = a := by
  simp only [Expr.inst, Expr.rename, Expr.subst, Ren.lift_last, Subst.extend_last]

theorem fst_beta {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) (a d : Expr ζ ℓ n) :
    (((Expr.var (Fin.last m).castSucc : Expr ζ ℓ (m + 2)).rename ρ.lift.lift).subst
      (Subst.id.extend a).lift).inst d = a := by
  simp only [Expr.rename, Expr.subst, Ren.lift_castSucc, Ren.lift_last, Subst.lift_castSucc,
    Subst.extend_last]
  simp

theorem Sim.go {A : Name → Nat → Prop} (hE : EnvWF E) (hA : Annots E I A) {t u : Tree} (h : Sim A t u) :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {v : Val ζ ℓ n} {bv} {e T : Expr ζ ℓ n}, E[Γ] ⊢ ok → go I v bv t = some e → E[Γ] ⊢ e : T →
      ∃ e', go I v bv u = some e' ∧ E[Γ] ⊢ e ≡ e' : T := by
  induction h with
  | refl t => exact fun _ h hT => ⟨_, h, hT⟩
  | sort h1 =>
    intro n Γ v bv e T hΓ h hT
    simp only [Soulgem.go, Option.some.injEq] at h
    subst h
    exact ⟨_, by simp only [Soulgem.go, h1]; rfl, by rw [← h1]; exact hT⟩
  | const h1 =>
    intro n Γ v bv e T hΓ h hT
    exact ⟨e, by simpa only [Soulgem.go, h1] using h, hT⟩
  | proj _ ih =>
    intro n Γ v bv e T hΓ h hT
    simp only [Soulgem.go, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h1, a', h2, rfl⟩ := h
    obtain ⟨X, ha⟩ : ∃ X, E[Γ] ⊢ a' : X := by
      cases hT.generation with
      | proj _ _ _ _ _ _ _ hm => exact ⟨_, hm.right⟩
    obtain ⟨a₂, e1, e2⟩ := ih hΓ h2 ha
    exact ⟨_, by simp only [Soulgem.go, h1, e1]; rfl, Defeq.proj_congr_defeq hE hT fun hT' => e2.retype hE hΓ hT'⟩
  | @letE a a' w w₂ b b' _ hw₂ _ iha ihb =>
    intro n Γ v bv e T hΓ h hT
    simp only [Soulgem.go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A₁, h1, w', h2, b₁, h3, rfl⟩ := h
    obtain ⟨R, ⟨_, hA'⟩, hw, hb, hR⟩ := hT.letE_inv
    obtain ⟨A₂, e1, e2⟩ := iha hΓ h1 hA'
    have hs (t : Tree) : Soulgem.go I v (w' :: bv) t = (Soulgem.go I v.up (upBv bv) t).map (·.inst w') := by
      have := go_subst I t v.up (upBv bv) (Subst.id.extend w')
      have h4 : v.up.sub (Subst.id.extend w') = v := by
        funext x
        cases h5 : v x <;> simp [Val.sub, Val.up, h5, Expr.wk_subst_extend, -Expr.rename_rename]
      have h6 : (upBv bv).map (·.subst (Subst.id.extend w')) = w' :: bv := by
        simp [upBv, Expr.subst, Function.comp_def, Expr.wk_subst_extend]
      rw [h4, h6] at this
      exact this
    obtain ⟨c, e3, e4⟩ := ihb hΓ (by rw [hs, h3]; rfl) hb
    rw [hs] at e3
    obtain ⟨b₂, e5, rfl⟩ := Option.map_eq_some_iff.mp e3
    refine ⟨_, by simp only [Soulgem.go, e1, ← hw₂.go I v bv, h2, e5]; rfl, ?_⟩
    obtain ⟨_, hr⟩ := hb.regular
    have z1 := Defeq.zeta hA' hw hr hb
    have z2 := Defeq.zeta e2.right (.defeqDF e2 hw) hr e4.right
    exact hR.symm.conv ((z1.trans e4).trans z2.symm)
  | app _ _ ihf iha =>
    intro n Γ v bv e T hΓ h hT
    simp only [Soulgem.go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨f', h1, a', h2, rfl⟩ := h
    obtain ⟨_, _, hf, ha, ht⟩ := hT.app_inv
    obtain ⟨f₂, e1, e2⟩ := ihf hΓ h1 hf
    obtain ⟨a₂, e3, e4⟩ := iha hΓ h2 ha
    exact ⟨_, by simp only [Soulgem.go, e1, e3]; rfl, ht.symm.conv (e2.app e4)⟩
  | lam _ _ iha ihb =>
    intro n Γ v bv e T hΓ h hT
    simp only [Soulgem.go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    obtain ⟨B, ⟨_, ha⟩, hb, _⟩ := hT.lam_inv
    obtain ⟨a₂, e1, e2⟩ := iha hΓ h1 ha
    obtain ⟨b₂, e3, e4⟩ := ihb (hΓ.snoc ⟨_, ha⟩) h2 hb
    obtain ⟨_, hB⟩ := hb.regular
    exact ⟨_, by simp only [Soulgem.go, e1, e3]; rfl,
      (Defeq.lamDF e2 hB (e2.snocConv hB) e4 (e2.snocConv e4)).retype hE hΓ hT⟩
  | pi _ _ iha ihb =>
    intro n Γ v bv e T hΓ h hT
    simp only [Soulgem.go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a', h1, b', h2, rfl⟩ := h
    obtain ⟨_, _, ha, hb, _⟩ := hT.forallE_ty_inv
    obtain ⟨a₂, e1, e2⟩ := iha hΓ h1 ha
    obtain ⟨b₂, e3, e4⟩ := ihb (hΓ.snoc ⟨_, ha⟩) h2 hb
    exact ⟨_, by simp only [Soulgem.go, e1, e3]; rfl, (Defeq.forallEDF e2 e4 (e2.snocConv e4)).retype hE hΓ hT⟩
  | ann1 hc _ ih =>
    intro n Γ v bv e T hΓ h hT
    simp only [Soulgem.go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨f₀, h0, rfl⟩, a', h2, rfl⟩ := h
    obtain ⟨X, _, h3⟩ := hA.one _ _ _ hc h0
    have h4 := h3.wkClosed (Γ := Γ)
    rw [wkClosed_eq_rename (.lam X _)] at h4
    have h5 := beta_to hE hΓ h4 hT
    rw [id_beta] at h5
    obtain ⟨e', e1, e2⟩ := ih hΓ h2 h5.right
    exact ⟨e', e1, h5.trans e2⟩
  | ann2 hc _ ih =>
    intro n Γ v bv e T hΓ h hT
    simp only [Soulgem.go, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨_, ⟨f₀, h0, rfl⟩, a', h2, rfl⟩, d', _, rfl⟩ := h
    obtain ⟨X, Y, _, h3⟩ := hA.two _ _ _ hc h0
    have h4 := h3.wkClosed (Γ := Γ)
    rw [wkClosed_eq_rename (.lam X _)] at h4
    obtain ⟨_, _, hf, hd, ht⟩ := hT.app_inv
    have h5 := beta_to hE hΓ h4 hf
    have h6 := ht.symm.conv (h5.app hd)
    have h7 := h6.trans (WHRed.beta_defeq hE hΓ h6.right)
    erw [fst_beta] at h7
    obtain ⟨e', e1, e2⟩ := ih hΓ h2 h7.right
    exact ⟨e', e1, h7.trans e2⟩

theorem Matches.sim {A : Name → Nat → Prop} (hE : EnvWF E) (hA : Annots E I A) (hΓ : E[Γ] ⊢ ok) {t u : Tree} {e : Expr ζ ℓ n}
    (h : Matches E I Γ v t e) (hs : Sim A t u) : Matches E I Γ v u e := by
  obtain ⟨e', T, h1, h2⟩ := h
  obtain ⟨e₂, h3, h4⟩ := hs.go hE hA hΓ h1 h2.left
  exact ⟨e₂, T, h3, h4.symm.trans h2⟩

end Soulgem
