module

public import Soulgem.Theory.Blocks.Values
public import Metalean.Typing.Structure
import Metalean.Injectivity.Identity

/-! Structures and types with one constructor without fields, at the closed terms of a block. -/

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m k : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}

theorem Ctx.lam_append {a b : Nat} (Θ : Ctx ζ ℓ a b) (Δ : Ctx ζ ℓ b (b + k)) (e : Expr ζ ℓ (b + k)) :
    (Θ ++ Δ).lam e = Θ.lam (Δ.lam e) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih => exact ih (.lam A e)

theorem TypeEq.pi_ne_sort (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {A : Expr ζ ℓ n} {C l}
    (h : E[Γ] ⊢ .forallE A C ≡ .sort l typ) : False := by
  have e := congrArg unpack (typeValue_eq hE hΓ h)
  simp [value, eval_pi, pi, eval_eq E Γ (.sort _), evaluate] at e

def Expr.chain (m a : Expr ζ ℓ n) : Nat → Expr ζ ℓ n
  | 0 => m
  | j + 1 => .app (chain m a j) (.proj j a)

theorem Expr.chain_eq (m a : Expr ζ ℓ n) (j : Nat) :
    m.chain a j = m.apps fun i : Fin j => .proj i.val a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Expr.apps_last, chain, ih]; rfl

variable {η : Head ζ (.inductive ι)} {us : Param ι.nlevels → Level ℓ} {s : Fin ι.nsorts}
  (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok)
include hE hΓ

theorem Head.former_length {as : List (Expr ζ ℓ n)} {l}
    (h : E[Γ] ⊢ appL (η.formerTerm E s){us}.wkClosed as : .sort l) :
    as.length = ι.nparams + ι.nindices s := by
  rcases Nat.lt_trichotomy as.length (ι.nparams + ι.nindices s) with hl | hl | hl
  · rw [formerTerm, Ctx.lam_instL] at h
    obtain ⟨_, _, hπ⟩ := h.lam_short hE hΓ hl
    exact (hπ.symm.pi_ne_sort hE hΓ).elim
  · exact hl
  · exfalso
    obtain ⟨as₁, a₀, as₂, rfl, h1⟩ := split_long hl
    rw [appL_append] at h
    obtain ⟨_, h2⟩ := Defeq.appL_head (f := .app _ a₀) (as := as₂) h
    obtain ⟨_, _, h3, _⟩ := h2.app_inv
    have e : toFn as₁ h1 = Fin.append (fun i => toFn as₁ h1 (i.castAdd _)) fun i => toFn as₁ h1 (i.natAdd _) :=
      (Fin.append_castAdd_natAdd (f := toFn as₁ h1)).symm
    rw [appL_eq_apps _ _ h1, e] at h3
    exact (Defeq.ind_result (a₂ := ⟨η, us, _⟩) (Head.former_use hE hΓ us h3).right).pi_ne_sort hE hΓ

variable {c : Fin (ι.nctors s)} {ps : Subst ζ ℓ ι.nparams n} {T : Expr ζ ι.nlevels 0}
  (hp : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType us ps p)
include hp

theorem Head.ctor_params (hT : E[.nil] ⊢ η.ctorTerm E s c : T) :
    ∃ X, E[Γ] ⊢ (η.ctorTerm E s c){us}.wkClosed.apps ps : X := by
  have hx := Inductive.paramSubstEq hp
  have hT' := hT.instLevel us
  rw [ctorTerm, ctorCtx, Ctx.lam_append, Ctx.lam_instL] at hT'
  obtain ⟨X, h⟩ := Defeq.lam_value hE hΓ hT' hx
  rw [← Ctx.lam_instL, ← Ctx.lam_append] at h
  exact ⟨X, h.left⟩

section
variable (hT : E[.nil] ⊢ η.ctorTerm E s c : T) (h : Projectible ι s c)
  (hw : ∀ f, (E.get η).block.ProjAllowed s c f us) {a : Expr ζ ℓ n} (ha : E[Γ] ⊢ a : .ind η s us ps h.indices)
include hT h hw ha

theorem Head.chain_all :
    E[Γ] ⊢ ((η.ctorTerm E s c){us}.wkClosed.apps ps).chain a (ι.nfields s c) ≡
      IndArgs.rebuild ⟨η, us, ps⟩ s c a : .ind η s us ps h.indices := by
  have hargs : IndArgsEq E Γ (⟨η, us, ps⟩ : IndArgs ζ ℓ n ι) ⟨η, us, ps⟩ := ⟨rfl, rfl, hp⟩
  have := Head.ctor_value hE hΓ (hargs.ctor hE fun f => hargs.proj hE h f (hw f) ha)
  rw [Expr.chain_eq, ← Expr.apps_append]
  rwa [← h.indices_eq (IndArgs.target E ⟨η, us, ps⟩ s c _)] at this

theorem Head.chain_field {i : Nat} {D C}
    (hi : E[Γ] ⊢ ((η.ctorTerm E s c){us}.wkClosed.apps ps).chain a i : .forallE D C) :
    i < ι.nfields s c ∧ E[Γ] ⊢ .proj i a : D := by
  have h0 := Head.chain_all hE hΓ hp hT h hw ha
  have down : ∀ j k X, E[Γ] ⊢ ((η.ctorTerm E s c){us}.wkClosed.apps ps).chain a (j + 1 + k) : X →
      ∃ D C, E[Γ] ⊢ ((η.ctorTerm E s c){us}.wkClosed.apps ps).chain a j : .forallE D C ∧ E[Γ] ⊢ .proj j a : D := by
    intro j k
    induction k with
    | zero =>
      intro X h
      obtain ⟨D, C, h1, h2, _⟩ := Defeq.app_inv h
      exact ⟨D, C, h1, h2⟩
    | succ k ih =>
      intro X h
      obtain ⟨_, _, h1, _⟩ := Defeq.app_inv h
      exact ih _ h1
  have hlt : i < ι.nfields s c := by
    by_contra hn
    obtain ⟨D', C', h1⟩ : ∃ D' C', E[Γ] ⊢ ((η.ctorTerm E s c){us}.wkClosed.apps ps).chain a (ι.nfields s c) :
        .forallE D' C' := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with hl | hl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl)
        obtain ⟨D', C', h1, _⟩ := down _ k _ hi
        exact ⟨D', C', h1⟩
      · exact ⟨D, C, by rw [hl]; exact hi⟩
    exact (Defeq.uniqTy hE hΓ h1 h0.left).pi_ne_ind hE hΓ (a := ⟨η, us, ps⟩)
  refine ⟨hlt, ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  rw [hk] at h0
  obtain ⟨D', C', h1, h2⟩ := down _ k _ h0.left
  exact ((Defeq.uniqTy hE hΓ h1 hi).forallE_inj hE hΓ).1.conv h2

theorem Head.chain_eta (he : ι.eta s = true) :
    E[Γ] ⊢ a ≡ ((η.ctorTerm E s c){us}.wkClosed.apps ps).chain a (ι.nfields s c) : .ind η s us ps h.indices :=
  ((Head.chain_all hE hΓ hp hT h hw ha).trans
    (IsStructure.rebuild_eta (a := ⟨η, us, ps⟩) hE ⟨h, he⟩ hp ha)).symm

end

end Metalean
