/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Syntax.Inductive.Class

@[expose] public section

namespace Metalean

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n : Nat} {ι : IndSig}

def Expr.Only (P : Var n → Prop) (e : Expr ζ ℓ n) : Prop :=
  ∃ (m : Nat) (ρ : Ren m n) (e₀ : Expr ζ ℓ m), e = e₀.rename ρ ∧ ∀ v, P (ρ v)

theorem Expr.Only.mono {P Q : Var n → Prop} {e : Expr ζ ℓ n} (h : e.Only P) (hPQ : ∀ v, P v → Q v) :
    e.Only Q :=
  have ⟨m, ρ, e₀, he, hρ⟩ := h
  ⟨m, ρ, e₀, he, fun v => hPQ _ (hρ v)⟩

theorem Expr.Only.map (pre : Sigs.Prefix ζ₁ ζ₂) {P : Var n → Prop} {e : Expr ζ₁ ℓ n} (h : e.Only P) :
    (e.map pre).Only P :=
  have ⟨m, ρ, e₀, he, hρ⟩ := h
  ⟨m, ρ, e₀.map pre, by rw [he, Expr.map_rename], hρ⟩

theorem Expr.Only.instL (us : Param ℓ → Level ℓ') {P : Var n → Prop} {e : Expr ζ ℓ n} (h : e.Only P) :
    e{us}.Only P :=
  have ⟨m, ρ, e₀, he, hρ⟩ := h
  ⟨m, ρ, e₀{us}, by rw [he, Expr.instL_rename], hρ⟩

namespace Inductive

variable (I : Inductive ζ ι)

def LargeElim : Prop :=
  ι.elim = true ∧ (.one ≤ I.level ∨ ι.ninsts = 0 ∧ ι.nsorts = 1 ∧ (∀ s, ∀ c₁ c₂ : Fin (ι.nctors s), c₁ = c₂) ∧
    ∀ s c f, I.types.fieldLevel s c f ≤ I.level ∨
      ∃ i, I.types.target s c i = .var (f.natAdd (ι.nparams + ι.nsorts)))

def RecAllowed (l : Level ℓ) : Prop := I.LargeElim ∨ l = .zero

/-- Field `f` can be projected at the levels `ls`: if the block is a proposition, then the fields up to `f` are proofs there. -/
def ProjAllowed (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.nfields s c))
    (ls : Fin ι.nlevels → Level ℓ) : Prop :=
  I.level = .zero → ∀ g ≤ f, (I.types.fieldLevel s c g){ls} = .zero

theorem LevelOK.inst_zero {I : Inductive ζ ι} {u : Level ι.nlevels} {ls : Fin ι.nlevels → Level ℓ}
    (h : I.LevelOK u) (hi : I.level = .zero → u{ls} = .zero) (hz : I.level{ls} = .zero) : u{ls} = .zero := by
  rcases h with h | h
  · exact hi h
  · apply Level.ext
    intro ν
    have h1 := h (Level.eval ν ∘ ls)
    have h2 := congrArg (Level.eval ν) hz
    rw [Level.eval_inst] at h2 ⊢
    simp only [Level.eval_zero] at h2 ⊢
    omega

variable {I : Inductive ζ ι} {I₁ : Inductive ζ₁ ι}

theorem LargeElim.map (pre : Sigs.Prefix ζ₁ ζ₂) (h : I₁.LargeElim) : (I₁.map pre).LargeElim := by
  refine h.imp_right (·.imp id fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, fun s c f => (h₄ s c f).imp id fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩)
  exact congrArg (Expr.map pre) hi

theorem RecAllowed.map (pre : Sigs.Prefix ζ₁ ζ₂) {l : Level ℓ} (h : I₁.RecAllowed l) : (I₁.map pre).RecAllowed l :=
  h.imp (·.map pre) id

theorem RecAllowed.instL {l : Level ℓ} (h : I.RecAllowed l) (us : Param ℓ → Level ℓ') : I.RecAllowed l{us} :=
  h.imp id fun h => by subst h; rfl

variable {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {f : Fin (ι.nfields s c)} {ls : Fin ι.nlevels → Level ℓ}

theorem ProjAllowed.mono {g : Fin (ι.nfields s c)} (h : I.ProjAllowed s c f ls) (hg : g ≤ f) :
    I.ProjAllowed s c g ls :=
  fun hz k hk => h hz k (hk.trans hg)

theorem ProjAllowed.map (pre : Sigs.Prefix ζ₁ ζ₂) (h : I₁.ProjAllowed s c f ls) :
    (I₁.map pre).ProjAllowed s c f ls := h

theorem ProjAllowed.instL (h : I.ProjAllowed s c f ls) (us : Param ℓ → Level ℓ') :
    I.ProjAllowed s c f ls{us} := fun hz g hg => by
  simpa using! congrArg (fun l => l{us}) (h hz g hg)

end Inductive

end Metalean
