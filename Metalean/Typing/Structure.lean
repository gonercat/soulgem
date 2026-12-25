/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Typing.Inductive.Basic

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
  {a a₁ a₂ : IndArgs ζ ℓ n ι} {maj maj₁ maj₂ : Expr ζ ℓ n}

theorem Projectible.indices_eq (h : Projectible ι s c) (is : Subst ζ ℓ (ι.nindices s) n) : h.indices = is :=
  funext fun i => (h.no_indices i).elim

namespace IndArgsEq

variable (hE : EnvWF E) (hargs : IndArgsEq E Γ a₁ a₂) (h : Projectible ι s c) (f : Fin (ι.nfields s c))
  (hw : (a₁.block E).ProjAllowed s c f a₁.levels)
include hE hargs h hw

theorem projType : E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ a₁.projType E s c maj₁ f ≡ a₂.projType E s c maj₂ f :
      .sort ((a₁.block E).types.fieldLevel s c f){a₁.levels} := by
  intro hm
  induction f using Fin.strong_induction_on with
  | ind f ih =>
    exact hargs.fieldType hE f fun g hg => .projDF h (hw.mono (Nat.le_of_lt hg)) hargs.head hargs.levels hargs.params hm
      (ih g hg (hw.mono (Nat.le_of_lt hg)))

theorem proj : E[Γ] ⊢ maj₁ ≡ maj₂ : a₁.ind s h.indices →
    E[Γ] ⊢ .proj f.val maj₁ ≡ .proj f.val maj₂ : a₁.projType E s c maj₁ f :=
  fun hm => .projDF h hw hargs.head hargs.levels hargs.params hm (hargs.projType hE h f hw hm)

end IndArgsEq

section

variable (hE : EnvWF E)
include hE

theorem Projectible.proj_ctor (h : Projectible ι s c) (f : Fin (ι.nfields s c))
    (hw : (a.block E).ProjAllowed s c f a.levels) {fs : Subst ζ ℓ (ι.nfields s c) n}
    (hp : ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p)
    (hf : ∀ g, E[Γ] ⊢ fs g : a.fieldType E s c fs g) :
    E[Γ] ⊢ .proj f.val (a.ctor s c fs) ≡ fs f : a.projType E s c (a.ctor s c fs) f := by
  have hargs : IndArgsEq E Γ a a := ⟨rfl, rfl, hp⟩
  have hm := hargs.ctor hE hf
  rw [← h.indices_eq (a.target E s c fs)] at hm
  induction f using Fin.strong_induction_on with
  | ind f ih =>
    have ht := hargs.fieldType hE f fun g hg => ih g hg (hw.mono (Nat.le_of_lt hg))
    exact .projCtor h hw hp hf ht.left (hargs.proj hE h f hw hm) (.defeqDF ht.symm (hf f))

namespace IsStructure

variable (h : IsStructure ι s c)
include h

theorem rebuild_hasType {is : Subst ζ ℓ (ι.nindices s) n}
    (hp : ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p) (hm : E[Γ] ⊢ maj : a.ind s is) :
    E[Γ] ⊢ a.rebuild s c maj : a.ind s is := by
  have hargs : IndArgsEq E Γ a a := ⟨rfl, rfl, hp⟩
  rw [← h.indices_eq is] at hm ⊢
  have ht := hargs.ctor hE fun f => hargs.proj hE h.toProjectible f
    (InductiveWF.projAllowed (hE.entryWF a.head).block h f) hm
  rwa [← h.indices_eq (a.target E s c _)] at ht

theorem rebuild_eta {is : Subst ζ ℓ (ι.nindices s) n}
    (hp : ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p) (hm : E[Γ] ⊢ maj : a.ind s is) :
    E[Γ] ⊢ a.rebuild s c maj ≡ maj : a.ind s is :=
  .etaStruct h hp hm (h.rebuild_hasType hE hp hm)

end IsStructure

end

end Metalean
