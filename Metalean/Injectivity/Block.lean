/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Judgment
public import Metalean.Typing.Env
public import Metalean.Typing.Inductive.Hypotheses
public import Metalean.Typing.Inductive.Transport

@[expose] public section

namespace Metalean

variable {ζ ζ₀ : Sigs} {E : Env ζ} {E₀ : Env ζ₀} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}

def Interprets (Δ : Ctx ζ ℓ 0 n) (pre : Env.Prefix E₀ E) : Prop :=
  ∀ {m} {Γ : Ctx ζ₀ ℓ 0 m} {a b A : Expr ζ₀ ℓ m}, E₀[Γ] ⊢ a ≡ b : A →
    Judgment E Δ (Γ.map pre.sigs) (a.map pre.sigs) (b.map pre.sigs) (A.map pre.sigs)

theorem Interprets.context {pre : Env.Prefix E₀ E} (j : Interprets Δ pre)
    {m} {Γ : Ctx ζ₀ ℓ 0 m} (h : E₀[Γ] ⊢ ok) :
    Context E Δ (Γ.map pre.sigs) :=
  Tele.Forall.map _ (fun _ _ ⟨u, ht⟩ => ⟨u, j ht⟩) h

variable {ι : IndSig}

/-- The judgement holds in the model at every instance of the levels. -/
def modelRel (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) {k : Nat} : TypingRel ζ k := fun Γ a b t =>
  ∀ us : Param k → Level ℓ, Judgment E Δ Γ{us} a{us} b{us} t{us}

/-- The declarations of a block hold in the model. -/
structure Block (E : Env ζ) (Δ : Ctx ζ ℓ 0 n) (I : Inductive ζ ι) : Prop where
  params (ls : Fin ι.nlevels → Level ℓ) : Context E Δ I.params{ls}
  indices (ls : Fin ι.nlevels → Level ℓ) (s) : Context E Δ (I.params ++ I.indices s){ls}
  ctx (ls : Fin ι.nlevels → Level ℓ) : Context E Δ I.ctx{ls}
  groupTele (ls : Fin ι.nlevels → Level ℓ) (g s c) (count) (h) :
    Context E Δ (I.ambCtx g ++ (I.group E g).fams ++ (I.group E g).tele s c count h){ls}
  field (ls : Fin ι.nlevels → Level ℓ) (s c) (f : Fin (ι.nfields s c)) :
    Judgment E Δ (I.ctx ++ I.types.tele s c f.val f.isLt.le){ls} (I.types.type s c f){ls} (I.types.type s c f){ls}
      (.sort (I.types.fieldLevel s c f){ls})
  rule : BlockWF (modelRel E Δ) E I

theorem Block.tele {I : Inductive ζ ι} (j : Block E Δ I) (ls : Fin ι.nlevels → Level ℓ) (s c) (count) (h) :
    Context E Δ (I.ctx ++ I.types.tele s c count h){ls} :=
  j.groupTele ls none s c count h

theorem Block.ofMap {I : Inductive ζ₀ ι} {pre : Env.Prefix E₀ E} (hE : EnvWF E₀)
    (j : Interprets Δ pre) (h : InductiveWF E₀ I) : Block E Δ (I.map pre.sigs) where
  params ls := by simpa [Inductive.map] using j.context (h.paramTele.ctxWF.instLevel ls)
  indices ls s := by
    simpa [Inductive.map, Group.map] using
      j.context (((h.indicesTele s).appendCtxWF h.paramTele.ctxWF).instLevel ls)
  ctx ls := by
    have := j.context (h.ctxWF.instLevel ls)
    simpa [Inductive.map, Inductive.ctx, Group.fams_map] using this
  groupTele ls g s c count hc := by
    have := j.context ((h.groupTele hE g s c count hc).instLevel ls)
    simpa [Group.fams_map, Group.tele_map, Inductive.ambCtx_map, Inductive.group_map] using this
  field ls s c f := by
    have := j ((h.fields s c f).instLevel ls)
    simpa [Inductive.map, Inductive.ctx, Group.fams_map, Group.tele_map] using! this
  rule := by
    refine h.transport (F := .at_ ()) (J₂ := fun _ => modelRel E Δ) pre fun h us => ?_
    simpa using j (h.instLevel us)

end Metalean
