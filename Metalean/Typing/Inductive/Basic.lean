/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Typing.Env.Map
public import Metalean.Typing.InstLevel
public import Metalean.Typing.Telescope

import Metalean.Meta.Typing

@[expose] public section

namespace Metalean

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
  {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}
  {ι : IndSig} {I : Inductive ζ ι} {s : Fin ι.nsorts}
  {ls : Fin ι.nlevels → Level ℓ}
  {ps ps₁ ps₂ : Subst ζ ℓ ι.nparams n}
  {is is₁ is₂ : Subst ζ ℓ (ι.nindices s) n}

open Inductive

theorem Inductive.paramSubstEq :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    E[Γ] ⊢ ps₁ ≡ ps₂ ⊣ I.params{ls} :=
  (I.forall_paramSubst ls (Defeq E Γ)).mpr

theorem TypedTele.teleWF (h : TypedTele (typing E) Γ Δ) : TeleWF E (fun _ => True) Γ Δ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih => exact .snoc ih (ht.imp fun _ h => ⟨trivial, h⟩)

theorem InductiveWF.paramTele (hB : InductiveWF E I) : TeleWF E (fun _ => True) .nil I.params :=
  TypedTele.teleWF hB.params

theorem InductiveWF.indicesTele (hB : InductiveWF E I) (s : Fin ι.nsorts) :
    TeleWF E (fun _ => True) I.params (I.indices s) :=
  TypedTele.teleWF (hB.indices s)

theorem InductiveWF.paramClosedWF {ℓ : Nat} (hB : InductiveWF E I) (ls : Fin ι.nlevels → Level ℓ) :
    E[I.params{ls}] ⊢ ok :=
  hB.paramTele.ctxWF.instLevel ls

theorem InductiveWF.indexTele (hB : InductiveWF E I)
    (hps : ∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) :
    TeleWF E (fun _ => True) Γ (I.indexTele ls s ps) :=
  ((hB.indicesTele s).instLevel ls fun _ => trivial).substitution (paramSubstEq hps).left

theorem Inductive.paramType_congr (hB : InductiveWF E I) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    E[Γ] ⊢ I.paramType ls ps₁ p ≡ I.paramType ls ps₂ p typ := by
  intro hps
  have ⟨_, h⟩ := (paramSubstEq hps).get p (hB.paramClosedWF ls)
  rw [← Ctx.get_instL, I.paramType_eq_get_subst, I.paramType_eq_get_subst] at h
  exact .ofDefEq h

theorem Inductive.paramType_isType (hB : InductiveWF E I) (p : Fin ι.nparams) :
    (∀ q : Fin ι.nparams, q < p → E[Γ] ⊢ ps q : I.paramType ls ps q) →
    E[Γ] ⊢ I.paramType ls ps p typ := by
  intro hps
  simpa [Inductive.paramType] using TeleWF.entry_isType_nil (hB.paramClosedWF ls).teleWF p.val p.isLt
    fun q hq => by
      simpa [Inductive.paramType] using
        hps ⟨q, by omega⟩ (by simpa [Fin.lt_def] using hq)

theorem Inductive.paramType_congrLt (hB : InductiveWF E I) (p : Fin ι.nparams) :
    (∀ q, E[Γ] ⊢ ps₁ q : I.paramType ls ps₁ q) →
    (∀ q, q < p → E[Γ] ⊢ ps₁ q ≡ ps₂ q : I.paramType ls ps₁ q) →
    E[Γ] ⊢ I.paramType ls ps₁ p ≡ I.paramType ls ps₂ p typ := by
  intro ht hp
  let ps₃ := fun q => if q < p then ps₂ q else ps₁ q
  have he : I.paramType ls ps₃ p = I.paramType ls ps₂ p := by
    unfold paramType
    apply congrArg (Expr.subst · _)
    funext q
    exact ite_eq_left q.isLt
  rw [← he]
  apply paramType_congr hB
  intro q
  unfold ps₃
  split
  · exact hp q ‹_›
  · exact ht q

theorem Inductive.indexSubstEq :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ Fin.append ps₁ is₁ ≡ Fin.append ps₂ is₂ ⊣ (I.params ++ I.indices s){ls} := by
  intro hps his
  exact (I.forall_argSubst ls (Defeq E Γ)).mpr ⟨hps, his⟩

theorem Inductive.indexType_congr (hB : InductiveWF E I) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ I.indexType ls s ps₁ is₁ i ≡ I.indexType ls s ps₂ is₂ i typ := by
  intro hps his
  have hΘ := (hB.indicesTele s).appendCtxWF hB.paramTele.ctxWF
  have ⟨_, h⟩ := (indexSubstEq hps his).get (i.natAdd ι.nparams) (hΘ.instLevel ls)
  rw [← Ctx.get_instL, I.indexType_eq_get_subst, I.indexType_eq_get_subst] at h
  exact .ofDefEq h

theorem Inductive.indexType_congrLt (hB : InductiveWF E I) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ j, E[Γ] ⊢ is₁ j : I.indexType ls s ps₁ is₁ j) →
    (∀ j, j < i → E[Γ] ⊢ is₁ j ≡ is₂ j : I.indexType ls s ps₁ is₁ j) →
    E[Γ] ⊢ I.indexType ls s ps₁ is₁ i ≡ I.indexType ls s ps₂ is₂ i typ := by
  intro hp ht hi
  let is₃ := fun j => if j < i then is₂ j else is₁ j
  have he : I.indexType ls s ps₂ is₃ i = I.indexType ls s ps₂ is₂ i := by
    unfold indexType
    apply congrArg (Expr.subst · _)
    apply congrArg (Fin.append ps₂)
    funext j
    exact ite_eq_left j.isLt
  rw [← he]
  apply indexType_congr hB i hp
  intro j
  unfold is₃
  split
  · exact hi j ‹_›
  · exact ht j

theorem Inductive.paramType_conv (hB : InductiveWF E I) (p : Fin ι.nparams) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    E[Γ] ⊢ ps₂ p : I.paramType ls ps₂ p :=
  fun hps => (paramType_congr hB p hps).conv (hps p).right

theorem Inductive.indexType_conv (hB : InductiveWF E I) (i : Fin (ι.nindices s)) :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : I.indexType ls s ps₁ is₁ i) →
    E[Γ] ⊢ is₂ i : I.indexType ls s ps₂ is₂ i :=
  fun hps his => (indexType_congr hB i hps his).conv (his i).right

theorem Defeq.params_wkN {k : Nat} {Θ : Ctx ζ ℓ n (n + k)} :
    (∀ p, E[Γ] ⊢ ps₁ p ≡ ps₂ p : I.paramType ls ps₁ p) →
    ∀ p, E[Γ ++ Θ] ⊢ (ps₁.comp (Subst.wkN k)) p ≡ (ps₂.comp (Subst.wkN k)) p :
      I.paramType ls (ps₁.comp (Subst.wkN k)) p := by
  intro hp p
  simpa using Defeq.subst_renames (Subst.renames_wkN Θ) (hp p)

variable {a₁ a₂ : IndArgs ζ ℓ n ι}

theorem IndArgsEq.wkN {k : Nat} (h : IndArgsEq E Γ a₁ a₂) (Θ : Ctx ζ ℓ n (n + k)) :
    IndArgsEq E (Γ ++ Θ) (a₁.subst (Subst.wkN k)) (a₂.subst (Subst.wkN k)) :=
  ⟨h.head, h.levels, Defeq.params_wkN h.params⟩

section

variable (hB : InductiveWF E I)
include hB

theorem InductiveWF.fams : TeleWF E (fun _ => True) I.params I.types.fams := by
  apply TeleWF.ofTypes
  intro s
  have ⟨v, hv⟩ := Ctx.pi_isType ((hB.indicesTele s).appendCtxWF hB.paramTele.ctxWF) (.sortDF (l := I.level))
  exact ⟨v, trivial, hv⟩

theorem InductiveWF.ctxWF : E[I.ctx] ⊢ ok :=
  hB.fams.appendCtxWF hB.paramTele.ctxWF

theorem InductiveWF.tele (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (count : Nat) (h : count ≤ ι.nfields s c) :
    TeleWF E (fun _ => True) I.ctx (I.types.tele s c count h) :=
  .ofEntries fun i => ⟨_, trivial, hB.fields s c (i.castLE h)⟩

theorem InductiveWF.indexVars (s : Fin ι.nsorts) (hp : ∀ p, E[Γ] ⊢ ps p : I.paramType ls ps p) :
    ∀ i, E[Γ ++ I.indexTele ls s ps] ⊢ Expr.boundVars n (ι.nindices s) 0 i :
      I.indexType ls s (ps.comp (Subst.wkN _)) (Expr.boundVars n _ 0) i := by
  have hΔ := (hB.indicesTele s).instLevel (Q := fun _ => True) ls fun _ => trivial
  have h := (paramSubstEq hp).liftN hΔ
  rw [Subst.liftN_eq_append, ← Ctx.instL_append] at h
  exact ((I.forall_argSubst ls (Defeq E _)).mp h).2

theorem InductiveWF.projAllowed {c : Fin (ι.nctors s)} (h : IsStructure ι s c) (f : Fin (ι.nfields s c)) :
    I.ProjAllowed s c f ls := by
  intro hz g _
  have h := ((hB.eta s h.eta).2.2 c g).2
  rw [hz] at h
  rw [show I.types.fieldLevel s c g = .zero from le_antisymm h fun _ => Nat.zero_le _]
  rfl

omit hB in
theorem Inductive.projAllowed_of_ne_zero {c : Fin (ι.nctors s)} {f : Fin (ι.nfields s c)}
    (hl : I.level{ls} ≠ .zero) : I.ProjAllowed s c f ls := by
  intro hz
  simp [hz] at hl

end

namespace IndArgsEq

variable (hE : EnvWF E) (h : IndArgsEq E Γ a₁ a₂)
include hE h

theorem indices (s : Fin ι.nsorts) :
    TeleEq E Γ ((a₁.block E).indexTele a₁.levels s a₁.params) ((a₂.block E).indexTele a₂.levels s a₂.params) := by
  have hB : InductiveWF E (a₁.block E) := (hE.entryWF a₁.head).block
  have ht := ((hB.indicesTele s).instLevel (Q := fun _ => True) a₁.levels fun _ => trivial).substN_congr
    (hB.paramClosedWF _) (paramSubstEq h.params)
  simpa only [indexTele, IndArgs.block, ← h.head, ← h.levels] using ht

theorem former (s : Fin ι.nsorts) :
    E[Γ] ⊢ a₁.former E s ≡ a₂.former E s :
      ((a₁.block E).indexTele a₁.levels s a₁.params).pi (.sort (a₁.block E).level{a₁.levels}) := by
  have hB : InductiveWF E (a₁.block E) := (hE.entryWF a₁.head).block
  exact (h.indices hE s).lam (.indDF (a₂ := a₂.subst (Subst.wkN _)) h.head h.levels
    (Defeq.params_wkN h.params) (hB.indexVars s fun p => (h.params p).left))

theorem base : E[Γ] ⊢ a₁.base E ≡ a₂.base E ⊣ (a₁.block E).ctx{a₁.levels} := by
  rw [Inductive.ctx, Ctx.instL_append]
  apply SubstEq.extendFamily (paramSubstEq h.params)
  intro s
  have hf := h.former hE s
  simpa [Group.fams, Ctx.ofTypes, Ctx.pi_subst, indexTele] using hf

theorem grp (g : ι.Grp) : IndArgsEq E Γ (a₁.grp E g) (a₂.grp E g) := by
  cases g with
  | none => exact h
  | some g =>
    have hb := h.base hE
    have hB : InductiveWF E (a₁.block E) := (hE.entryWF a₁.head).block
    obtain ⟨η, ls, ps₁⟩ := a₁
    obtain ⟨η₂, ls₂, ps₂⟩ := a₂
    have hη := h.head
    have hl := h.levels
    dsimp only at hη hl
    subst hη hl
    refine ⟨rfl, rfl, fun p => ?_⟩
    have hi := (((hB.insts g).params p).instLevel ls).substitution_congr (hB.ctxWF.instLevel ls) hb
    simpa [IndArgs.grp] using! hi

variable {c : Fin (ι.nctors s)}

theorem fieldSubst {count : Nat} (hc : count ≤ ι.nfields s c) {xs₁ xs₂ : Subst ζ ℓ count n}
    (hx : ∀ g : Fin count, E[Γ] ⊢ xs₁ g ≡ xs₂ g :
      ((a₁.block E).types.type s c (g.castLE hc)){a₁.levels}.subst
        (Fin.append (a₁.base E) fun j => xs₁ (j.castLE g.isLt.le))) :
    E[Γ] ⊢ Fin.append (a₁.base E) xs₁ ≡ Fin.append (a₂.base E) xs₂ ⊣
      ((a₁.block E).ctx ++ (a₁.block E).types.tele s c count hc){a₁.levels} := by
  rw [Ctx.instL_append]
  apply SubstEq.extendFamily (h.base hE)
  intro g
  simpa [Group.tele] using hx g

/-- The types of a field at equal earlier fields. -/
theorem fieldType {fs₁ fs₂ : Subst ζ ℓ (ι.nfields s c) n} (f : Fin (ι.nfields s c))
    (hf : ∀ g, g < f → E[Γ] ⊢ fs₁ g ≡ fs₂ g : a₁.fieldType E s c fs₁ g) :
    E[Γ] ⊢ a₁.fieldType E s c fs₁ f ≡ a₂.fieldType E s c fs₂ f :
      .sort ((a₁.block E).types.fieldLevel s c f){a₁.levels} := by
  have hB : InductiveWF E (a₁.block E) := (hE.entryWF a₁.head).block
  have hσ := h.fieldSubst hE f.isLt.le (xs₁ := fun j => fs₁ (j.castLE f.isLt.le))
    (xs₂ := fun j => fs₂ (j.castLE f.isLt.le)) fun g => hf _ g.isLt
  have ht := ((hB.fields s c f).instLevel a₁.levels).substitution_congr
    (((hB.tele s c f.val f.isLt.le).appendCtxWF hB.ctxWF).instLevel _) hσ
  simpa only [IndArgs.fieldType, IndArgs.block, ← h.head, ← h.levels] using! ht

theorem target {fs₁ fs₂ : Subst ζ ℓ (ι.nfields s c) n}
    (hf : ∀ g, E[Γ] ⊢ fs₁ g ≡ fs₂ g : a₁.fieldType E s c fs₁ g) (i : Fin (ι.nindices s)) :
    E[Γ] ⊢ a₁.target E s c fs₁ i ≡ a₂.target E s c fs₂ i :
      (a₁.block E).indexType a₁.levels s a₁.params (a₁.target E s c fs₁) i := by
  have hB : InductiveWF E (a₁.block E) := (hE.entryWF a₁.head).block
  have hσ := h.fieldSubst hE le_rfl (xs₁ := fs₁) (xs₂ := fs₂) hf
  have ht := ((hB.targets s c i).instLevel a₁.levels).substitution_congr
    (((hB.tele s c _ le_rfl).appendCtxWF hB.ctxWF).instLevel _) hσ
  have hps : Subst.comp (fun p : Fin ι.nparams => .var ((p.castAdd ι.types.nsorts).castAdd (ι.types.nfields s c)))
      (Fin.append (a₁.base E) fs₁) = a₁.params := by
    funext p
    simp [IndArgs.base, Subst.comp, Expr.subst]
  simp at ht
  rw [hps] at ht
  simpa only [IndArgs.target, IndArgs.block, ← h.head, ← h.levels] using! ht

theorem ind {fs₁ fs₂ : Subst ζ ℓ (ι.nfields s c) n}
    (hf : ∀ g, E[Γ] ⊢ fs₁ g ≡ fs₂ g : a₁.fieldType E s c fs₁ g) :
    E[Γ] ⊢ a₁.ind s (a₁.target E s c fs₁) ≡ a₂.ind s (a₂.target E s c fs₂) :
      .sort (a₁.block E).level{a₁.levels} :=
  .indDF h.head h.levels h.params (h.target hE hf)

theorem ctor {fs₁ fs₂ : Subst ζ ℓ (ι.nfields s c) n}
    (hf : ∀ g, E[Γ] ⊢ fs₁ g ≡ fs₂ g : a₁.fieldType E s c fs₁ g) :
    E[Γ] ⊢ a₁.ctor s c fs₁ ≡ a₂.ctor s c fs₂ : a₁.ind s (a₁.target E s c fs₁) :=
  .ctorDF h.head h.levels h.params hf (fun f => h.fieldType hE f fun g _ => hf g) (h.ind hE hf)

theorem majorTele (s : Fin ι.nsorts) :
    TeleEq E Γ
      (((a₁.block E).indexTele a₁.levels s a₁.params).snoc
        ((a₁.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0)))
      (((a₂.block E).indexTele a₂.levels s a₂.params).snoc
        ((a₂.subst (Subst.wkN _)).ind s (Expr.boundVars n _ 0))) := by
  have hB : InductiveWF E (a₁.block E) := (hE.entryWF a₁.head).block
  exact .snoc (h.indices hE s) ⟨_, .indDF (a₂ := a₂.subst (Subst.wkN _)) h.head h.levels
    (Defeq.params_wkN h.params) (hB.indexVars s fun p => (h.params p).left)⟩

theorem majorPi (s : Fin ι.nsorts) (l : Level ℓ) : E[Γ] ⊢ a₁.majorPi E s l ≡ a₂.majorPi E s l typ :=
  have ⟨_, ht⟩ := (h.majorTele hE s).pi (.sortDF (l := l))
  .ofDefEq ht

end IndArgsEq

section

variable {F F₁ F₂ : Eliminator ζ ℓ n ι}

theorem Eliminator.motiveType_congr (hE : EnvWF E) (h : IndArgsEq E Γ F₁.args F₂.args)
    (hu : F₁.level = F₂.level) (k : ι.Cls) : E[Γ] ⊢ F₁.motiveType E k ≡ F₂.motiveType E k typ := by
  have ht := (h.grp hE k.1).majorPi hE k.2 F₁.level
  rw [Eliminator.motiveType, Eliminator.motiveType, ← hu]
  exact ht

@[typing_rule]
theorem Inductive.motiveResult_congr {k : ι.Cls} {m₁ m₂ maj₁ maj₂ : Expr ζ ℓ n}
    {is₁ is₂ : Subst ζ ℓ (ι.ar k) n} :
    E[Γ] ⊢ m₁ ≡ m₂ : F.motiveType E k →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : ((F.args.grp E k.1).block E).indexType
      (F.args.grp E k.1).levels k.2 (F.args.grp E k.1).params is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : (F.args.grp E k.1).ind k.2 is₁ →
    E[Γ] ⊢ motiveResult m₁ is₁ maj₁ ≡ motiveResult m₂ is₂ maj₂ : .sort F.level := by
  intro hm his hmaj
  change E[Γ] ⊢ m₁ ≡ m₂ :
    Ctx.pi (.forallE
      (((F.args.grp E k.1).subst (Subst.wkN _)).ind k.2 (Expr.boundVars n _ 0)) (.sort F.level))
      (((F.args.grp E k.1).block E).indexTele (F.args.grp E k.1).levels k.2 (F.args.grp E k.1).params) at hm
  rw [← Expr.subst_id (Ctx.pi ..)] at hm
  have hf := Ctx.pi_applyFamily hm fun i => by simpa using his i
  have hi : Subst.comp (Expr.boundVars n (ι.ar k) 0)
      (Fin.append (n := ι.ar k) Subst.id is₁) = is₁ := by
    funext i
    simp [Expr.boundVars]
  simp [Expr.subst, hi] at hf
  simpa [motiveResult, Expr.inst] using hf.app hmaj

@[typing_rule]
theorem Defeq.recr {k : ι.Cls} {maj₁ maj₂ : Expr ζ ℓ n} {is₁ is₂ : Subst ζ ℓ (ι.ar k) n} :
    IndArgsEq E Γ F₁.args F₂.args →
    F₁.level = F₂.level →
    (F₁.args.block E).RecAllowed F₁.level →
    (∀ k, E[Γ] ⊢ F₁.motive k ≡ F₂.motive k : F₁.motiveType E k) →
    (∀ g s c, E[Γ] ⊢ F₁.minor g s c ≡ F₂.minor g s c : F₁.minorType E g s c) →
    (∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i : ((F₁.args.grp E k.1).block E).indexType
      (F₁.args.grp E k.1).levels k.2 (F₁.args.grp E k.1).params is₁ i) →
    E[Γ] ⊢ maj₁ ≡ maj₂ : (F₁.args.grp E k.1).ind k.2 is₁ →
    E[Γ] ⊢ F₁.apply k is₁ maj₁ ≡ F₂.apply k is₂ maj₂ :
      motiveResult (F₁.motive k) is₁ maj₁ := by
  intro h hu hr hm hc hi hmaj
  exact .recrDF h.head h.levels h.params hu hr hm hc hi hmaj (motiveResult_congr (hm k) hi hmaj)

end

end Metalean
