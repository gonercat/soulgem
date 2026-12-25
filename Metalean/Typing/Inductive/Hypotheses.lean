/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Data.List
public import Metalean.Typing.Inductive.Basic

import Metalean.Meta.Typing
import Metalean.Syntax.Inductive.Naturality

import Metalean.Typing.Inversion

@[expose] public section

/-! The types of induction hypotheses, minor premises and iota rules. -/

namespace Metalean

open Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {ι : IndSig} {Γ : Ctx ζ ℓ 0 n}

namespace IndArgs

variable (E) (a : IndArgs ζ ℓ n ι)

/-- The values of the variables of a group. -/
def amb : (g : ι.Grp) → Subst ζ ℓ (Inductive.amb ι g) n
  | none => a.params
  | some _ => a.base E

/-- The values of the variables of a group and its types. -/
def grpBase (g : ι.Grp) : Subst ζ ℓ (Inductive.amb ι g + (ι.sigOf g).nsorts) n :=
  Fin.append (a.amb E g) ((a.grp E g).former E)

variable {E a} in
theorem amb_castLE (g : ι.Grp) (h : Inductive.amb ι g ≤ ι.nparams + ι.nsorts) (v : Var (Inductive.amb ι g)) :
    a.base E (v.castLE h) = a.amb E g v := by
  cases g with
  | none => exact Fin.append_left _ _ v
  | some g => rfl

theorem indices_group (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (xs : Subst ζ ℓ ((ι.sigOf g).nindices s) n) (i) :
    ((((a.block E).group E g).indices s).proj i){a.levels}.subst
        (Fin.append (a.amb E g) fun j => xs (j.castLE i.isLt.le)) =
      ((a.grp E g).block E).indexType (a.grp E g).levels s (a.grp E g).params xs i := by
  cases g with
  | none => rfl
  | some g =>
    simp only [group, Group.inst, indexType, grp, amb, Ctx.proj_substN, Ctx.proj_instL, Expr.instL_subst,
      Expr.subst_subst]
    simp
    rfl

theorem type_group (g : ι.Grp) (s : Fin (ι.sigOf g).nsorts) (c : Fin ((ι.sigOf g).nctors s))
    (f : Fin ((ι.sigOf g).nfields s c)) (fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n) :
    (((a.block E).group E g).type s c f){a.levels}.subst
        (Fin.append (a.grpBase E g) fun j => fs (j.castLE f.isLt.le)) =
      (a.grp E g).fieldType E s c fs f := by
  cases g with
  | none => rfl
  | some g =>
    simp only [group, Group.inst, fieldType, grpBase, amb, Expr.instL_subst, Expr.subst_subst]
    simp
    rfl

theorem classIndexType_eq {k : ι.Cls} {σ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) m} {τ : Subst ζ ℓ m n}
    {us : Fin ι.nlevels → Level ℓ} (hl : a.levels = us) (h : Subst.comp σ{us} τ = a.base E)
    (is : Subst ζ ι.nlevels (ι.ar k) m) (i) :
    ((a.block E).classIndexType E σ k is i){us}.subst τ =
      ((a.grp E k.1).block E).indexType (a.grp E k.1).levels k.2 (a.grp E k.1).params (Subst.comp is{us} τ) i := by
  subst hl
  rw [← a.indices_group E k.1 k.2, classIndexType, Expr.instL_subst, Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left v =>
    have h := congrFun h (v.castLE (by cases k.1 <;> simp [Inductive.amb]))
    rw [amb_castLE] at h
    simpa [Subst.comp] using h
  | right j => simp [Subst.comp]

theorem former_base (k : ι.Cls) :
    ((a.block E).former E k){a.levels}.subst (a.base E) = (a.grp E k.1).former E k.2 := by
  obtain ⟨_ | g, s⟩ := k
  · exact Fin.append_right _ _ s
  · simp only [Inductive.former, former_instL, former_subst]
    rfl

end IndArgs

theorem IndArgsEq.symm {a₁ a₂ : IndArgs ζ ℓ n ι} (hE : EnvWF E) (h : IndArgsEq E Γ a₁ a₂) :
    IndArgsEq E Γ a₂ a₁ := by
  obtain ⟨η, us, ps⟩ := a₁
  obtain ⟨η', us', ps'⟩ := a₂
  obtain ⟨h₁, h₂, hp⟩ := h
  dsimp only at h₁ h₂ hp
  subst h₁ h₂
  exact ⟨rfl, rfl, fun p => (paramType_congr (hE.entryWF η).block p hp).conv (hp p).symm⟩

/-- The values of a context of roles. -/
def Roles.OK (E : Env ζ) (a : IndArgs ζ ℓ n ι) (R : Roles ζ ι m) (σ : Subst ζ ℓ m n) : Prop :=
  ∀ v, match R v with
    | .param w => σ v = a.params w
    | .type k => σ v = (a.grp E k.1).former E k.2
    | .field _ => True

/-- `A` and `B` are linked by equal types over the relation `R`. -/
def RelType (R : TypingRel ζ ℓ) (Γ : Ctx ζ ℓ 0 n) : Expr ζ ℓ n → Expr ζ ℓ n → Prop :=
  Relation.TransGen fun A B => ∃ u, R Γ A B (.sort u)

/-- A field of type `t` recurses in equal ways. -/
inductive HypEq (R : TypingRel ζ ℓ) (E : Env ζ) : {n : Nat} → Ctx ζ ℓ 0 n → IndArgs ζ ℓ n ι → Expr ζ ℓ n →
    Form ζ ℓ ι.ar n → Form ζ ℓ ι.ar n → Prop
  | const {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a t} : HypEq R E Γ a t .const .const
  | pi {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a t A A₁ A₂ b φ₁ φ₂ u v w} :
    R Γ t (.forallE A b) (.sort w) → R Γ A A₁ (.sort u) → R Γ A A₂ (.sort u) → R (Γ.snoc A) b b (.sort v) →
    HypEq R E (Γ.snoc A) (a.subst Subst.wk) b φ₁ φ₂ → HypEq R E Γ a t (.pi A₁ φ₁) (.pi A₂ φ₂)
  | recur {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a t k is₁ is₂} :
    RelType R Γ t ((a.grp E k.1).ind k.2 is₁) →
    (∀ i, R Γ (is₁ i) (is₂ i)
      (((a.grp E k.1).block E).indexType (a.grp E k.1).levels k.2 (a.grp E k.1).params is₁ i)) →
    HypEq R E Γ a t (.recur k is₁) (.recur k is₂)

/-- Judgements over `J` at the levels `us` go into the relation `R` by substitution, and `R` knows the types of
the blocks that satisfy `Known`. -/
structure Transfers (E : Env ζ) {k : Nat} (J : TypingRel ζ k) (R : TypingRel ζ ℓ) (us : Param k → Level ℓ)
    (Good : ∀ {m}, Ctx ζ k 0 m → Prop) (Known : ∀ {κ : IndSig}, Head ζ (.inductive κ) → Prop) : Prop where
  snoc {m : Nat} {Θ : Ctx ζ k 0 m} {A : Expr ζ k m} {u : Level k} : Good Θ → J Θ A A (.sort u) → Good (Θ.snoc A)
  subst {m n : Nat} {Θ : Ctx ζ k 0 m} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ k m} {σ₁ σ₂ : Subst ζ ℓ m n} : Good Θ → J Θ a b t →
    (∀ v, R Γ (σ₁ v) (σ₂ v) ((Θ{us}.get v).subst σ₁)) → R Γ (a{us}.subst σ₁) (b{us}.subst σ₂) (t{us}.subst σ₁)
  symm {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n} : R Γ a b t → R Γ b a t
  trans {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b c t : Expr ζ ℓ n} : R Γ a b t → R Γ b c t → R Γ a c t
  conv {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n} {u : Level ℓ} : R Γ A B (.sort u) → R Γ a b A → R Γ a b B
  typed {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n} : R Γ a b t → E[Γ] ⊢ a ≡ b : t
  last {n : Nat} {Γ : Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} : E[Γ.snoc A] ⊢ ok → R (Γ.snoc A) (.var (Fin.last n)) (.var (Fin.last n)) A.wk
  wk {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a b t A : Expr ζ ℓ n} : R Γ a b t → R (Γ.snoc A) a.wk b.wk t.wk
  ind {n : Nat} {Γ : Ctx ζ ℓ 0 n} {κ : IndSig} {a₁ a₂ : IndArgs ζ ℓ n κ} {s : Fin κ.nsorts}
    {is₁ is₂ : Subst ζ ℓ (κ.nindices s) n} : Known a₁.head →
    a₁.head = a₂.head → a₁.levels = a₂.levels →
    (∀ p, R Γ (a₁.params p) (a₂.params p) ((a₁.block E).paramType a₁.levels a₁.params p)) →
    (∀ i, R Γ (is₁ i) (is₂ i) ((a₁.block E).indexType a₁.levels s a₁.params is₁ i)) →
    R Γ (a₁.ind s is₁) (a₂.ind s is₂) (.sort (a₁.block E).level{a₁.levels})
  former {n : Nat} {Γ : Ctx ζ ℓ 0 n} {κ : IndSig} {a : IndArgs ζ ℓ n κ} {s : Fin κ.nsorts}
    {is : Subst ζ ℓ (κ.nindices s) n} : Known a.head → E[Γ] ⊢ ok →
    (∀ p, R Γ (a.params p) (a.params p) ((a.block E).paramType a.levels a.params p)) →
    (∀ i, R Γ (is i) (is i) ((a.block E).indexType a.levels s a.params is i)) →
    R Γ ((a.former E s).apps is) (a.ind s is) (.sort (a.block E).level{a.levels})
  index {n : Nat} {Γ : Ctx ζ ℓ 0 n} {κ : IndSig} {a : IndArgs ζ ℓ n κ} {s : Fin κ.nsorts}
    {is₁ is₂ : Subst ζ ℓ (κ.nindices s) n} : Known a.head →
    (∀ p, R Γ (a.params p) (a.params p) ((a.block E).paramType a.levels a.params p)) →
    (∀ i, R Γ (is₁ i) (is₂ i) ((a.block E).indexType a.levels s a.params is₁ i)) →
    ∀ i, RelType R Γ ((a.block E).indexType a.levels s a.params is₁ i)
      ((a.block E).indexType a.levels s a.params is₂ i)
  param {n : Nat} {Γ : Ctx ζ ℓ 0 n} {κ : IndSig} {a₁ a₂ : IndArgs ζ ℓ n κ} : Known a₁.head → a₁.head = a₂.head →
    a₁.levels = a₂.levels → (∀ p, R Γ (a₁.params p) (a₂.params p) ((a₁.block E).paramType a₁.levels a₁.params p)) →
    ∀ p, RelType R Γ ((a₁.block E).paramType a₁.levels a₁.params p) ((a₂.block E).paramType a₂.levels a₂.params p)

namespace Transfers

variable {k : Nat} {J : TypingRel ζ k} {R : TypingRel ζ ℓ} {us : Param k → Level ℓ}
  {Good : ∀ {m}, Ctx ζ k 0 m → Prop} {Known : ∀ {κ : IndSig}, Head ζ (.inductive κ) → Prop}
  (T : Transfers E J R us Good Known)
include T

theorem convType {a b A B : Expr ζ ℓ n} (h : RelType R Γ A B) (hab : R Γ a b A) : R Γ a b B := by
  induction h with
  | single h =>
    obtain ⟨_, h⟩ := h
    exact T.conv h hab
  | tail _ h ih => exact T.conv h.choose_spec ih

end Transfers

theorem IndArgs.former_apps {a : IndArgs ζ ℓ n ι} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {s : Fin ι.nsorts}
    {is : Subst ζ ℓ (ι.nindices s) n}
    (hp : ∀ p, E[Γ] ⊢ a.params p : (a.block E).paramType a.levels a.params p)
    (hi : ∀ i, E[Γ] ⊢ is i : (a.block E).indexType a.levels s a.params is i) :
    E[Γ] ⊢ (a.former E s).apps is ≡ a.ind s is : .sort (a.block E).level{a.levels} := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have h := Ctx.lam_applyFamily (.id hΓ) (hB.indexTele (s := s) hp) (xs := is) (fun i => by simpa using hi i)
    (.indDF (a₁ := a.subst (Subst.wkN _)) (a₂ := a.subst (Subst.wkN _)) rfl rfl (Defeq.params_wkN hp) (hB.indexVars s hp))
  have he : Subst.comp (Expr.boundVars n (ι.nindices s) 0) (Fin.append (n := ι.nindices s) Subst.id is) = is := by
    funext i
    simp [Expr.boundVars]
  simpa [IndArgs.former, he] using! h

theorem transfers (hE : EnvWF E) {k : Nat} (us : Param k → Level ℓ) :
    Transfers E (typing E) (typing E) us (fun Θ => E[Θ] ⊢ ok) (fun _ => True) where
  snoc h hA := .snoc h ⟨_, hA⟩
  subst hΘ h hσ := (h.instLevel us).substitution_congr (hΘ.instLevel us) hσ
  symm h := h.symm
  trans h k := h.trans k
  conv h k := .defeqDF h k
  typed h := h
  last h := CtxWF.varLast h
  wk h := h.wk _
  ind _ hη hl hp hi := .indDF hη hl hp hi
  former _ hΓ hp hi := IndArgs.former_apps hE hΓ hp hi
  index {_ _ _ a _ _ _} _ hp hi i := indexType_congr (hE.entryWF a.head).block i hp hi
  param {_ _ _ a₁ a₂} _ hη hl hp p := by
    obtain ⟨η, us, ps⟩ := a₁
    obtain ⟨η', us', ps'⟩ := a₂
    dsimp only at hη hl hp
    subst hη hl
    exact paramType_congr (hE.entryWF η).block p hp

section

variable {J : TypingRel ζ ι.nlevels} {R : TypingRel ζ ℓ} {us : Fin ι.nlevels → Level ℓ}
  {Good : ∀ {m}, Ctx ζ ι.nlevels 0 m → Prop} {Known : ∀ {κ : IndSig}, Head ζ (.inductive κ) → Prop}

/-- What is known of the parameters and the types of a block at given arguments. -/
structure ArgsOK (R : TypingRel ζ ℓ) (Known : ∀ {κ : IndSig}, Head ζ (.inductive κ) → Prop) (E : Env ζ)
    (Γ : Ctx ζ ℓ 0 n) (a : IndArgs ζ ℓ n ι) : Prop where
  known : ∀ g, Known (a.grp E g).head
  params : ∀ g p, R Γ ((a.grp E g).params p) ((a.grp E g).params p)
    (((a.grp E g).block E).paramType (a.grp E g).levels (a.grp E g).params p)
  base : ∀ v, R Γ (a.base E v) (a.base E v) (((a.block E).ctx{a.levels}.get v).subst (a.base E))

theorem ArgsOK.wk {a : IndArgs ζ ℓ n ι} (T : Transfers E J R us Good Known) (h : ArgsOK R Known E Γ a)
    (A : Expr ζ ℓ n) : ArgsOK R Known E (Γ.snoc A) (a.subst Subst.wk) where
  known g := by rw [← IndArgs.grp_subst]; exact h.known g
  params g p := by
    rw [← IndArgs.grp_subst]
    have h := T.wk (A := A) (h.params g p)
    rw [← Expr.subst_wk, ← Expr.subst_wk, paramType_subst] at h
    exact h
  base v := by
    rw [← IndArgs.base_subst]
    have h := T.wk (A := A) (h.base v)
    rw [← Expr.subst_wk, ← Expr.subst_wk, Expr.subst_subst] at h
    exact h

theorem Inductive.Pos.typed {I : Inductive ζ ι} {Θ : Ctx ζ ι.nlevels 0 m} {S t u φ}
    (h : I.Pos E J Θ S t u φ) : ∃ e, J Θ t e (.sort u) := by
  cases h with
  | const e h => exact ⟨_, h⟩
  | pi _ _ _ _ h => exact ⟨_, h⟩
  | type _ _ _ h => exact ⟨_, h⟩
  | nest _ _ _ _ _ h => exact ⟨_, h⟩

/-- A derivation of positivity shows how the field recurses. -/
theorem Inductive.Pos.hypEq {I : Inductive ζ ι} (T : Transfers E J R us Good Known) (hI : Good I.ctx) {m : Nat}
    {Θ : Ctx ζ ι.nlevels 0 m} {S : Roles ζ ι m} {t u φ} (h : I.Pos E J Θ S t u φ) :
    ∀ {φ' τ}, I.FormEq E J Θ τ φ φ' → Good Θ →
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n} {a : IndArgs ζ ℓ n ι} {σ₁ σ₂ : Subst ζ ℓ m n}, a.block E = I → a.levels = us →
      ArgsOK R Known E Γ a → E[Γ] ⊢ ok →
      (∀ v, R Γ (σ₁ v) (σ₂ v) ((Θ{us}.get v).subst σ₁)) → Subst.comp τ{us} σ₁ = a.base E → S.OK E a σ₁ →
      HypEq R E Γ a (t{us}.subst σ₁) (φ'{us}.subst σ₁) (φ'{us}.subst σ₂) := by
  induction h using Pos.rec (motive_2 := fun _ _ _ _ _ _ => True) with
  | const e h ho =>
    intro φ' τ hf _ n Γ a σ₁ σ₂ _ _ _ _ _ _ _
    cases hf
    exact .const
  | @pi m Θ S t φ A b v w ht hA ho hb' ih =>
    intro φ' τ hf hΘ n Γ a σ₁ σ₂ hb hl hp hΓ hσ hτ hS
    cases hf with | pi hA' hf =>
    have hσ₁ v := T.trans (hσ v) (T.symm (hσ v))
    have hA₀ := T.subst hΘ hA hσ₁
    have hΓ' : E[Γ.snoc (A{us}.subst σ₁)] ⊢ ok := .snoc hΓ ⟨_, T.typed hA₀⟩
    have hσ' : ∀ v, R (Γ.snoc (A{us}.subst σ₁)) (σ₁.lift v) (σ₂.lift v) (((Θ.snoc A){us}.get v).subst σ₁.lift) := by
      intro v
      cases v using Fin.lastCases with
      | last => simpa [Expr.wk_subst, ← Expr.subst_wk] using! T.last hΓ'
      | cast v => simpa [Expr.wk_subst, ← Expr.subst_wk] using! T.wk (A := A{us}.subst σ₁) (hσ v)
    have ⟨e, he⟩ := hb'.typed
    have hB := T.subst (T.snoc hΘ hA) he fun v => T.trans (hσ' v) (T.symm (hσ' v))
    refine .pi (T.subst hΘ ht hσ₁) (T.subst hΘ hA' hσ₁) (T.subst hΘ hA' hσ) (T.trans hB (T.symm hB)) ?_
    refine ih hf (T.snoc hΘ hA) hb hl (hp.wk T _) hΓ' hσ' ?_ ?_
    · rw [Subst.instL_comp, Subst.wk_instL, ← IndArgs.base_subst, ← hτ, Subst.comp_assoc, Subst.comp_assoc]
      congr 1
      funext v
      simp [Subst.comp, Expr.subst_wk]
    · intro v
      cases v using Fin.lastCases with
      | last => simp only [Roles.snoc, Fin.snoc_last]
      | cast v =>
        have h := hS v
        simp only [Roles.snoc, Fin.snoc_castSucc]
        cases hv : S v with
        | param w =>
          rw [hv] at h
          simp only [Role.subst]
          simp [h, Subst.comp, Expr.subst_wk]
        | type k =>
          rw [hv] at h
          simp only [Role.subst]
          simp [h, ← IndArgs.grp_subst, ← IndArgs.former_subst, Expr.subst_wk]
        | field φ => trivial
  | @type m Θ S t u x k is ht hx ho =>
    intro φ' τ hf hΘ n Γ a σ₁ σ₂ hb hl hp hΓ hσ hτ hS
    cases hf with | recur hi =>
    subst hb hl
    have hσ₁ v := T.trans (hσ v) (T.symm (hσ v))
    have h₁ i := T.subst hΘ (hi i) hσ₁
    have h₂ i := T.subst hΘ (hi i) hσ
    simp only [a.classIndexType_eq E rfl hτ] at h₁ h₂
    have hq := hp.params k.1
    refine .recur ?_ fun i => T.convType (T.index (hp.known k.1) hq h₁ i) (T.trans (T.symm (h₁ i)) (h₂ i))
    have hr : σ₁ x = (a.grp E k.1).former E k.2 := by
      have hr := hS x
      rwa [hx] at hr
    have ht := T.subst hΘ ht hσ₁
    rw [Expr.instL_apps, Expr.subst_apps] at ht
    change R Γ _ ((σ₁ x).apps _) _ at ht
    rw [hr] at ht
    exact .tail (.tail (.single ⟨_, ht⟩)
      ⟨_, T.former (hp.known k.1) hΓ hq fun i => T.trans (h₁ i) (T.symm (h₁ i))⟩)
      ⟨_, T.ind (hp.known k.1) rfl rfl hq h₁⟩
  | @nest m Θ S t m₀ Γ₀ R₀ ρ g a₀ s is ht ha ho hr hcl heq _ _ =>
    intro φ' τ hf hΘ n Γ a σ₁ σ₂ hb hl hp hΓ hσ hτ hS
    cases hf with | recur hi =>
    subst hb hl
    have hσ₁ v := T.trans (hσ v) (T.symm (hσ v))
    have h₁ i := T.subst hΘ (hi i) hσ₁
    have h₂ i := T.subst hΘ (hi i) hσ
    simp only [a.classIndexType_eq E rfl hτ] at h₁ h₂
    have hq := hp.params (some g)
    refine .recur (k := ⟨some g, s⟩) ?_ fun i =>
      T.convType (T.index (hp.known (some g)) hq h₁ i) (T.trans (T.symm (h₁ i)) (h₂ i))
    have ht := T.subst hΘ ht hσ₁
    have hs : Subst.comp (fun v => .var (ρ v)) σ₁ = Subst.comp ((a.block E).close E R₀){a.levels} (a.base E) := by
      funext v
      have h₁ := hr.roles v
      have h₂ := hS (ρ v)
      change σ₁ (ρ v) = ((a.block E).close E R₀ v){a.levels}.subst (a.base E)
      cases hv : R₀ v with
      | param w =>
        rw [hv] at h₁
        rw [h₁] at h₂
        simp only [close, hv]
        exact h₂.trans (Fin.append_left _ _ w).symm
      | type k =>
        rw [hv] at h₁
        rw [h₁] at h₂
        simp only [close, hv]
        exact h₂.trans (a.former_base E k).symm
      | field φ => rw [hv] at h₁; exact h₁.elim
    have he p : ((a₀.params p).subst fun v => .var (ρ v)){a.levels}.subst σ₁ =
        (a₀.params p){a.levels}.subst (Subst.comp ((a.block E).close E R₀){a.levels} (a.base E)) := by
      rw [Expr.instL_subst, Expr.subst_subst, ← hs]
      rfl
    let b₀ : IndArgs ζ ℓ n (ι.insts g) := ⟨a₀.head, a₀.levels{a.levels},
        fun p => ((a₀.params p).subst fun v => .var (ρ v)){a.levels}.subst σ₁⟩
    have h₀ : b₀.head = (a.grp E (some g)).head := heq.head
    have hpar : ∀ p, R Γ (b₀.params p) ((a.grp E (some g)).params p) ((b₀.block E).paramType b₀.levels b₀.params p) := by
      intro p
      have h := T.subst hI (heq.params p) hp.base
      simp only [paramType_instL, paramType_subst] at h
      simp only [b₀, he]
      simpa [Subst.comp, IndArgs.grp] using! h
    have hl₀ : b₀.levels = (a.grp E (some g)).levels := congrArg (·{a.levels}) heq.levels
    have hrev p := T.convType (T.param (h₀ ▸ hp.known (some g)) h₀ hl₀ hpar p) (T.symm (hpar p))
    exact .tail (.tail (.single ⟨_, ht⟩) ⟨_, T.symm (T.ind (hp.known (some g)) h₀.symm hl₀.symm hrev
      fun i => T.trans (h₁ i) (T.symm (h₁ i)))⟩) ⟨_, T.ind (hp.known (some g)) rfl rfl hq h₁⟩
  | mk => trivial

end

variable {a : IndArgs ζ ℓ n ι} (hE : EnvWF E)
include hE

theorem IndArgsEq.grpBase {a₁ a₂ : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a₁ a₂) (g : ι.Grp) :
    E[Γ] ⊢ a₁.grpBase E g ≡ a₂.grpBase E g ⊣
      ((a₁.block E).ambCtx g ++ ((a₁.block E).group E g).fams){a₁.levels} := by
  cases g with
  | none => exact h.base hE
  | some g =>
    rw [Ctx.instL_append]
    apply SubstEq.extendFamily (h.base hE)
    intro s
    have hf := (h.grp hE (some g)).former hE s
    have e : ((((a₁.block E).group E (some g)).fams){a₁.levels}.proj s).subst
        (Fin.append (a₁.base E) fun j => (a₁.grp E (some g)).former E (j.castLE s.isLt.le)) =
        (((a₁.grp E (some g)).block E).indexTele (a₁.grp E (some g)).levels s (a₁.grp E (some g)).params).pi
          (.sort ((a₁.grp E (some g)).block E).level{(a₁.grp E (some g)).levels}) := by
      simp [Group.fams, Ctx.ofTypes, Ctx.pi_subst, indexTele, group, Group.inst, IndArgs.grp, Expr.subst]
      rfl
    exact e ▸ hf

theorem IndArgsEq.grpSubst {a₁ a₂ : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a₁ a₂) (g : ι.Grp)
    {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)} {fs₁ fs₂ : Subst ζ ℓ ((ι.sigOf g).nfields s c) n}
    (hf : ∀ f, E[Γ] ⊢ fs₁ f ≡ fs₂ f : (a₁.grp E g).fieldType E s c fs₁ f) {count : Nat}
    (hc : count ≤ (ι.sigOf g).nfields s c) :
    E[Γ] ⊢ Fin.append (a₁.grpBase E g) (fun j : Fin count => fs₁ (j.castLE hc)) ≡
      Fin.append (a₂.grpBase E g) (fun j => fs₂ (j.castLE hc)) ⊣
      ((a₁.block E).ambCtx g ++ ((a₁.block E).group E g).fams ++
        ((a₁.block E).group E g).tele s c count hc){a₁.levels} := by
  rw [Ctx.instL_append]
  apply SubstEq.extendFamily (h.grpBase hE g)
  intro f
  have h := hf (f.castLE hc)
  rw [← a₁.type_group] at h
  simpa [Group.tele] using h

theorem InductiveWF.groupTele {I : Inductive ζ ι} (hB : InductiveWF E I) (g : ι.Grp) (s c) (count : Nat) (hc) :
    E[I.ambCtx g ++ (I.group E g).fams ++ (I.group E g).tele s c count hc] ⊢ ok := by
  cases g with
  | none => exact (hB.tele s c count hc).appendCtxWF hB.ctxWF
  | some g =>
    have hp : ∀ p, E[I.ctx] ⊢ (I.inst g).params p :
      ((I.inst g).block E).paramType (I.inst g).levels (I.inst g).params p := (hB.insts g).params
    have hC : InductiveWF E ((I.inst g).block E) := (hE.entryWF _).block
    have hσ := paramSubstEq hp
    have hf := hC.fams.instLevel (Q := fun _ => True) (I.inst g).levels fun _ => trivial
    have ht := (hC.tele s c count hc).instLevel (Q := fun _ => True) (I.inst g).levels fun _ => trivial
    rw [Inductive.ctx, Ctx.instL_append] at ht
    have h₁ := hf.substitution hσ
    have h₂ := ht.substitution (hσ.liftN hf)
    have h := h₂.appendCtxWF (h₁.appendCtxWF hB.ctxWF)
    have e₁ : Ctx.substN (I.inst g).params _ ((I.inst g).block E).types.fams{(I.inst g).levels} =
        (I.group E (some g)).fams := by
      simp [Group.fams, group, Group.inst, Ctx.pi_subst, Expr.subst]
    have e₂ : Ctx.substN ((I.inst g).params.liftN _) _ (((I.inst g).block E).types.tele s c count hc){(I.inst g).levels} =
        (I.group E (some g)).tele s c count hc := by
      simp [Group.tele, group, Group.inst, Ctx.ofEntries_substN]
    rw [e₁, e₂] at h
    exact h

omit hE in
/-- Fields of equal types recurse in equal ways. -/
theorem BlockWF.hypEq {J : TypingRel ζ ι.nlevels} {R : TypingRel ζ ℓ} {us : Fin ι.nlevels → Level ℓ}
    {Good : ∀ {m}, Ctx ζ ι.nlevels 0 m → Prop} {Known : ∀ {κ : IndSig}, Head ζ (.inductive κ) → Prop}
    {F₁ F₂ : Eliminator ζ ℓ n ι} (T : Transfers E J R us Good Known) (hB : BlockWF J E (F₁.args.block E))
    (hl : F₁.args.levels = us) (hη : F₁.args.head = F₂.args.head) (hl₂ : F₁.args.levels = F₂.args.levels)
    (hG : Good (F₁.args.block E).ctx) (hA : ArgsOK R Known E Γ F₁.args) (hΓ : E[Γ] ⊢ ok)
    {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
    {fs₁ fs₂ : Subst ζ ℓ ((ι.sigOf g).nfields s c) n} (f)
    (hT : Good ((F₁.args.block E).ambCtx g ++ ((F₁.args.block E).group E g).fams ++
      ((F₁.args.block E).group E g).tele s c f.val f.isLt.le))
    (hσ : ∀ v, R Γ (Fin.append (F₁.args.grpBase E g) (fun j : Fin f.val => fs₁ (j.castLE f.isLt.le)) v)
      (Fin.append (F₂.args.grpBase E g) (fun j : Fin f.val => fs₂ (j.castLE f.isLt.le)) v)
      ((((F₁.args.block E).ambCtx g ++ ((F₁.args.block E).group E g).fams ++
        ((F₁.args.block E).group E g).tele s c f.val f.isLt.le){us}.get v).subst
          (Fin.append (F₁.args.grpBase E g) fun j : Fin f.val => fs₁ (j.castLE f.isLt.le)))) :
    HypEq R E Γ F₁.args ((F₁.args.grp E g).fieldType E s c fs₁ f) (F₁.form E g s c fs₁ f) (F₂.form E g s c fs₂ f) := by
  subst hl
  cases hB.positive g with | mk φ hp _ hfe =>
  have hfe := hfe s c f
  rw [Subst.liftN_id, Subst.liftN_id, Form.subst_id] at hfe
  have hh := (hp s c f).hypEq T hG hfe hT (a := F₁.args) rfl rfl hA hΓ hσ ?_ ?_
  · rw [F₁.args.type_group E g s c f fs₁] at hh
    have e (F : Eliminator ζ ℓ n ι) (fs : Subst ζ ℓ ((ι.sigOf g).nfields s c) n)
        (he : F.args.head = F₁.args.head) (hl : F.args.levels = F₁.args.levels) :
        ((F₁.args.block E).groupForm g s c f){F₁.args.levels}.subst
          (Fin.append (F.args.grpBase E g) fun j => fs (j.castLE f.isLt.le)) = F.form E g s c fs f := by
      simp only [groupForm, Eliminator.form, Form.instL_subst, Form.subst_subst, IndArgs.block, he, hl]
      congr 1
      funext v
      cases v using Fin.addCases with
      | left v =>
        have h₁ := F.args.amb_castLE (E := E) g (by cases g <;> simp [Inductive.amb])
        cases g with
        | none => simp [Subst.comp, Expr.subst, IndArgs.grpBase, IndArgs.amb]
        | some g => simp [Subst.comp, Expr.subst, IndArgs.grpBase, IndArgs.amb, IndArgs.base]
      | right j => simp [Subst.comp, Expr.subst]
    rw [e F₁ fs₁ rfl rfl, e F₂ fs₂ hη.symm hl₂.symm] at hh
    exact hh
  · funext v
    cases g with
    | none =>
      simp [Subst.comp, embed, Expr.subst, IndArgs.grpBase, IndArgs.amb, IndArgs.base]
      rfl
    | some g => simp [Subst.comp, embed, Expr.subst, IndArgs.grpBase, IndArgs.amb]
  · intro v
    cases v using Fin.addCases with
    | right j => simp only [Roles.fields, Fin.append_right]
    | left v =>
      cases v using Fin.addCases with
      | right s =>
        simp only [Roles.fields, Roles.bind, Fin.append_left, Fin.append_right, Role.subst]
        exact Fin.append_right _ _ s
      | left v =>
        simp only [Roles.fields, Roles.bind, Fin.append_left]
        cases g with
        | none =>
          simp only [ambRoles, Role.subst]
          exact Fin.append_left _ _ v
        | some g =>
          cases v using Fin.addCases with
          | left w =>
            simp only [ambRoles, Roles.bind, Fin.append_left, Role.subst]
            exact (Fin.append_left _ _ _).trans (Fin.append_left _ _ w)
          | right t =>
            simp only [ambRoles, Roles.bind, Fin.append_right, Role.subst]
            exact (Fin.append_left _ _ _).trans (Fin.append_right _ _ t)

theorem IndArgsEq.hypEq {F₁ F₂ : Eliminator ζ ℓ n ι} (h : IndArgsEq E Γ F₁.args F₂.args) (hΓ : E[Γ] ⊢ ok)
    {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
    {fs₁ fs₂ : Subst ζ ℓ ((ι.sigOf g).nfields s c) n}
    (hf : ∀ f, E[Γ] ⊢ fs₁ f ≡ fs₂ f : (F₁.args.grp E g).fieldType E s c fs₁ f) (f) :
    HypEq (typing E) E Γ F₁.args ((F₁.args.grp E g).fieldType E s c fs₁ f) (F₁.form E g s c fs₁ f)
      (F₂.form E g s c fs₂ f) := by
  have hB : InductiveWF E (F₁.args.block E) := (hE.entryWF _).block
  have h₁ : IndArgsEq E Γ F₁.args F₁.args := ⟨rfl, rfl, fun p => (h.params p).left⟩
  exact hB.hypEq (transfers hE _) rfl h.head h.levels hB.ctxWF
    ⟨fun _ => trivial, fun g => (h₁.grp hE g).params, h₁.base hE⟩ hΓ f (hB.groupTele hE g s c f.val f.isLt.le)
    (h.grpSubst hE g hf f.isLt.le)

/-- Two eliminators whose arguments and motives agree. -/
structure MotivesEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F₁ F₂ : Eliminator ζ ℓ n ι) : Prop where
  args : IndArgsEq E Γ F₁.args F₂.args
  level : F₁.level = F₂.level
  motives : ∀ k, E[Γ] ⊢ F₁.motive k ≡ F₂.motive k : F₁.motiveType E k

structure EliminatorEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) (F₁ F₂ : Eliminator ζ ℓ n ι) : Prop
    extends MotivesEq E Γ F₁ F₂ where
  allowed : (F₁.args.block E).RecAllowed F₁.level
  minors : ∀ g s c, E[Γ] ⊢ F₁.minor g s c ≡ F₂.minor g s c : F₁.minorType E g s c

variable {F₁ F₂ : Eliminator ζ ℓ n ι}

omit hE in
theorem MotivesEq.subst {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (h : MotivesEq E Γ F₁ F₂) (hσ : E[Δ] ⊢ σ ⊣ Γ) :
    MotivesEq E Δ (F₁.subst σ) (F₂.subst σ) :=
  ⟨⟨h.args.head, h.args.levels, fun p => by simpa using! (h.args.params p).substitution hσ⟩, h.level,
    fun k => by simpa using (h.motives k).substitution hσ⟩

omit hE in
theorem EliminatorEq.subst {Δ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m} (h : EliminatorEq E Γ F₁ F₂) (hσ : E[Δ] ⊢ σ ⊣ Γ) :
    EliminatorEq E Δ (F₁.subst σ) (F₂.subst σ) :=
  ⟨h.toMotivesEq.subst hσ, h.allowed, fun g s c => by simpa using (h.minors g s c).substitution hσ⟩

/-- Both sides are absent or related. -/
inductive OptRel {α β : Type _} (P : α → β → Prop) : Option α → Option β → Prop
  | none : OptRel P none none
  | some {a b} : P a b → OptRel P (some a) (some b)

omit hE in
theorem HypEq.result {a : IndArgs ζ ℓ n ι} {t x₁ x₂ k} {is₁ is₂ : Subst ζ ℓ (ι.ar k) n}
    (hF : MotivesEq E Γ F₁ F₂) (ha : F₁.args = a) (ht : E[Γ] ⊢ t ≡ (a.grp E k.1).ind k.2 is₁ typ)
    (hi : ∀ i, E[Γ] ⊢ is₁ i ≡ is₂ i :
      ((a.grp E k.1).block E).indexType (a.grp E k.1).levels k.2 (a.grp E k.1).params is₁ i)
    (hx : E[Γ] ⊢ x₁ ≡ x₂ : t) :
    E[Γ] ⊢ Inductive.motiveResult (F₁.motive k) is₁ x₁ ≡ Inductive.motiveResult (F₂.motive k) is₂ x₂ :
      .sort F₁.level := by
  subst ha
  exact motiveResult_congr (hF.motives k) hi (ht.conv hx)

theorem HypEq.types {a : IndArgs ζ ℓ n ι} {t φ₁ φ₂} (h : HypEq (typing E) E Γ a t φ₁ φ₂) :
    ∀ {F₁ F₂ : Eliminator ζ ℓ n ι} {x₁ x₂}, F₁.args = a → MotivesEq E Γ F₁ F₂ → E[Γ] ⊢ ok → E[Γ] ⊢ x₁ ≡ x₂ : t →
      OptRel (fun A₁ A₂ => E[Γ] ⊢ A₁ ≡ A₂ typ) (φ₁.ihType F₁.motive x₁) (φ₂.ihType F₂.motive x₂) := by
  induction h with
  | const => exact fun _ _ _ _ => .none
  | @pi n Γ a t A A₁ A₂ b φ₁ φ₂ _ _ _ ht h₁ h₂ _ _ ih =>
    have ht := TypeEq.ofDefEq ht
    have h₁ := TypeEq.ofDefEq h₁
    have h₂ := TypeEq.ofDefEq h₂
    intro F₁ F₂ x₁ x₂ ha hF hΓ hx
    have hx' : E[Γ.snoc A] ⊢ .app x₁.wk (.var (Fin.last n)) ≡ .app x₂.wk (.var (Fin.last n)) : b := by
      have hx : E[Γ.snoc A] ⊢ x₁.wk ≡ x₂.wk : .forallE A.wk (b.wkFrom n) := by
        simpa [Expr.wk] using (ht.conv hx).wk A
      have h := hx.app (CtxWF.varLast (.snoc hΓ h₁.left))
      rwa [Expr.inst_wkFrom_last] at h
    have h := ih (F₁ := F₁.subst Subst.wk) (F₂ := F₂.subst Subst.wk) (by simp [← ha])
      (hF.subst (.wk A hΓ)) (.snoc hΓ h₁.left) hx'
    simp only [Expr.subst_wk] at h
    simp only [Form.ihType]
    cases h₃ : φ₁.ihType (fun k => (F₁.motive k).wk) (.app x₁.wk (.var (Fin.last n))) <;>
      cases h₄ : φ₂.ihType (fun k => (F₂.motive k).wk) (.app x₂.wk (.var (Fin.last n))) <;>
      rw [h₃, h₄] at h
    · exact .none
    · cases h
    · cases h
    · cases h with | some h =>
      exact .some ((TypeEq.forallE_congr (h₁.symm.trans h₂) (h₁.snocConvTy h)))
  | @recur n Γ a t k is₁ is₂ ht hi =>
    intro F₁ F₂ x₁ x₂ ha hF hΓ hx
    exact .some (.ofDefEq (HypEq.result hF ha ht hi hx))

/-- The recursors of an eliminator. -/
abbrev Eliminator.recs (F : Eliminator ζ ℓ n ι) : Recs ζ ℓ ι.ar n := fun σ => (F.subst σ).apply

omit hE in
theorem Eliminator.recs_wk (F : Eliminator ζ ℓ n ι) :
    (fun {m} => (F.subst Subst.wk).recs (m := m)) = fun {_} σ => F.recs (Subst.wk.comp σ) := by
  funext m σ
  simp [recs]

theorem HypEq.terms {a : IndArgs ζ ℓ n ι} {t φ₁ φ₂} (h : HypEq (typing E) E Γ a t φ₁ φ₂) :
    ∀ {F₁ F₂ : Eliminator ζ ℓ n ι} {x₁ x₂}, F₁.args = a → EliminatorEq E Γ F₁ F₂ → E[Γ] ⊢ ok → E[Γ] ⊢ x₁ ≡ x₂ : t →
      (φ₁.ihType F₁.motive x₁ = none ∧ φ₁.ihTerm F₁.recs x₁ = none ∧ φ₂.ihTerm F₂.recs x₂ = none) ∨
      ∃ A e₁ e₂, φ₁.ihType F₁.motive x₁ = some A ∧ φ₁.ihTerm F₁.recs x₁ = some e₁ ∧
        φ₂.ihTerm F₂.recs x₂ = some e₂ ∧ E[Γ] ⊢ e₁ ≡ e₂ : A := by
  induction h with
  | const => exact fun _ _ _ _ => .inl ⟨rfl, rfl, rfl⟩
  | @pi n Γ a t A A₁ A₂ b φ₁ φ₂ _ _ _ ht h₁ h₂ _ _ ih =>
    have ht := TypeEq.ofDefEq ht
    have h₁ := TypeEq.ofDefEq h₁
    have h₂ := TypeEq.ofDefEq h₂
    intro F₁ F₂ x₁ x₂ ha hF hΓ hx
    have hx' : E[Γ.snoc A] ⊢ .app x₁.wk (.var (Fin.last n)) ≡ .app x₂.wk (.var (Fin.last n)) : b := by
      have hx : E[Γ.snoc A] ⊢ x₁.wk ≡ x₂.wk : .forallE A.wk (b.wkFrom n) := by
        simpa [Expr.wk] using (ht.conv hx).wk A
      have h := hx.app (CtxWF.varLast (.snoc hΓ h₁.left))
      rwa [Expr.inst_wkFrom_last] at h
    have h := ih (F₁ := F₁.subst Subst.wk) (F₂ := F₂.subst Subst.wk) (by simp [← ha])
      (hF.subst (.wk A hΓ)) (.snoc hΓ h₁.left) hx'
    simp only [Expr.subst_wk, Eliminator.recs_wk] at h
    simp only [Form.ihType, Form.ihTerm]
    obtain ⟨e₁, e₂, e₃⟩ | ⟨B, b₁, b₂, e₁, e₂, e₃, h⟩ := h
    · exact .inl ⟨by rw [e₁]; rfl, by rw [e₂]; rfl, by rw [e₃]; rfl⟩
    · exact .inr ⟨_, _, _, by rw [e₁]; rfl, by rw [e₂]; rfl, by rw [e₃]; rfl,
        TypeEq.lam_congr (h₁.symm.trans h₂) (Defeq.snocConvTy h₁ h)⟩
  | @recur n Γ a t k is₁ is₂ ht hi =>
    intro F₁ F₂ x₁ x₂ ha hF hΓ hx
    subst ha
    refine .inr ⟨_, _, _, rfl, rfl, rfl, ?_⟩
    simpa [Eliminator.recs] using
      Defeq.recr hF.args hF.level hF.allowed hF.motives hF.minors hi (TypeEq.conv ht hx)

/-! ### Lists of hypotheses -/

/-- Equal arguments for the functions `Expr.arrows As`. -/
inductive ListEq (E : Env ζ) (Γ : Ctx ζ ℓ 0 n) : List (Expr ζ ℓ n) → List (Expr ζ ℓ n) → List (Expr ζ ℓ n) → Prop
  | nil : ListEq E Γ [] [] []
  | cons {A e₁ e₂ As es₁ es₂} : E[Γ] ⊢ e₁ ≡ e₂ : A → ListEq E Γ As es₁ es₂ →
    ListEq E Γ (A :: As) (e₁ :: es₁) (e₂ :: es₂)

omit hE in
theorem ListEq.appList {As es₁ es₂} (h : ListEq E Γ As es₁ es₂) {f₁ f₂ B : Expr ζ ℓ n}
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : .arrows As B) : E[Γ] ⊢ f₁.appList es₁ ≡ f₂.appList es₂ : B := by
  induction h generalizing f₁ f₂ with
  | nil => exact hf
  | cons he _ ih => exact ih (by simpa using! hf.app he)

omit hE in
theorem TypeEq.arrows {As Bs : List (Expr ζ ℓ n)} (h : List.Forall₂ (fun A B => E[Γ] ⊢ A ≡ B typ) As Bs)
    (hΓ : E[Γ] ⊢ ok) {A B : Expr ζ ℓ n} (hr : E[Γ] ⊢ A ≡ B typ) : E[Γ] ⊢ .arrows As A ≡ .arrows Bs B typ := by
  induction h with
  | nil => exact hr
  | cons h _ ih => exact .forallE_congr h (by
      rw [← Expr.subst_wk, ← Expr.subst_wk]
      exact ih.substitution (.wk _ hΓ))

omit hE in
theorem OptRel.filterMap {α β γ : Type _} {P : β → γ → Prop} {f : α → Option β} {g : α → Option γ}
    (h : ∀ a, OptRel P (f a) (g a)) (l : List α) : List.Forall₂ P (l.filterMap f) (l.filterMap g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have h := h a
    simp only [List.filterMap_cons]
    cases hf : f a <;> cases hg : g a <;> rw [hf, hg] at h
    · exact ih
    · cases h
    · cases h
    · cases h with | some h => exact .cons h ih

section

variable (hΓ : E[Γ] ⊢ ok) {g : ι.Grp} {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
  {fs₁ fs₂ : Subst ζ ℓ ((ι.sigOf g).nfields s c) n}
  (hf : ∀ f, E[Γ] ⊢ fs₁ f ≡ fs₂ f : (F₁.args.grp E g).fieldType E s c fs₁ f)
include hΓ hf

theorem MotivesEq.ihTypes (h : MotivesEq E Γ F₁ F₂) :
    List.Forall₂ (fun A B => E[Γ] ⊢ A ≡ B typ) (F₁.ihTypes E g s c fs₁) (F₂.ihTypes E g s c fs₂) :=
  OptRel.filterMap (fun f => (h.args.hypEq hE hΓ hf f).types hE rfl h hΓ (hf f)) _

theorem EliminatorEq.ihTerms (h : EliminatorEq E Γ F₁ F₂) :
    ListEq E Γ (F₁.ihTypes E g s c fs₁) (F₁.ihTerms E g s c fs₁) (F₂.ihTerms E g s c fs₂) := by
  unfold Eliminator.ihTypes Eliminator.ihTerms
  induction List.finRange ((ι.sigOf g).nfields s c) with
  | nil => exact .nil
  | cons f l ih =>
    simp only [List.filterMap_cons]
    obtain ⟨e₁, e₂, e₃⟩ | ⟨A, b₁, b₂, e₁, e₂, e₃, he⟩ := (h.args.hypEq hE hΓ hf f).terms hE rfl h hΓ (hf f)
    · rw [e₁, e₂, e₃]
      exact ih
    · rw [e₁, e₂, e₃]
      exact .cons he ih

theorem MotivesEq.iotaType (h : MotivesEq E Γ F₁ F₂) :
    E[Γ] ⊢ F₁.iotaType E g s c fs₁ ≡ F₂.iotaType E g s c fs₂ : .sort F₁.level :=
  motiveResult_congr (h.motives ⟨g, s⟩) ((h.args.grp hE g).target hE hf) ((h.args.grp hE g).ctor hE hf)

end

theorem IndArgsEq.fieldTele {a₁ a₂ : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a₁ a₂) (s : Fin ι.nsorts)
    (c : Fin (ι.nctors s)) : TeleEq E Γ (a₁.fieldTele E s c) (a₂.fieldTele E s c) := by
  have hB : InductiveWF E (a₁.block E) := (hE.entryWF _).block
  have ht := ((hB.tele s c _ le_rfl).instLevel (Q := fun _ => True) a₁.levels fun _ => trivial).substN_congr
    (hB.ctxWF.instLevel _) (h.base hE)
  simpa [IndArgs.fieldTele, Group.tele, IndArgs.block, Ctx.ofEntries_substN, ← h.head, ← h.levels] using! ht

omit hE in
theorem IndArgs.get_fieldTele {a : IndArgs ζ ℓ n ι} (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f) :
    (Γ ++ a.fieldTele E s c).get (f.natAdd n) =
      (a.subst (Subst.wkN _)).fieldType E s c (Expr.boundVars n _ 0) f := by
  have h := Ctx.get_subst_append_right Γ (a.fieldTele E s c) (Subst.wkN _) (Expr.boundVars n (ι.nfields s c) 0) f
  rw [Subst.append_wkN_boundVars, Expr.subst_id] at h
  rw [h, IndArgs.fieldTele, Ctx.proj_ofEntries, IndArgs.fieldType, Expr.subst_subst, Subst.liftN_comp_append,
    IndArgs.base_subst]

theorem IndArgsEq.fieldVars {a : IndArgs ζ ℓ n ι} (h : IndArgsEq E Γ a a) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (hΓ : E[Γ] ⊢ ok) (f) :
    E[Γ ++ a.fieldTele E s c] ⊢ (Expr.boundVars n (ι.nfields s c) 0 f) :
      (a.subst (Subst.wkN _)).fieldType E s c (Expr.boundVars n _ 0) f := by
  have hv := CtxWF.var (f.natAdd n) ((h.fieldTele hE s c).left.appendCtxWF hΓ)
  rw [IndArgs.get_fieldTele] at hv
  exact hv

omit hE in
theorem SubstWF.wkN {k : Nat} (hΓ : E[Γ] ⊢ ok) (Δ : Ctx ζ ℓ n (n + k)) : E[Γ ++ Δ] ⊢ Subst.wkN k ⊣ Γ :=
  fun v => Defeq.subst_renames (Subst.renames_wkN Δ) (CtxWF.var v hΓ)

omit hE in
theorem TeleEq.refl_left {Δ₁ Δ₂ : Ctx ζ ℓ n m} (h : TeleEq E Γ Δ₁ Δ₂) : TeleEq E Γ Δ₁ Δ₁ := by
  induction h with
  | nil => exact .nil
  | snoc _ h ih => exact .snoc ih (h.imp fun _ h => h.left)

omit hE in
theorem TeleEq.pi_typ {Δ₁ Δ₂ : Ctx ζ ℓ n m} (h : TeleEq E Γ Δ₁ Δ₂) {B₁ B₂ : Expr ζ ℓ m}
    (hB : E[Γ ++ Δ₁] ⊢ B₁ ≡ B₂ typ) : E[Γ] ⊢ Δ₁.pi B₁ ≡ Δ₂.pi B₂ typ := by
  have hr := h.refl_left
  induction hB using Relation.TransGen.head_induction_on with
  | single h =>
    have ⟨_, h⟩ := h
    have ⟨_, h'⟩ := TeleEq.pi ‹TeleEq E Γ Δ₁ Δ₂› h
    exact .ofDefEq h'
  | head h _ ih =>
    have ⟨_, h⟩ := h
    have ⟨_, h'⟩ := hr.pi h
    exact (TypeEq.ofDefEq h').trans ih

/-- The types of the minor premises agree. -/
theorem MotivesEq.minorType (h : MotivesEq E Γ F₁ F₂) (hΓ : E[Γ] ⊢ ok) (g s c) :
    E[Γ] ⊢ F₁.minorType E g s c ≡ F₂.minorType E g s c typ := by
  have ha := h.args.grp hE g
  have ht := ha.fieldTele hE s c
  have hΓ' := ht.left.appendCtxWF hΓ
  have hr := h.subst (SubstWF.wkN hΓ ((F₁.args.grp E g).fieldTele E s c))
  have hv := IndArgsEq.fieldVars hE ⟨rfl, rfl, fun p => (ha.params p).left⟩ s c hΓ
  rw [IndArgs.grp_subst] at hv
  exact ht.pi_typ (.arrows (hr.ihTypes hE hΓ' hv) hΓ' (.ofDefEq (hr.iotaType hE hΓ' hv)))

/-- The right hand sides of the iota rules agree. -/
theorem EliminatorEq.iotaRhs (h : EliminatorEq E Γ F₁ F₂) (hΓ : E[Γ] ⊢ ok) {g : ι.Grp}
    {s : Fin (ι.sigOf g).nsorts} {c : Fin ((ι.sigOf g).nctors s)}
    {fs₁ fs₂ : Subst ζ ℓ ((ι.sigOf g).nfields s c) n}
    (hf : ∀ f, E[Γ] ⊢ fs₁ f ≡ fs₂ f : (F₁.args.grp E g).fieldType E s c fs₁ f) :
    E[Γ] ⊢ F₁.iotaRhs E g s c fs₁ ≡ F₂.iotaRhs E g s c fs₂ : F₁.iotaType E g s c fs₁ := by
  refine (h.ihTerms hE hΓ hf).appList ?_
  have hm := h.minors g s c
  rw [Eliminator.minorType, ← Expr.subst_id (Ctx.pi ..)] at hm
  have ha := Ctx.pi_applyFamily hm (xs₁ := fs₁) (xs₂ := fs₂) fun f => by
    simpa [IndArgs.fieldTele, IndArgs.fieldType, Subst.liftN_comp_append] using hf f
  have hs : Subst.comp (Expr.boundVars n ((ι.sigOf g).nfields s c) 0) (Fin.append (n := (ι.sigOf g).nfields s c) Subst.id fs₁) =
      fs₁ := by
    funext i
    simp [Subst.comp, Expr.boundVars, Expr.subst]
  simpa [Eliminator.ihTypes_subst, hs] using! ha

/-- The second of two equal eliminators is typed by its own arguments. -/
theorem EliminatorEq.right (h : EliminatorEq E Γ F₁ F₂) (hΓ : E[Γ] ⊢ ok) : EliminatorEq E Γ F₂ F₂ where
  args := ⟨rfl, rfl, fun p => ((h.args.symm hE).params p).left⟩
  level := rfl
  motives k := (Eliminator.motiveType_congr hE h.args h.level k).conv (h.motives k).right
  allowed := by
    have ha := h.allowed
    rwa [IndArgs.block, h.args.head, h.level] at ha
  minors g s c := (h.toMotivesEq.minorType hE hΓ g s c).conv (h.minors g s c).right

/-- The arguments of a typed recursor are typed. -/
theorem Defeq.recr_typed {k : ι.Cls} {is : Subst ζ ℓ (ι.ar k) n} {maj t : Expr ζ ℓ n} (hΓ : E[Γ] ⊢ ok)
    (h : E[Γ] ⊢ F₂.apply k is maj : t) :
    EliminatorEq E Γ F₂ F₂ ∧
      (∀ i, E[Γ] ⊢ is i : ((F₂.args.grp E k.1).block E).indexType (F₂.args.grp E k.1).levels k.2
        (F₂.args.grp E k.1).params is i) ∧
      E[Γ] ⊢ maj : (F₂.args.grp E k.1).ind k.2 is := by
  obtain ⟨⟨⟩⟩ := F₂
  have .recr (F₁ := F₁) _ hη hl hp hu hr hm hc hi hmaj _ := h.generation
  have hF : EliminatorEq E Γ F₁ _ := ⟨⟨⟨hη, hl, hp⟩, hu, hm⟩, hr, hc⟩
  have ha := hF.args.grp hE k.1
  refine ⟨hF.right hE hΓ, fun i => ?_, .defeqDF (.indDF ha.head ha.levels ha.params hi) hmaj.right⟩
  have := Inductive.indexType_conv (hE.entryWF (F₁.args.grp E k.1).head).block i ha.params hi
  simpa only [IndArgs.block, ha.head, ha.levels] using this

end Metalean
