/-
Parts of this file are adapted from the files below and changed by the soulgem authors, 2026.
* metalean, Metalean/Syntax/Expr.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
* metalean, Metalean/Syntax/Weakening.lean
  Copyright (c) 2026 Jeremy Chen. Authors: Jeremy Chen. Apache 2.0.
-/
/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Typing.Inductive.Positive.Check
public import Metalean.Injectivity.Inversion

import Metalean.Syntax.Inductive.Naturality
import Metalean.Typing.Inductive.Hypotheses

@[expose] public section

/-! A block that passes the check satisfies the positivity clause of the block rule. -/

namespace Metalean

variable {ζ : Sigs} {ℓ n m N : Nat} {ι : IndSig} {E : Env ζ}

/-! ### Substitution lemmas -/

theorem Expr.subst_var_eq_rename (ρ : Ren m n) (e : Expr ζ ℓ m) :
    e.subst (fun v => .var (ρ v)) = e.rename ρ := by
  have h := Expr.subst_rename ρ (Subst.id : Subst ζ ℓ m m) e
  rw [Expr.subst_id] at h
  exact h.symm

theorem Expr.subst_rename_eq {k : Nat} (ρ : Ren m n) (σ : Subst ζ ℓ n k) (e : Expr ζ ℓ m) :
    (e.rename ρ).subst σ = e.subst (fun v => σ (ρ v)) := Expr.rename_subst σ ρ e

theorem Ctx.get_append_castAdd {k : Nat} (Γ : Ctx ζ ℓ 0 n) (Δ : Ctx ζ ℓ n (n + k)) (v : Var n) :
    Ctx.get (v.castAdd k) (Γ ++ Δ) = (Γ.get v).wkN k := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    exact (Ctx.get_castSucc (Γ ++ Δ) t (v.castAdd k)).trans (congrArg Expr.wk ih)

theorem close_bind {I : Inductive ζ ι} (R : Roles ζ ι n) (g : ι.Grp) :
    I.close E (R.bind g) = Fin.append (I.close E R) fun s => I.former E ⟨g, s⟩ := by
  funext v
  cases v using Fin.addCases with
  | left v =>
    rw [Fin.append_left]
    have : R.bind g (v.castAdd _) = (R v).subst (Subst.wkN _) := Fin.append_left _ _ v
    simp only [Inductive.close, this]
    cases R v <;> rfl
  | right s =>
    rw [Fin.append_right]
    have : R.bind g (s.natAdd _) = .type ⟨g, s⟩ := Fin.append_right _ _ s
    simp only [Inductive.close, this]

section Open

variable {ι' : IndSig} (a : IndArgs ζ ℓ n ι') (σ : Subst ζ ℓ n m)

theorem opened_type (s c f) : ((a.subst σ).opened E).type s c f =
    ((a.opened E).type s c f).subst ((σ.liftN _).liftN f.val) := by
  simp [Group.inst]

theorem opened_target (s c i) : ((a.subst σ).opened E).target s c i =
    ((a.opened E).target s c i).subst ((σ.liftN _).liftN _) := by
  simp [Group.inst, Subst.comp]

theorem opened_tele (s c k h) : ((a.subst σ).opened E).tele s c k h =
    ((a.opened E).tele s c k h).substN (σ.liftN _) k := by
  unfold Group.tele
  rw [Ctx.ofEntries_substN]
  congr 1
  funext f
  exact opened_type a σ s c _

theorem opened_fams : ((a.subst σ).opened E).fams = (a.opened E).fams.substN σ _ := by
  unfold Group.fams
  rw [Ctx.ofTypes_substN]
  congr 1
  funext s
  rw [Ctx.pi_subst]
  congr 1
  exact (Ctx.substN_substN (m := ι'.nparams) a.params σ _).symm

end Open

theorem IndArgs.ind_level (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ι : IndSig} {a : IndArgs ζ ℓ n ι} {s is u}
    (h : E[Γ] ⊢ a.ind s is : .sort u) : u = (a.block E).level{a.levels} :=
  (Defeq.ind_result h).sort_inj hE hΓ

/-! ### Typed applications -/

theorem Defeq.castTy {Γ : Ctx ζ ℓ 0 n} {a b A B : Expr ζ ℓ n} (h : E[Γ] ⊢ a ≡ b : A) (e : A = B) : E[Γ] ⊢ a ≡ b : B :=
  e ▸ h

theorem Ctx.apps_args (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {k : Nat} (Δ : Ctx ζ ℓ n (n + k)) :
    ∀ {f B t} {is : Fin k → Expr ζ ℓ n}, E[Γ] ⊢ f : Δ.pi B → E[Γ] ⊢ f.apps is : t →
      ∀ i, E[Γ] ⊢ is i : (Δ.proj i).subst (Fin.append Subst.id fun j => is (j.castLE i.isLt.le)) := by
  induction Δ using Tele.addInduction with
  | nil => intro _ _ _ _ _ _ i; exact i.elim0
  | snoc k Δ d ih =>
    intro f B t is hf h i
    rw [Expr.apps_last] at h
    obtain ⟨A, B', h1, h2, _⟩ := h.app_inv
    have h3 := ih (B := .forallE d B) hf h1
    cases i using Fin.lastCases with
    | cast i => simpa using h3 i
    | last =>
      have h4 := Ctx.pi_applyFamily (σ := Subst.id) (t := .forallE d B) (xs₁ := fun i => is i.castSucc)
        (xs₂ := fun i => is i.castSucc) (by rw [Expr.subst_id]; exact hf) h3
      have h5 := (Defeq.uniqTy hE hΓ h1 h4).forallE_inj hE hΓ
      have := h5.1.conv h2
      simp only [Ctx.proj_last]
      exact this

/-! ### What the types of a block become -/

variable (E) in
/-- The indices of a class; `ψ` gives the parameters and the types. -/
def Inductive.clsTele (I : Inductive ζ ι) (ψ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) n) (k : ι.Cls) :
    Ctx ζ ι.nlevels n (n + ι.ar k) :=
  ((I.group E k.1).indices k.2).substN
    (fun v => ψ (v.castLE (by cases k.1 <;> simp [Inductive.amb]))) _

theorem Inductive.clsTele_proj (I : Inductive ζ ι) (ψ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) n) (k : ι.Cls)
    (is : Subst ζ ι.nlevels (ι.ar k) n) (i) :
    ((I.clsTele E ψ k).proj i).subst (Fin.append Subst.id fun j => is (j.castLE i.isLt.le)) =
      I.classIndexType E ψ k is i := by
  simp only [clsTele, classIndexType, Ctx.proj_substN, Expr.subst_subst]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left v => simp [Subst.comp]
  | right j => simp [Subst.comp, Expr.subst]

theorem Inductive.clsTele_pi (I : Inductive ζ ι) (ψ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) n)
    (τ : Subst ζ ι.nlevels n m) (k : ι.Cls) (l) :
    ((I.clsTele E ψ k).pi (.sort l)).subst τ = (I.clsTele E (ψ.comp τ) k).pi (.sort l) := by
  rw [Ctx.pi_subst]
  congr 1
  exact Ctx.substN_substN _ _ _

/-- `θ` maps the check's context `Γ` into the context `Δ` in which the block states its forms; `ψ` gives the
parameters and the types there. -/
structure Shut (E : Env ζ) (I : Inductive ζ ι) (Γ : Ctx ζ ι.nlevels 0 n) (R : Roles ζ ι n) (Δ : Ctx ζ ι.nlevels 0 N)
    (θ : Subst ζ ι.nlevels n N) (ψ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) N) : Prop where
  ctxOk : E[Δ] ⊢ ok
  typed : E[Δ] ⊢ θ ⊣ Γ
  base : E[Δ] ⊢ ψ ⊣ I.ctx
  param : ∀ v w, R v = .param w → θ v = ψ (w.castAdd _)
  type : ∀ v k, R v = .type k → E[Δ] ⊢ θ v : (I.clsTele E ψ k).pi (.sort I.level)

variable {I : Inductive ζ ι} {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {Δ : Ctx ζ ι.nlevels 0 N}
  {θ : Subst ζ ι.nlevels n N} {ψ : Subst ζ ι.nlevels (ι.nparams + ι.nsorts) N}

theorem Roles.snoc_cast (R : Roles ζ ι n) (v : Var n) : R.snoc v.castSucc = (R v).subst Subst.wk :=
  Fin.snoc_castSucc (α := Role ζ ι (n + 1)) _ _ _

theorem Roles.snoc_last (R : Roles ζ ι n) : R.snoc (Fin.last n) = .field .const :=
  Fin.snoc_last (α := Role ζ ι (n + 1)) _ _

theorem Shut.snoc (h : Shut E I Γ R Δ θ ψ) {A u} (hA : E[Γ] ⊢ A : .sort u) :
    Shut E I (Γ.snoc A) R.snoc (Δ.snoc (A.subst θ)) θ.lift (ψ.comp Subst.wk) := by
  refine ⟨h.ctxOk.snoc ⟨u, hA.substitution h.typed⟩, SubstEq.lift ⟨u, hA⟩ h.typed, h.base.comp (SubstWF.wk _ h.ctxOk), ?_, ?_⟩
  · intro v w hv
    cases v using Fin.lastCases with
    | last => rw [Roles.snoc_last] at hv; cases hv
    | cast v =>
      rw [Roles.snoc_cast] at hv
      rw [Subst.lift_castSucc]
      cases hr : R v <;> rw [hr] at hv <;> cases hv
      rw [h.param v w hr, ← Expr.subst_wk]
  · intro v k hv
    cases v using Fin.lastCases with
    | last => rw [Roles.snoc_last] at hv; cases hv
    | cast v =>
      rw [Roles.snoc_cast] at hv
      rw [Subst.lift_castSucc]
      cases hr : R v <;> rw [hr] at hv <;> cases hv
      have := (h.type v k hr).wk (A.subst θ)
      rwa [← Expr.subst_wk ((I.clsTele E ψ k).pi _), Inductive.clsTele_pi] at this

theorem Inductive.Restrict.snoc {Γ₀ : Ctx ζ ι.nlevels 0 m} {R₀ : Roles ζ ι m} {ρ : Ren m n}
    (h : Restrict Γ R Γ₀ R₀ ρ) (A) : Restrict (Γ.snoc A) R.snoc Γ₀ R₀ fun v => (ρ v).castSucc := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [Ctx.get_castSucc, h.types v, ← Expr.subst_wk, Expr.subst_rename_eq]
    exact Expr.subst_var_eq_rename (fun v => (ρ v).castSucc) _
  · have := h.roles v
    cases hr : R₀ v <;> simp only [hr] at this ⊢
    · rw [Roles.snoc_cast, this]; rfl
    · rw [Roles.snoc_cast, this]; rfl

/-- What the check of an instance has to give where the instance occurs. -/
structure Opens (E : Env ζ) (I : Inductive ζ ι) (Γ₀ : Ctx ζ ι.nlevels 0 m) (R₀ : Roles ζ ι m) (g : Fin ι.ninsts)
    (a : IndArgs ζ ι.nlevels m (ι.insts g)) : Prop where
  args : IndArgsEq E I.ctx (a.subst (I.close E R₀)) (I.inst g)
  indices : ∀ s i, (((a.opened E).indices s).proj i).Only fun v => ∀ h : v.val < m, (R₀ ⟨v.val, h⟩).Fixed
  pos : I.GroupPos E (typing E) Γ₀ R₀ (some g) (a.opened E) (I.close E R₀)

theorem Expr.Only.subst_congr {P : Var n → Prop} {e : Expr ζ ℓ n} (h : e.Only P) {σ τ : Subst ζ ℓ n m}
    (hs : ∀ v, P v → σ v = τ v) : e.subst σ = e.subst τ := by
  obtain ⟨k, ρ, e₀, rfl, hρ⟩ := h
  rw [Expr.rename_subst, Expr.rename_subst]
  congr 1
  funext v
  exact hs _ (hρ v)

/-- A field that has its form is positive, and the form is typed where the block states it. -/
theorem HasForm.pos (hE : EnvWF E) {Γ₀ : Ctx ζ ι.nlevels 0 m} {R₀ : Roles ζ ι m}
    (hlev : ∀ g, ((I.inst g).block E).level{(I.inst g).levels} = I.level)
    (hclosed : E[I.ctx] ⊢ I.close E R₀ ⊣ Γ₀) (hnf : ∀ v φ, R₀ v ≠ .field φ)
    {opens : (g : Fin ι.ninsts) → IndArgs ζ ι.nlevels m (ι.insts g) → Prop}
    (ho : ∀ g a, a.head = (I.inst g).head → a.levels = (I.inst g).levels → opens g a → Opens E I Γ₀ R₀ g a) {n : Nat} (φ : Form ζ ι.nlevels ι.ar n) :
    ∀ {h : m ≤ n} {Γ : Ctx ζ ι.nlevels 0 n} {R t u} {N : Nat} {Δ : Ctx ζ ι.nlevels 0 N} {θ ψ}, E[Γ] ⊢ ok →
      Inductive.Restrict Γ R Γ₀ R₀ (fun v => v.castLE h) → HasForm E I opens h Γ R φ t →
      E[Γ] ⊢ t : .sort u → Shut E I Γ R Δ θ ψ →
      I.Pos E (typing E) Γ R t u φ ∧ I.FormEq E (typing E) Δ ψ (φ.subst θ) (φ.subst θ) := by
  induction φ with
  | const =>
    intro h Γ R t u N Δ θ ψ hΓ hr hb ht hs
    obtain ⟨e, h1, h2⟩ := hb
    exact ⟨.const e (h1 _ ht) h2, .const⟩
  | pi A φ ih =>
    intro h Γ R t u N Δ θ ψ hΓ hr hb ht hs
    obtain ⟨A', b, h1, h2, h3, h6⟩ := hb
    have h4 := h1 _ ht
    obtain ⟨v, w, hA, hb, hu⟩ := h4.right.forallE_ty_inv
    obtain rfl := hu.sort_inj hE hΓ
    have h5 := h2 _ hA
    have hb' : E[Γ.snoc A] ⊢ b : .sort w := Defeq.snocConv h5 hb
    have ⟨p, q⟩ := ih (hΓ.snoc ⟨_, h5.right⟩) (hr.snoc A) h6 hb' (hs.snoc h5.right)
    exact ⟨.pi A b v w (h4.trans (.forallEDF h5 hb hb')) h5.right h3 p, .pi (h5.right.substitution hs.typed) q⟩
  | recur k is =>
    intro h Γ R t u N Δ θ ψ hΓ hr hb ht hs
    obtain ⟨hfix, ⟨x, hx, h3⟩ | h2⟩ := hb
    · have h4 := h3 _ ht
      refine ⟨.type x k is h4 hx hfix, .recur fun i => ?_⟩
      have h5 := h4.right.substitution hs.typed
      rw [Expr.subst_apps] at h5
      have := Ctx.apps_args hE hs.ctxOk _ (hs.type x k hx) h5 i
      exact (Inductive.clsTele_proj I ψ k (is.comp θ) i) ▸ this
    · obtain ⟨_ | g, s⟩ := k
      · cases h2
      · dsimp only at h2
        obtain ⟨a, hη, hl, h3, h4⟩ := h2
        have hO := ho g a hη hl h4
        have h5 := h3 _ ht
        have hu : u = I.level := by
          rw [IndArgs.ind_level hE hΓ h5.right, ← hlev g]
          obtain ⟨_, _, _⟩ := a
          cases hη; cases hl; rfl
        subst hu
        have ⟨hp, hi⟩ := h5.right.ind_typed hE
        refine ⟨.nest (fun v => v.castLE h) g a s is h5 ⟨rfl, rfl, hp⟩ hfix hr hclosed
          ⟨hO.args.head, hO.args.levels, hO.args.params⟩ hO.pos, .recur fun i => ?_⟩
        have hq p := (hO.args.params p).substitution hs.base
        simp only [Inductive.paramType_subst] at hq
        have hq' p : E[Δ] ⊢ (a.params.comp ((I.close E R₀).comp ψ)) p ≡ ((I.inst g).params.comp ψ) p :
            (a.block E).paramType a.levels (a.params.comp ((I.close E R₀).comp ψ)) p := by
          rw [← Subst.comp_assoc]
          exact hq p
        let xs := is.comp θ
        have h6 := (Defeq.ind_typed hE (a := (a.subst fun v => .var (v.castLE h)).subst θ) (is := xs)
          (h5.right.substitution hs.typed)).2
        have e₀ : ((a.subst fun v => .var (v.castLE h)).subst θ).params = a.params.comp fun v => θ (v.castLE h) := by
          simp only [Subst.comp_assoc]
          rfl
        rw [e₀] at h6
        have hi₁ (j) : (a.block E).indexType a.levels s (a.params.comp fun v => θ (v.castLE h)) xs j =
            (a.block E).indexType a.levels s (a.params.comp ((I.close E R₀).comp ψ)) xs j := by
          have h7 := hO.indices s j
          have e (σ : Subst ζ ι.nlevels m N) : (a.block E).indexType a.levels s (a.params.comp σ) xs j =
              (((a.opened E).indices s).proj j).subst (Fin.append σ fun q => xs (q.castLE j.isLt.le)) := by
            simp only [Inductive.indexType, Group.inst, Ctx.proj_substN, Ctx.proj_instL, Expr.subst_subst]
            congr 1
            funext v
            cases v using Fin.addCases with
            | left v => simp [Subst.comp]
            | right j => simp [Subst.comp, Expr.subst]
          rw [e, e]
          refine h7.subst_congr fun v hv => ?_
          cases v using Fin.addCases with
          | right q => simp
          | left v =>
            have hv := hv v.isLt
            have hr' := hr.roles v
            rw [Fin.append_left, Fin.append_left]
            change (R₀ v).Fixed at hv
            cases hv' : R₀ v with
            | param w =>
              simp only [hv'] at hr'
              rw [hs.param _ w hr']
              simp [Subst.comp, Inductive.close, hv', Expr.subst]
            | type k => rw [hv'] at hv; exact hv.elim
            | field φ => exact (hnf v φ hv').elim
        have hx (j) : E[Δ] ⊢ xs j : (a.block E).indexType a.levels s (a.params.comp ((I.close E R₀).comp ψ)) xs j := by
          rw [← hi₁]
          exact h6 j
        have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
        have h8 := Inductive.indexType_congr (is₁ := xs) (is₂ := xs) hB i hq' hx
        have h9 := h8.conv (hx i)
        refine h9.castTy ?_
        simp only [Inductive.classIndexType, Inductive.group, Inductive.indexType, Group.inst, Ctx.proj_substN,
          Ctx.proj_instL, Expr.subst_subst, IndArgs.block, hη, hl]
        congr 1
        funext v
        cases v using Fin.addCases with
        | left v => simp [Subst.comp]
        | right j => simp [Subst.comp, Expr.subst, xs]

/-! ### Opened containers -/

section Opened

variable {κ : IndSig} {Γ₀ : Ctx ζ ℓ 0 m} {a b : IndArgs ζ ℓ m κ}

theorem IndArgs.opened_fams_eq (a : IndArgs ζ ℓ m κ) :
    (a.opened E).fams = Ctx.substN a.params _ (a.block E).types.fams{a.levels} := by
  simp [Group.fams, Group.inst, Ctx.pi_subst, Expr.subst]

theorem IndArgs.opened_tele_eq (a : IndArgs ζ ℓ m κ) (s c k h) :
    (a.opened E).tele s c k h =
      Ctx.substN (a.params.liftN _) k ((a.block E).types.tele s c k h){a.levels} := by
  simp [Group.tele, Group.inst, Ctx.ofEntries_substN]

variable (hE : EnvWF E) (h : IndArgsEq E Γ₀ a b)
include hE h

theorem IndArgsEq.openedFams : TeleEq E Γ₀ (a.opened E).fams (b.opened E).fams := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have h1 := (hB.fams.instLevel (Q := fun _ => True) a.levels fun _ => trivial).substN_congr
    (hB.paramClosedWF _) (Inductive.paramSubstEq h.params)
  rw [IndArgs.opened_fams_eq, IndArgs.opened_fams_eq]
  simpa only [IndArgs.block, ← h.head, ← h.levels] using h1

theorem IndArgsEq.openedLift : E[Γ₀ ++ (a.opened E).fams] ⊢ a.params.liftN _ ≡ b.params.liftN _ ⊣
    (a.block E).ctx{a.levels} := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  rw [IndArgs.opened_fams_eq, Inductive.ctx, Ctx.instL_append]
  exact (Inductive.paramSubstEq h.params).liftN (hB.fams.instLevel (Q := fun _ => True) a.levels fun _ => trivial)

theorem IndArgsEq.openedTele (s c k hk) :
    TeleEq E (Γ₀ ++ (a.opened E).fams) ((a.opened E).tele s c k hk) ((b.opened E).tele s c k hk) := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have h1 := ((hB.tele s c k hk).instLevel (Q := fun _ => True) a.levels fun _ => trivial).substN_congr
    (hB.ctxWF.instLevel _) (h.openedLift hE)
  rw [IndArgs.opened_tele_eq, IndArgs.opened_tele_eq]
  simpa only [IndArgs.block, ← h.head, ← h.levels] using h1

theorem IndArgsEq.openedFull (s c k hk) : E[Γ₀ ++ (a.opened E).fams ++ (a.opened E).tele s c k hk] ⊢
    (a.params.liftN _).liftN k ⊣ (a.block E).ctx{a.levels} ++ ((a.block E).types.tele s c k hk){a.levels} := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  rw [IndArgs.opened_tele_eq]
  exact (h.openedLift hE).left.liftN ((hB.tele s c k hk).instLevel (Q := fun _ => True) a.levels fun _ => trivial)

theorem IndArgsEq.openedField (s c f) : E[Γ₀ ++ (a.opened E).fams ++ (a.opened E).tele s c f.val f.isLt.le] ⊢
    (a.opened E).type s c f : .sort ((a.opened E).fieldLevel s c f) := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have h1 := (hB.fields s c f).instLevel a.levels
  rw [Ctx.instL_append] at h1
  exact h1.substitution (h.openedFull hE s c _ _)

theorem IndArgsEq.openedTarget (s c i) : ∃ t, E[Γ₀ ++ (a.opened E).fams ++ (a.opened E).tele s c _ le_rfl] ⊢
    (a.opened E).target s c i : t := by
  have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
  have h1 := (hB.targets s c i).instLevel a.levels
  rw [Ctx.instL_append] at h1
  exact ⟨_, h1.substitution (h.openedFull hE s c _ _)⟩

/-- The two contexts agree. -/
theorem IndArgsEq.openedId (hΓ : E[Γ₀] ⊢ ok) (s c k hk) :
    E[Γ₀ ++ (b.opened E).fams ++ (b.opened E).tele s c k hk] ⊢ Subst.id ⊣
      Γ₀ ++ (a.opened E).fams ++ (a.opened E).tele s c k hk := by
  have h1 := (h.openedFams hE).append_id (.id hΓ) (.id hΓ)
  exact ((h.openedTele hE s c k hk).append_id h1.1 h1.2).2

end Opened

/-! ### Groups -/

theorem Expr.subst_wkN (e : Expr ζ ℓ n) (k : Nat) : e.subst (Subst.wkN k) = e.wkN k := by
  rw [Expr.wkN_eq_rename]
  exact Expr.subst_var_eq_rename (Fin.castAdd k) e

theorem Roles.bind_cast (R : Roles ζ ι n) (g : ι.Grp) (v : Var n) :
    R.bind g (v.castAdd _) = (R v).subst (Subst.wkN _) := Fin.append_left _ _ v

theorem Roles.bind_new (R : Roles ζ ι n) (g : ι.Grp) (s) : R.bind g (Fin.natAdd n s) = .type ⟨g, s⟩ :=
  Fin.append_right _ _ s

theorem Shut.append (h : Shut E I Γ R Δ θ ψ) {k : Nat} {Γ' : Ctx ζ ι.nlevels n (n + k)}
    {Δ' : Ctx ζ ι.nlevels N (N + k)} {R' : Roles ζ ι (n + k)} (hok : E[Δ ++ Δ'] ⊢ ok)
    (ht : E[Δ ++ Δ'] ⊢ θ.liftN k ⊣ Γ ++ Γ') (hψ : E[Δ ++ Δ'] ⊢ ψ.comp (Subst.wkN k) ⊣ I.ctx)
    (hR : ∀ v, R' (v.castAdd k) = (R v).subst (Subst.wkN k)) (hp : ∀ j w, R' (Fin.natAdd n j) ≠ .param w)
    (hk : ∀ j c, R' (Fin.natAdd n j) = .type c →
      E[Δ ++ Δ'] ⊢ .var (j.natAdd N) : (I.clsTele E (ψ.comp (Subst.wkN k)) c).pi (.sort I.level)) :
    Shut E I (Γ ++ Γ') R' (Δ ++ Δ') (θ.liftN k) (ψ.comp (Subst.wkN k)) := by
  refine ⟨hok, ht, hψ, ?_, ?_⟩
  · intro v w hv
    cases v using Fin.addCases with
    | right j => exact (hp j w hv).elim
    | left v =>
      rw [hR] at hv
      rw [Subst.liftN_castAdd]
      cases hr : R v <;> rw [hr] at hv <;> cases hv
      rw [h.param v w hr, ← Expr.subst_wkN]
  · intro v c hv
    cases v using Fin.addCases with
    | right j => rw [Subst.liftN_var]; exact hk j c hv
    | left v =>
      rw [hR] at hv
      rw [Subst.liftN_castAdd]
      cases hr : R v <;> rw [hr] at hv <;> cases hv
      have := (h.type v c hr).wkN (Δ := Δ')
      rwa [← Expr.subst_wkN ((I.clsTele E ψ c).pi _), Inductive.clsTele_pi] at this

/-- The group `S` over `Γ` is the group `g` of the block, seen through `σ`. -/
structure Fits (E : Env ζ) (I : Inductive ζ ι) (hm : ι.nparams ≤ m) (Γ : Ctx ζ ι.nlevels 0 m) (R : Roles ζ ι m)
    (g : ι.Grp) (S : Group ζ ι.nlevels m (ι.sigOf g).types) (σ : Subst ζ ι.nlevels m (Inductive.amb ι g)) : Prop where
  noField : ∀ v φ, R v ≠ .field φ
  param : ∀ w, R (w.castLE hm) = .param w
  closed : E[I.ctx] ⊢ I.close E (R.bind g) ⊣ Γ ++ S.fams
  field : ∀ s c f, E[Γ ++ S.fams ++ S.tele s c f.val f.isLt.le] ⊢ S.type s c f : .sort (S.fieldLevel s c f)
  target : ∀ s c i, ∃ t, E[Γ ++ S.fams ++ S.tele s c _ le_rfl] ⊢ S.target s c i : t
  teleOk : ∀ s c k hk, E[Γ ++ S.fams ++ S.tele s c k hk] ⊢ ok
  blockOk : ∀ s c k hk, E[I.ambCtx g ++ (I.group E g).fams ++ (I.group E g).tele s c k hk] ⊢ ok
  tele : ∀ s c k hk, E[I.ambCtx g ++ (I.group E g).fams ++ (I.group E g).tele s c k hk] ⊢
    (σ.liftN _).liftN k ⊣ Γ ++ S.fams ++ S.tele s c k hk
  shut : Shut E I (Γ ++ S.fams) (R.bind g) (I.ambCtx g ++ (I.group E g).fams) (σ.liftN _)
    (Inductive.embed ζ ι g 0)

theorem embed_wkN (g : ι.Grp) (k : Nat) :
    Subst.comp (Inductive.embed ζ ι g 0) (Subst.wkN k) = Inductive.embed ζ ι g k := by
  funext v
  simp [Inductive.embed, Subst.comp, Expr.subst, Subst.wkN]

theorem Inductive.Restrict.tele {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} (hnf : ∀ v φ, R v ≠ .field φ)
    {k : Nat} (Γ' : Ctx ζ ι.nlevels n (n + k)) (φ) :
    Restrict (Γ ++ Γ') (R.fields k φ) Γ R (fun v => v.castLE (Nat.le_add_right n k)) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · exact (Ctx.get_append_castAdd Γ Γ' v).trans (Expr.wkN_eq_rename _ _)
  · have h : R.fields k φ (v.castAdd k) = (R v).subst (Subst.wkN _) := Fin.append_left _ _ v
    cases hr : R v with
    | param w => rw [hr] at h; exact h
    | type c => rw [hr] at h; exact h
    | field φ => exact (hnf v φ hr).elim

variable {hm : ι.nparams ≤ m} {Γ₀ : Ctx ζ ι.nlevels 0 m} {R₀ : Roles ζ ι m}

/-- A container opened at typed parameters fits the instance it stands for. -/
theorem Fits.open (hE : EnvWF E) (hI : E[I.ctx] ⊢ ok) (hins : ∀ g, IndArgsEq E I.ctx (I.inst g) (I.inst g))
    (hlev : ∀ g, ((I.inst g).block E).level{(I.inst g).levels} = I.level)
    (hΓ : E[Γ₀] ⊢ ok) (hnf : ∀ v φ, R₀ v ≠ .field φ) (hpar : ∀ w, R₀ (w.castLE hm) = .param w)
    (hcl : E[I.ctx] ⊢ I.close E R₀ ⊣ Γ₀) {g : Fin ι.ninsts} {a : IndArgs ζ ι.nlevels m (ι.insts g)}
    (ha : IndArgsEq E Γ₀ a a) (he : IndArgsEq E I.ctx (a.subst (I.close E R₀)) (I.inst g)) :
    Fits E I hm Γ₀ R₀ (some g) (a.opened E) (I.close E R₀) := by
  have hfam : E[I.ctx ++ ((I.inst g).opened E).fams] ⊢ ok := ((hins g).openedFams hE).left.appendCtxWF hI
  have htele s c k hk : E[I.ctx ++ ((I.inst g).opened E).fams ++ ((I.inst g).opened E).tele s c k hk] ⊢ ok :=
    ((hins g).openedTele hE s c k hk).left.appendCtxWF hfam
  have hfull s c k hk : E[I.ctx ++ ((I.inst g).opened E).fams ++ ((I.inst g).opened E).tele s c k hk] ⊢
      ((I.close E R₀).liftN _).liftN k ⊣ Γ₀ ++ (a.opened E).fams ++ (a.opened E).tele s c k hk := by
    have h1 := (SubstEq.liftN (ha.openedFams hE).left hcl).liftN (ha.openedTele hE s c k hk).left
    rw [← opened_fams, ← opened_tele] at h1
    have h2 := SubstWF.comp h1 (he.openedId hE hI s c k hk)
    rwa [Subst.comp_id] at h2
  have hformer k : E[I.ctx] ⊢ I.former E k : (I.clsTele E Subst.id k).pi (.sort I.level) := by
    obtain ⟨_ | g, s⟩ := k
    · have := hI.var (s.natAdd ι.nparams)
      rw [Inductive.ctx, Group.fams, Ctx.get_append_ofTypes] at this
      refine this.castTy ?_
      rw [← Expr.subst_wkN, Ctx.pi_subst]
      rfl
    · have := (hins g).former hE s
      rw [hlev g] at this
      refine this.castTy (congrArg (fun T : Ctx ζ ι.nlevels _ _ => T.pi (.sort I.level)) ?_)
      exact (Ctx.substN_id _).symm
  have h0 : Shut E I Γ₀ R₀ I.ctx (I.close E R₀) Subst.id := by
    refine ⟨hI, hcl, .id hI, fun v w hv => ?_, fun v k hv => ?_⟩
    · simp only [Inductive.close, hv]; rfl
    · have : I.close E R₀ v = I.former E k := by simp only [Inductive.close, hv]
      rw [this]
      exact hformer k
  refine ⟨hnf, hpar, ?_, ha.openedField hE, ha.openedTarget hE, ?_, htele, hfull, ?_⟩
  · intro v
    rw [close_bind]
    cases v using Fin.addCases with
    | left v =>
      rw [Fin.append_left, Ctx.get_append_castAdd, Expr.wkN_subst_append]
      exact hcl v
    | right s =>
      rw [Fin.append_right, Group.fams, Ctx.get_append_ofTypes, Expr.wkN_subst_append, Ctx.pi_subst]
      have h1 := (he.former hE s).right
      refine h1.castTy (congrArg (fun T : Ctx ζ ι.nlevels _ _ => T.pi _) ?_)
      exact (Ctx.substN_substN (m := (ι.insts g).nparams) _ (I.close E R₀) _).symm
  · exact fun s c k hk => (ha.openedTele hE s c k hk).left.appendCtxWF ((ha.openedFams hE).left.appendCtxWF hΓ)
  · have hw : E[I.ctx ++ ((I.inst g).opened E).fams] ⊢ Subst.comp Subst.id (Subst.wkN _) ⊣ I.ctx := by
      intro v
      have := (hI.var v).wkN (Δ := ((I.inst g).opened E).fams)
      rw [← Expr.subst_wkN, ← Expr.subst_wkN] at this
      exact this
    have hlift : E[I.ctx ++ ((I.inst g).opened E).fams] ⊢ (I.close E R₀).liftN _ ⊣ Γ₀ ++ (a.opened E).fams := by
      have h1 := SubstEq.liftN (ha.openedFams hE).left hcl
      rw [← opened_fams] at h1
      have h2 := SubstWF.comp h1 ((he.openedFams hE).append_id (.id hI) (.id hI)).2
      rwa [Subst.comp_id] at h2
    refine h0.append (R' := R₀.bind (some g)) hfam hlift hw (Roles.bind_cast _ _)
      (fun j w hj => by rw [Roles.bind_new] at hj; cases hj) fun j c hj => ?_
    rw [Roles.bind_new] at hj
    cases hj
    have := hfam.var (Fin.natAdd _ j)
    rw [Group.fams, Ctx.get_append_ofTypes] at this
    refine this.castTy ?_
    rw [← Expr.subst_wkN, Ctx.pi_subst, ← hlev g]
    rfl

theorem place_groupForm (g : ι.Grp) {σ : Subst ζ ι.nlevels m (Inductive.amb ι g)}
    (hm' : ι.nparams ≤ m + (ι.sigOf g).nsorts)
    (hσ : ∀ w : Var ι.nparams, σ.liftN (ι.sigOf g).nsorts (w.castLE hm') = Inductive.embed ζ ι g 0 (w.castAdd _))
    (s c f) : ((I.forms g s c f).place hm').subst ((σ.liftN _).liftN f.val) = I.groupForm g s c f := by
  unfold Form.place Inductive.groupForm
  rw [Form.subst_subst]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left w =>
    simp only [Subst.comp, Fin.append_left, Expr.subst, Subst.liftN_castAdd]
    rw [hσ]
    simp only [Inductive.embed, Expr.wkN_eq_rename]
    rfl
  | right j => simp only [Subst.comp, Fin.append_right, Expr.subst, Subst.liftN_var]

/-- A group whose fields have their forms satisfies the positivity rule. -/
theorem HasForms.pos (hE : EnvWF E) (hI : E[I.ctx] ⊢ ok)
    (hins : ∀ g, IndArgsEq E I.ctx (I.inst g) (I.inst g))
    (hlev : ∀ g, ((I.inst g).block E).level{(I.inst g).levels} = I.level) (depth : Nat) :
    ∀ {m : Nat} {hm : ι.nparams ≤ m} {Γ : Ctx ζ ι.nlevels 0 m} {R : Roles ζ ι m} {g : ι.Grp} {S σ},
      Fits E I hm Γ R g S σ → HasForms E I depth hm Γ R g S → I.GroupPos E (typing E) Γ R g S σ := by
  induction depth with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ depth ih =>
    intro m hm Γ R g S σ F h
    have hm' : ι.nparams ≤ m + (ι.sigOf g).nsorts := Nat.le_add_right_of_le hm
    obtain ⟨hf, ht⟩ := h
    have hnf : ∀ v φ, R.bind g v ≠ .field φ := by
      intro v φ
      cases v using Fin.addCases with
      | left v =>
        rw [Roles.bind_cast]
        cases hr : R v with
        | field φ => exact (F.noField v φ hr).elim
        | _ => nofun
      | right s => rw [Roles.bind_new]; nofun
    have hpar (w) : R.bind g (w.castLE hm') = .param w := by
      refine (Roles.bind_cast R g (w.castLE hm)).trans ?_
      rw [F.param w]
      rfl
    have key s c f := HasForm.pos (I := I) hE hlev F.closed hnf (fun g' a hη hl ha => by
        obtain ⟨h1, h2, h3, h4⟩ := ha
        have hΓ₁ : E[Γ ++ S.fams] ⊢ ok := (F.teleOk s c 0 (Nat.zero_le _))
        have hB : InductiveWF E (a.block E) := (hE.entryWF a.head).block
        have hp (p) : E[Γ ++ S.fams] ⊢ a.params p : (a.block E).paramType a.levels a.params p := by
          induction p using Fin.strong_induction_on with
          | _ p ih => exact h1 p (Inductive.paramType_isType hB p ih)
        have hargs : IndArgsEq E (Γ ++ S.fams) a a := ⟨rfl, rfl, hp⟩
        have he : IndArgsEq E I.ctx (a.subst (I.close E (R.bind g))) (I.inst g') := by
          refine ⟨hη, hl, fun p => ?_⟩
          have h5 := (hp p).substitution F.closed
          rw [Inductive.paramType_subst] at h5
          exact h2 p _ h5
        exact ⟨he, h3,
          ih (Fits.open hE hI hins hlev hΓ₁ hnf hpar F.closed hargs he) h4⟩)
      ((I.forms g s c f).place hm') (F.teleOk s c f.val f.isLt.le) (Inductive.Restrict.tele hnf _ _) (hf s c f)
      (F.field s c f) (F.shut.append (F.blockOk s c f.val f.isLt.le) (F.tele s c _ _) (by
          intro v
          have := (F.shut.base v).wkN (Δ := (I.group E g).tele s c f.val f.isLt.le)
          rwa [← Expr.subst_wkN, ← Expr.subst_wkN, Expr.subst_subst] at this)
        (fun v => Fin.append_left _ _ v)
        (fun j w hj => by rw [show Roles.fields _ _ _ (Fin.natAdd _ j) = _ from Fin.append_right _ _ j] at hj; cases hj)
        (fun j w hj => by rw [show Roles.fields _ _ _ (Fin.natAdd _ j) = _ from Fin.append_right _ _ j] at hj; cases hj))
    refine .mk (fun s c f => (I.forms g s c f).place hm') (fun s c f => (key s c f).1) (fun s c i => ?_)
      fun s c f => ?_
    · obtain ⟨t, h⟩ := F.target s c i
      exact ⟨_, t, h, ht s c i⟩
    · have h := (key s c f).2
      rw [embed_wkN] at h
      rw [place_groupForm g hm' (fun w => F.shut.param _ _ (hpar w))] at h ⊢
      exact h

/-- **A block with evidence satisfies the block rule.** -/
theorem Inductive.Evidence.wf (hE : EnvWF E) (h : I.Evidence E) : InductiveWF E I := by
  obtain ⟨hp, hi, hf, hlo, ht, hins, hlev, hg, heta⟩ := h
  have hP : E[I.params] ⊢ ok := (TypedTele.teleWF hp).ctxWF
  have hfams : TeleWF E (fun _ => True) I.params I.types.fams := by
    apply TeleWF.ofTypes
    intro s
    have ⟨v, hv⟩ := Ctx.pi_isType ((TypedTele.teleWF (hi s)).appendCtxWF hP) (.sortDF (l := I.level))
    exact ⟨v, trivial, hv⟩
  have hI : E[I.ctx] ⊢ ok := hfams.appendCtxWF hP
  have hins' g : IndArgsEq E I.ctx (I.inst g) (I.inst g) := by
    refine ⟨rfl, rfl, fun p => ?_⟩
    induction p using Fin.strong_induction_on with
    | _ p ih => exact hins g p (Inductive.paramType_isType (hE.entryWF _).block p ih)
  have hok s c k hk : E[I.ctx ++ I.types.tele s c k hk] ⊢ ok :=
    (TeleWF.ofEntries (P := fun _ => True) fun i => ⟨_, trivial, hf s c (i.castLE hk)⟩).appendCtxWF hI
  have hw s c : E[I.ctx ++ I.types.tele s c _ le_rfl] ⊢ (fun v => .var ((v.castAdd _).castAdd _)) ⊣ I.params := by
    intro v
    have := ((hP.var v).wkN (Δ := I.types.fams)).wkN (Δ := I.types.tele s c _ le_rfl)
    simp only [← Expr.subst_wkN, Expr.subst_subst] at this
    exact this
  have ht' s c i : E[I.ctx ++ I.types.tele s c _ le_rfl] ⊢ I.types.target s c i :
      (((I.indices s).proj i).subst (Fin.append
        (fun v => .var ((v.castAdd _).castAdd _)) fun j => I.types.target s c (j.castLE i.isLt.le))) := by
    induction i using Fin.strong_induction_on with
    | _ i ih => exact ht s c i ((TypedTele.teleWF (hi s)).proj_isType i (hw s c) ih)
  have hnf : ∀ (v : Var ι.nparams) φ, (Role.param v : Role ζ ι ι.nparams) ≠ .field φ := nofun
  have hclose : I.close E (Roles.bind (.param : Roles ζ ι ι.nparams) none) = Subst.id := by
    rw [close_bind]
    funext v
    cases v using Fin.addCases with
    | left v => exact Fin.append_left _ _ v
    | right s => exact Fin.append_right _ _ s
  refine ⟨hp, hi, hf, hlo, ht', fun g => ⟨rfl, rfl, (hins' g).params⟩, hlev, fun g => ?_, heta⟩
  obtain ⟨depth, hg⟩ := hg g
  refine HasForms.pos hE hI hins' hlev depth ?_ hg
  cases g with
  | none =>
    refine ⟨hnf, fun w => rfl, ?_, hf, fun s c i => ⟨_, ht' s c i⟩, hok, hok, fun s c k hk => ?_, ?_⟩
    · exact hclose ▸ SubstWF.id hI
    · rw [Subst.liftN_id, Subst.liftN_id]
      exact .id (hok s c k hk)
    · rw [Subst.liftN_id]
      have he : (Inductive.embed ζ ι none 0) = Subst.id := by funext v; rfl
      rw [he]
      refine ⟨hI, .id hI, .id hI, fun v w hv => ?_, fun v k hv => ?_⟩
      · cases v using Fin.addCases with
        | left v => rw [Roles.bind_cast] at hv; cases hv; rfl
        | right s => rw [Roles.bind_new] at hv; cases hv
      · cases v using Fin.addCases with
        | left v => rw [Roles.bind_cast] at hv; cases hv
        | right s =>
          rw [Roles.bind_new] at hv
          cases hv
          have := hI.var (s.natAdd ι.nparams)
          rw [Inductive.ctx, Group.fams, Ctx.get_append_ofTypes] at this
          refine this.castTy ?_
          rw [← Expr.subst_wkN, Ctx.pi_subst]
          rfl
  | some g =>
    have hnf' : ∀ v φ, (Inductive.ambRoles (ζ := ζ) (some g : ι.Grp)) v ≠ .field φ := by
      intro v φ
      cases v using Fin.addCases with
      | left v =>
        rw [show Inductive.ambRoles (ζ := ζ) (some g : ι.Grp) (v.castAdd _) = .param v from Roles.bind_cast _ _ v]
        nofun
      | right s =>
        rw [show Inductive.ambRoles (ζ := ζ) (some g : ι.Grp) (Fin.natAdd _ s) = .type ⟨none, s⟩ from
          Roles.bind_new .param (none : ι.Grp) s]
        nofun
    have hc : I.close E (Inductive.ambRoles (some g : ι.Grp)) = Subst.id := hclose
    have := Fits.open (hm := Nat.le_add_right _ _) hE hI hins' hlev hI hnf' (fun w => Roles.bind_cast _ _ w)
      (hc ▸ SubstWF.id hI) (hins' g) (by rw [hc, IndArgs.subst_id]; exact hins' g)
    rwa [hc] at this

end Metalean
