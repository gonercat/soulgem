/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.SetSemantics.Positive
public import Metalean.SetSemantics.Recursion

@[expose] public section

/-! The block rule gives least types for a block and its container instances, with one induction principle. -/

universe u

namespace Metalean

variable [Universes.{u}]

open ZFSet

section Forms

variable {ζ : Sigs} {ℓ n m : Nat} {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat} {K : Type} {α : K → Nat}
  {J : TypingRel ζ ℓ}

namespace Form

/-- The form contains a recursive occurrence. -/
def isRec {n : Nat} : Form ζ ℓ α n → Bool
  | .const => false
  | .pi _ φ => φ.isRec
  | .recur .. => true

open scoped Classical in
noncomputable def den (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) {n : Nat} :
    Form ζ ℓ α n → Slots.{u} n → SForm.{u} α
  | .const, _ => .const
  | .pi A φ, γ => .pi ε[ν; γ]⟦A⟧ fun z => if z ∈ ε[ν; γ]⟦A⟧ then φ.den ε ν (γ.snoc z) else .const
  | .recur k is, γ => .recur k (ε[ν; γ]⟦is ·⟧)

open scoped Classical in
theorem den_pi_congr {A A' : ZFSet.{u}} {f f' : ZFSet.{u} → SForm.{u} α} (h : A = A') (hf : ∀ z ∈ A, f z = f' z) :
    SForm.pi A (fun z => if z ∈ A then f z else .const) =
      SForm.pi A' (fun z => if z ∈ A' then f' z else .const) := by
  subst h
  congr 1
  funext z
  by_cases hz : z ∈ A
  · simp [hz, hf z hz]
  · simp [hz]

theorem den_subst (φ : Form ζ ℓ α n) (σ : Subst ζ ℓ n m) (γ : Slots.{u} m) :
    (φ.subst σ).den ε ν γ = φ.den ε ν (ε[ν; γ]⟦σ ·⟧) := by
  induction φ generalizing m with
  | const => rfl
  | pi A φ ih =>
    simp only [subst, den]
    refine den_pi_congr (by simp) fun z _ => ?_
    rw [ih, Expr.denote_substLift]
  | recur => simp [subst, den, Subst.comp]

end Form

theorem Inductive.FormEq.den {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι} {ε : SemEnv.{u} ζ ι.nlevels}
    {ν : Param ι.nlevels → Nat} {J : TypingRel ζ ι.nlevels} {Γ : Ctx ζ ι.nlevels 0 n} {σ}
    {φ φ' : Form ζ ι.nlevels ι.ar n} (h : I.FormEq E J Γ σ φ φ') (hJ : Sem J ε ν)
    {γ : Slots.{u} n} (hγ : ε[ν] ⊨ γ : Γ) : φ.den ε ν γ = φ'.den ε ν γ := by
  induction h with
  | const => rfl
  | pi hA _ ih =>
    simp only [Form.den]
    exact Form.den_pi_congr (hJ hA γ hγ).eq fun z hz => ih (hγ.snoc hz)
  | recur hi =>
    refine congrArg (SForm.recur _) (funext fun i => ?_)
    exact (hJ (hi i) γ hγ).eq

end Forms

section Former

variable {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} {E : Env ζ} {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat}

theorem Expr.denote_boundVars {k : Nat} (θ : Slots.{u} n) (xs : Slots.{u} k) :
    (ε[ν; Fin.append θ xs]⟦Expr.boundVars n k 0 ·⟧) = xs := by
  funext i
  simp only [Expr.boundVars, Expr.denote]
  exact Fin.append_right θ xs i

theorem IndArgs.denote_ind_wkN {k : Nat} (a : IndArgs ζ ℓ n ι) (θ : Slots.{u} n) (δ : Slots.{u} k) (s)
    (is : Subst ζ ℓ (ι.nindices s) (n + k)) :
    ε[ν; Fin.append θ δ]⟦(a.subst (Subst.wkN k)).ind s is⟧ =
      (ε.get a.head a.levels).block (ε[ν; θ]⟦a.params ·⟧) s (ε[ν; Fin.append θ δ]⟦is ·⟧) := by
  simp only [IndArgs.ind, Expr.denote, Subst.comp, Expr.denote_subst, Subst.denote_wkN]

/-- The type formers of a container instance denote least types. -/
theorem ContainerOK.former {a : IndArgs ζ ℓ n ι} (h : ContainerOK E ε ν a.head a.levels) {θ : Slots.{u} n}
    (hp : a.ParamsOK E ε ν θ) : ((a.types E).sem ε ν θ).IsLfp (fun s => ε[ν; θ]⟦a.former E s⟧) ∧
      ∀ s xs, (ε.get a.head a.levels).block (ε[ν; θ]⟦a.params ·⟧) s xs = Aczel.apps ε[ν; θ]⟦a.former E s⟧ xs := by
  have ⟨V, hV, e⟩ := h.own _ hp
  rw [← a.types_sem (E := E) θ] at hV
  have hf : (fun s => ε[ν; θ]⟦a.former E s⟧) = V := by
    funext s
    rw [IndArgs.former, Ctx.denote_lam, ← hV.fams.lam_apps s]
    refine Domains.fold_congr Aczel.lam (fun _ _ _ h => Aczel.lam_congr h) fun xs _ => ?_
    rw [IndArgs.denote_ind_wkN, Expr.denote_boundVars, e]
  rw [hf]
  exact ⟨hV, fun s xs => (e s xs).trans (congrArg (Aczel.apps · xs) (congrFun hf s).symm)⟩

end Former

theorem append_castLE {n k k' : Nat} (h : n + k ≤ n + k') (γ : Slots.{u} n) (δ : Slots.{u} k') :
    (fun v => Fin.append γ δ (Fin.castLE h v)) =
      Fin.append γ fun j => δ (j.castLE (Nat.le_of_add_le_add_left h)) := by
  funext v
  cases v using Fin.addCases with
  | left v =>
    rw [Fin.append_left]
    exact Fin.append_left γ δ v
  | right v =>
    rw [Fin.append_right]
    exact Fin.append_right γ δ (v.castLE (Nat.le_of_add_le_add_left h))

variable {ζ : Sigs} {n m : Nat} {ι : IndSig} {E : Env ζ} {I : Inductive ζ ι}
  {ε : SemEnv.{u} ζ ι.nlevels} {ν : Param ι.nlevels → Nat} {J : TypingRel ζ ι.nlevels}
  {π : Slots.{u} ι.nparams} {V : Slots.{u} ι.nsorts}

namespace Inductive

/-- The values of the variables of a group. -/
noncomputable def env (π : Slots.{u} ι.nparams) (V : Slots.{u} ι.nsorts) : (g : ι.Grp) → Slots.{u} (amb ι g)
  | none => π
  | some _ => Fin.append π V

variable (E I ε ν π V) in
noncomputable def semBlk : SemBlk.{u} ι where
  grp g := (I.group E g).sem ε ν (env π V g)
  val g s := ε[ν; Fin.append π V]⟦I.former E ⟨g, s⟩⟧
  form g s c f δ := (I.forms g s c f).den ε ν (Fin.append π δ)
  isRec g s c f := (I.forms g s c f).isRec

theorem semBlk_val_none : (I.semBlk E ε ν π V).val none = V :=
  funext fun s => by simp [semBlk, former, Expr.denote]

theorem groupForm_den {g : ι.Grp} {s c f} {U : Slots.{u} (ι.sigOf g).nsorts} {δ : Slots.{u} f.val} :
    (I.groupForm g s c f).den ε ν (Fin.append (Fin.append (env π V g) U) δ) =
      (I.semBlk E ε ν π V).form g s c f δ := by
  rw [groupForm, Form.den_subst]
  simp only [semBlk]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left v => cases g <;> simp [Expr.denote, env]
  | right j => simp [Expr.denote]

/-- What a role says about the value of its variable. -/
def RoleInv (π : Slots.{u} ι.nparams) (Q : ι.ClsPred.{u}) (ε : SemEnv.{u} ζ ι.nlevels) (ν : Param ι.nlevels → Nat)
    (γ : Slots.{u} n) (x : ZFSet.{u}) : Role ζ ι n → Prop
  | .param w => x = π w
  | .type k => ∀ xs, ∀ y ∈ Aczel.apps x xs, Q k xs y
  | .field φ => (φ.den ε ν γ).Good Q x

def Inv (π : Slots.{u} ι.nparams) (Q : ι.ClsPred.{u}) (ε : SemEnv.{u} ζ ι.nlevels) (ν : Param ι.nlevels → Nat)
    (R : Roles ζ ι n) (γ : Slots.{u} n) : Prop :=
  ∀ v, RoleInv π Q ε ν γ (γ v) (R v)

variable {Q : ι.ClsPred.{u}} {R : Roles ζ ι n} {γ γ' : Slots.{u} n}

theorem RoleInv.subst {σ : Subst ζ ι.nlevels n m} {γ : Slots.{u} m} {x : ZFSet.{u}} {r : Role ζ ι n} :
    RoleInv π Q ε ν γ x (r.subst σ) ↔ RoleInv π Q ε ν (ε[ν; γ]⟦σ ·⟧) x r := by
  cases r <;> simp [RoleInv, Role.subst, Form.den_subst]

theorem Inv.snoc (h : Inv π Q ε ν R γ) (x : ZFSet.{u}) : Inv π Q ε ν R.snoc (γ.snoc x) := by
  intro v
  cases v using Fin.lastCases with
  | last =>
    simp only [Roles.snoc, Slots.snoc, Fin.snoc_last]
    trivial
  | cast v =>
    simp only [Roles.snoc, Slots.snoc, Fin.snoc_castSucc]
    rw [RoleInv.subst, Subst.denote_wk]
    exact h v

theorem Inv.bind (h : Inv π Q ε ν R γ) {g : ι.Grp} {U : Slots.{u} (ι.sigOf g).nsorts}
    (hU : ∀ s xs, ∀ y ∈ Aczel.apps (U s) xs, Q ⟨g, s⟩ xs y) :
    Inv π Q ε ν (R.bind g) (Fin.append γ U) := by
  intro v
  cases v using Fin.addCases with
  | left v =>
    simp only [Roles.bind, Fin.append_left]
    rw [RoleInv.subst, Subst.denote_wkN]
    exact h v
  | right s =>
    simp only [Roles.bind, Fin.append_right]
    exact hU s

theorem Inv.fields (h : Inv π Q ε ν R γ) {count : Nat} {φ} {δ : Slots.{u} count}
    (hδ : ∀ f, ((φ f).den ε ν (Fin.append γ (δ.pre f))).Good Q (δ f)) :
    Inv π Q ε ν (R.fields count φ) (Fin.append γ δ) := by
  intro v
  cases v using Fin.addCases with
  | left v =>
    simp only [Roles.fields, Fin.append_left]
    rw [RoleInv.subst, Subst.denote_wkN]
    exact h v
  | right f =>
    simp only [Roles.fields, Fin.append_right, RoleInv]
    rw [Form.den_subst]
    simp only [Expr.denote]
    rw [append_castLE]
    exact hδ f

/-- The form of a positive type does not depend on the types of the block. -/
theorem Pos.den_fixed : ∀ {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {t u φ}, I.Pos E J Γ R t u φ →
    ∀ {γ γ' : Slots.{u} n}, (∀ v, (R v).Fixed → γ v = γ' v) → φ.den ε ν γ = φ.den ε ν γ'
  | _, _, _, _, _, _, .const .., _, _, _ => rfl
  | _, _, _, _, _, _, .pi A b v w _ _ hA hb, γ, γ', hs => by
    simp only [Form.den]
    refine Form.den_pi_congr (hA.denote fun v hv => hs v hv.fixed) fun z _ => Pos.den_fixed hb fun v hv => ?_
    cases v using Fin.lastCases with
    | last => simp [Slots.snoc]
    | cast v => simpa [Slots.snoc] using hs v (by simpa [Roles.snoc] using hv)
  | _, _, _, _, _, _, .type _ _ _ _ _ hi, _, _, hs
  | _, _, _, _, _, _, .nest _ _ _ _ _ _ _ hi _ _ _ _, _, _, hs => by
    simp only [Form.den, funext fun i => (hi i).denote (ε := ε) (ν := ν) hs]

variable (hJ : Sem J ε ν) (hC : ∀ g, ContainerOK E ε ν (I.inst g).head (I.inst g).levels)

/-- The forms found by a derivation have the values of the stated forms. -/
theorem GroupPos.den_form (hJ : Sem J ε ν) {g : ι.Grp} {σ : Subst ζ ι.nlevels n (amb ι g)} {s c}
    {φ : (f : Fin ((ι.sigOf g).nfields s c)) → Form ζ ι.nlevels ι.ar (n + (ι.sigOf g).nsorts + f.val)} {f}
    (hφ : I.FormEq E J (I.ambCtx g ++ (I.group E g).fams ++ (I.group E g).tele s c f.val f.isLt.le)
      (embed ζ ι g f.val)
      ((φ f).subst ((σ.liftN _).liftN _)) (I.groupForm g s c f))
    (henv : ε[ν] ⊨ env π V g : I.ambCtx g) {U : Slots.{u} (ι.sigOf g).nsorts}
    (hU : ((I.semBlk E ε ν π V).grp g).Fams U) {δ : Slots.{u} ((ι.sigOf g).nfields s c)}
    (hδ : ((I.semBlk E ε ν π V).grp g).Fields U s c δ) :
    (φ f).den ε ν (Fin.append (Fin.append (ε[ν; env π V g]⟦σ ·⟧) U) (δ.pre f)) =
      (I.semBlk E ε ν π V).form g s c f (δ.pre f) := by
  have h := hφ.den hJ (Group.ctx_tele f.isLt.le henv hU fun j _ => hδ j)
  rw [groupForm_den (E := E), Form.den_subst, Expr.denote_substLiftN] at h
  simp only [Fin.append_left, Fin.append_right] at h
  rw [Expr.denote_substLiftN] at h
  simpa only [Fin.append_left, Fin.append_right] using h

variable (henv : ∀ g, ε[ν] ⊨ env π V g : I.ambCtx g)
  (hlfp : ∀ g, ((I.semBlk E ε ν π V).grp g).IsLfp ((I.semBlk E ε ν π V).val g))
  {P : ι.ClsPred.{u}}
  (hP : ∀ g s c δ, (I.semBlk E ε ν π V).Fields g s c δ →
    (I.semBlk E ε ν π V).FieldsGood ((I.semBlk E ε ν π V).Mem P) g s c δ →
    P ⟨g, s⟩ ((I.semBlk E ε ν π V).tgt g s c δ) ((I.semBlk E ε ν π V).con g s c δ))
include hJ hC henv hlfp hP

mutual

theorem Pos.ind : ∀ {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {t u φ}, I.Pos E J Γ R t u φ →
    ∀ {γ : Slots.{u} n}, ε[ν] ⊨ γ : Γ → Inv π ((I.semBlk E ε ν π V).Mem P) ε ν R γ →
      ∀ x ∈ ε[ν; γ]⟦t⟧, (φ.den ε ν γ).Good ((I.semBlk E ε ν π V).Mem P) x
  | _, _, _, _, _, _, .const _ _ _, _, _, _, _, _ => trivial
  | _, _, _, _, _, _, .pi A b v w ht _ _ hb, γ, hγ, hi, x, hx => by
    rw [(hJ ht γ hγ).eq] at hx
    simp only [Expr.denote] at hx
    obtain ⟨f, hf, rfl⟩ := Aczel.mem_pi.mp hx
    simp only [Form.den, SForm.Good]
    intro z hz
    rw [ite_eq_left hz, Aczel.app_lam hz]
    exact Pos.ind hb (hγ.snoc hz) (hi.snoc z) _ (hf z hz)
  | _, _, _, _, _, _, .type y k is ht hy _, γ, hγ, hi, x, hx => by
    rw [(hJ ht γ hγ).eq, Expr.denote_apps] at hx
    have := hi y
    rw [hy] at this
    exact this _ x hx
  | _, _, _, _, _, _, .nest (Γ₀ := Γ₀) (R₀ := R₀) ρ g a s is ht hargs _ hr hcl heq hg, γ, hγ, hi, x, hx => by
    have hc := heq.container (a := a.subst (I.close E R₀)) (hC g)
    have ⟨U, hU, e⟩ := ContainerOK.at (a := a.subst fun v => .var (ρ v)) hc (hargs.ok hJ hγ)
    rw [IndArgs.types_ren] at hU
    rw [(hJ ht γ hγ).eq, e] at hx
    have hθ' : ε[ν] ⊨ (ε[ν; env π V (some g)]⟦I.close E R₀ ·⟧) : Γ₀ := semCtx_iff_get.mpr fun v => by
      have := (hJ (hcl v) _ (henv (some g))).mem
      rwa [Expr.denote_subst] at this
    have hinv : Inv π ((I.semBlk E ε ν π V).Mem P) ε ν R₀ (fun v => γ (ρ v)) := fun v => by
      have h₁ := hi (ρ v)
      have h₂ := hr.roles v
      cases hv : R₀ v with
      | param w => rw [hv] at h₂; rwa [h₂] at h₁
      | type k => rw [hv] at h₂; rwa [h₂] at h₁
      | field φ => rw [hv] at h₂; exact h₂.elim
    have hsem : (((a.block E).types.inst a.levels a.params).sem ε ν (ε[ν; env π V (some g)]⟦I.close E R₀ ·⟧)) =
        (I.semBlk E ε ν π V).grp (some g) := by
      refine Eq.trans ?_ (heq.sem hJ (henv (some g)))
      change (a.types E).sem ε ν _ = _
      rw [IndArgs.types_sem, IndArgs.types_sem]
      simp only [IndArgs.subst, Subst.comp, Expr.denote_subst]
    refine GroupPos.ind hg (hr.ctx hγ) hinv hθ' ?_ hsem hU s _ x hx
    constructor
    · intro v k hv xs y hy
      have h₁ := hinv v
      rw [hv] at h₁
      simp only [Inductive.close, hv]
      exact (h₁ xs y hy).1
    · intro v hv
      have h₁ := hinv v
      have h₂ := hr.roles v
      cases hv' : R₀ v with
      | param w =>
        rw [hv'] at h₁
        simp only [Inductive.close, hv', Expr.denote, env, Fin.append_left]
        exact h₁
      | type k => simp [hv', Role.Fixed] at hv
      | field φ => rw [hv'] at h₂; exact h₂.elim

theorem GroupPos.ind : ∀ {n : Nat} {Γ : Ctx ζ ι.nlevels 0 n} {R : Roles ζ ι n} {g : ι.Grp}
    {S : Group ζ ι.nlevels n (ι.sigOf g).types} {σ}, I.GroupPos E J Γ R g S σ → ∀ {θ : Slots.{u} n},
    ε[ν] ⊨ θ : Γ → Inv π ((I.semBlk E ε ν π V).Mem P) ε ν R θ → ε[ν] ⊨ (ε[ν; env π V g]⟦σ ·⟧) : Γ →
    R.Le θ (ε[ν; env π V g]⟦σ ·⟧) →
    S.sem ε ν (ε[ν; env π V g]⟦σ ·⟧) = (I.semBlk E ε ν π V).grp g →
    ∀ {U : Slots.{u} (ι.sigOf g).nsorts}, (S.sem ε ν θ).IsLfp U →
      ∀ s xs, ∀ x ∈ Aczel.apps (U s) xs, (I.semBlk E ε ν π V).Mem P ⟨g, s⟩ xs x
  | _, _, R, g, S, σ, hg@(.mk φ ht _ hφ), θ, hθ, hi, hθ', hle, hm, U, hU => by
    refine hU.induct (fun s xs x => (I.semBlk E ε ν π V).Mem P ⟨g, s⟩ xs x) fun s c δ hδ => ?_
    have hsub : ∀ s xs, ∀ y ∈ Aczel.apps ((S.sem ε ν θ).sub U
        (fun s xs x => (I.semBlk E ε ν π V).Mem P ⟨g, s⟩ xs x) s) xs, (I.semBlk E ε ν π V).Mem P ⟨g, s⟩ xs y :=
      fun s xs y hy => (SemGroup.mem_sub.mp hy).2.2
    have ⟨h₁, e₁⟩ := GroupPos.step hJ hC hg hθ hθ' hU.fams.sub (hm ▸ (hlfp g).fams) hle
      (fun s xs y hy => (hsub s xs y hy).1) s c δ hδ
    rw [hm] at h₁ e₁
    have hp := fun f => @Pos.ind _ _ _ _ _ _ (ht s c f)
    have key : ∀ (k : Nat) (f : Fin ((ι.sigOf g).nfields s c)), f.val < k → ((φ s c f).den ε ν
        (Fin.append (Fin.append θ ((S.sem ε ν θ).sub U fun s xs x => (I.semBlk E ε ν π V).Mem P ⟨g, s⟩ xs x))
          (δ.pre f))).Good ((I.semBlk E ε ν π V).Mem P) (δ f) := by
      intro k
      induction k with
      | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
      | succ k ih =>
        exact fun f hf => hp f (Group.ctx_tele f.isLt.le hθ hU.fams.sub fun j _ => hδ j)
          ((hi.bind hsub).fields fun j => ih (j.castLE f.isLt.le) (Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ hf))) _ (hδ f)
    have hgood : (I.semBlk E ε ν π V).FieldsGood ((I.semBlk E ε ν π V).Mem P) g s c δ := fun f => by
      rw [← GroupPos.den_form hJ (hφ s c f) (henv g) (hlfp g).fams h₁,
        ← (ht s c f).den_fixed ((hle.bind fun s xs y hy => (hsub s xs y hy).1).fields _).fixed]
      exact key _ f (Nat.lt_succ_self _)
    have hl : (S.sem ε ν θ).con s c δ = (I.semBlk E ε ν π V).con g s c δ := by
      rw [SemBlk.con, ← hm]
      rfl
    rw [e₁, hl]
    exact ⟨(hlfp g).intro h₁, hP g s c δ h₁ hgood⟩

end

end Inductive

open Inductive

theorem BlockWF.env_ok (hπ : ε[ν] ⊨ π : I.params) (hV : (I.types.sem ε ν π).IsLfp V) :
    ∀ g, ε[ν] ⊨ env π V g : I.ambCtx g
  | none => hπ
  | some _ => Group.ctx_fams.mpr ⟨hπ, hV.fams⟩

/-- A block that satisfies the rule has least types and an induction principle over all its classes. -/
theorem BlockWF.semBlk_ok (h : BlockWF J E I) (hJ : Sem J ε ν)
    (hC : ∀ g, ContainerOK E ε ν (I.inst g).head (I.inst g).levels) (hπ : ε[ν] ⊨ π : I.params)
    (hV : (I.types.sem ε ν π).IsLfp V) : (I.semBlk E ε ν π V).OK := by
  have henv := BlockWF.env_ok hπ hV
  have hlfp : ∀ g, ((I.semBlk E ε ν π V).grp g).IsLfp ((I.semBlk E ε ν π V).val g) := by
    rintro (_ | g)
    · rw [semBlk_val_none]
      exact hV
    · exact ((hC g).former ((h.insts g).ok hJ (henv (some g)))).1
  have hid (g) : (ε[ν; env π V g]⟦Subst.id ·⟧) = env π V g := funext fun v => by simp [Subst.id, Expr.denote]
  have hrefl {n : Nat} (R : Roles ζ ι n) (θ : Slots.{u} n) : R.Le θ θ := ⟨fun _ _ _ _ _ h => h, fun _ _ => rfl⟩
  have hparam (Q : ι.ClsPred.{u}) : Inv π Q ε ν (.param : Roles ζ ι ι.nparams) π := fun v => rfl
  have hind (P : ι.ClsPred.{u}) (hP) (g : ι.Grp)
      (hi : Inv π ((I.semBlk E ε ν π V).Mem P) ε ν (ambRoles g) (env π V g)) :=
    GroupPos.ind hJ hC henv hlfp hP (h.positive g) (henv g) hi (by rw [hid]; exact henv g)
      (by rw [hid]; exact hrefl _ _) (by rw [hid]; rfl) (hlfp g)
  have hinv (P : ι.ClsPred.{u}) (hP) : ∀ g, Inv π ((I.semBlk E ε ν π V).Mem P) ε ν (ambRoles g) (env π V g)
    | none => hparam _
    | some _ => (hparam _).bind (g := none) fun s xs y hy =>
        hind P hP none (hparam _) s xs y (by rwa [semBlk_val_none])
  refine ⟨hlfp, fun P hP ⟨g, s⟩ xs x hx => (hind P hP g (hinv P hP g) s xs x hx).2, fun {g s c δ} hδ => ?_⟩
  have hP : ∀ g s c δ, (I.semBlk E ε ν π V).Fields g s c δ →
      (I.semBlk E ε ν π V).FieldsGood ((I.semBlk E ε ν π V).Mem fun _ _ _ => True) g s c δ →
      True := fun _ _ _ _ _ _ => trivial
  have hi := hinv _ hP g
  cases h.positive g with | mk φ ht _ hφ =>
  have hb : Inv π ((I.semBlk E ε ν π V).Mem fun _ _ _ => True) ε ν ((ambRoles g).bind g)
      (Fin.append (env π V g) ((I.semBlk E ε ν π V).val g)) := hi.bind fun s xs y hy => ⟨hy, trivial⟩
  have key : ∀ (k : Nat) (f : Fin ((ι.sigOf g).nfields s c)), f.val < k → ((φ s c f).den ε ν
      (Fin.append (Fin.append (env π V g) ((I.semBlk E ε ν π V).val g)) (δ.pre f))).Good
        ((I.semBlk E ε ν π V).Mem fun _ _ _ => True) (δ f) := by
    intro k
    induction k with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      exact fun f hf => Pos.ind hJ hC henv hlfp hP (ht s c f)
        (Group.ctx_tele f.isLt.le (henv g) (hlfp g).fams fun j _ => hδ j)
        (hb.fields fun j => ih (j.castLE f.isLt.le) (Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ hf))) _ (hδ f)
  intro f
  have hd := GroupPos.den_form (E := E) hJ (hφ s c f) (henv g) (hlfp g).fams hδ
  rw [hid] at hd
  rw [← hd]
  exact key _ f (Nat.lt_succ_self _)

end Metalean
