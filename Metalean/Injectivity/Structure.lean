/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
Modified by the soulgem authors, 2026.
-/
module

public import Metalean.Injectivity.Formation
public import Metalean.Typing.Structure

@[expose] public section

/-! Constructors and projections. A value of a type with one constructor and no indices carries its fields. -/

namespace Metalean

open OmegaCompletePartialOrder Inductive

variable {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n} {ι : IndSig}
  {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {σ : Subst ζ ℓ m n} {ρ : Val ζ ℓ n m}

/-- Fields given by values of their types extend a valuation of the types of the block. -/
theorem Block.fields {I : Inductive ζ ι} (j : Block E Δ I) {us : Fin ι.nlevels → Level ℓ}
    {ψ₁ ψ₂ : Subst ζ ℓ (ι.nparams + ι.nsorts) n} {xs : Val ζ ℓ n (ι.nparams + ι.nsorts)}
    {fs gs : Subst ζ ℓ (ι.nfields s c) n} {ys : Val ζ ℓ n (ι.nfields s c)}
    (v : Related E Δ I.ctx{us} ψ₁ ψ₂ xs)
    (hf : ∀ i, E[Δ] ⊢ fs i ≡ gs i :
      (I.types.type s c i){us}.subst (Fin.append ψ₁ fun k => fs (k.castLE i.isLt.le)))
    (hx : ∀ i, project E Δ
        (name E Δ ((I.types.type s c i){us}.subst (Fin.append ψ₁ fun k => fs (k.castLE i.isLt.le))) (fs i))
        (eval E Δ (I.types.type s c i){us} (Fin.append ψ₁ fun k => fs (k.castLE i.isLt.le))
          (Fin.append xs fun k => ys (k.castLE i.isLt.le)), ys i) = ys i)
    (k : Nat) (hk : k ≤ ι.nfields s c) :
    Related E Δ (I.ctx ++ I.types.tele s c k hk){us} (Fin.append ψ₁ fun i : Fin k => fs (i.castLE hk))
      (Fin.append ψ₂ fun i : Fin k => gs (i.castLE hk)) (Fin.append xs fun i : Fin k => ys (i.castLE hk)) := by
  induction k with
  | zero => simpa [Group.tele]
  | succ k ih =>
    let i : Fin (ι.nfields s c) := ⟨k, hk⟩
    have e := (ih i.isLt.le).extend (j.field us s c i) (hf i) (hx i)
    have a {α : Type} (f : Fin (ι.nfields s c) → α) :
        (fun b : Fin (k + 1) => f (b.castLE hk)) = Fin.snoc (fun b : Fin k => f (b.castLE i.isLt.le)) (f i) := by
      funext b
      cases b using Fin.lastCases <;> simp [i] <;> rfl
    rw [a fs, a gs, a ys, Fin.append_snoc, Fin.append_snoc, Fin.append_snoc]
    exact e

theorem eval_base (b : IndArgs ζ ℓ m ι) : (fun i => eval E Δ (b.base E i) σ ρ) =
    Fin.append (fun p => eval E Δ (b.params p) σ ρ) fun s => eval E Δ (b.former E s) σ ρ :=
  Fin.append_comp _ _ (fun e => eval E Δ e σ ρ)

/-- The value of a field type, at the values of the parameters, the types and the fields before it. -/
theorem eval_fieldType (b : IndArgs ζ ℓ m ι) (fs : Subst ζ ℓ (ι.nfields s c) m) (i) :
    eval E Δ (b.fieldType E s c fs i) σ ρ = eval E Δ ((b.block E).types.type s c i){b.levels}
      (Fin.append ((b.subst σ).base E) fun k => (fs (k.castLE i.isLt.le)).subst σ)
      (Fin.append (Fin.append (fun p => eval E Δ (b.params p) σ ρ) fun s => eval E Δ (b.former E s) σ ρ)
        fun k => eval E Δ (fs (k.castLE i.isLt.le)) σ ρ) := by
  rw [IndArgs.fieldType, eval_subst, Subst.append_comp, Fin.append_comp _ _ (fun e => eval E Δ e σ ρ),
    IndArgs.base_subst, eval_base]

section

variable {b : IndArgs ζ ℓ m ι} {fs : Subst ζ ℓ (ι.nfields s c) m}
  (hE : EnvWF E) (j : Block E Δ (b.block E)) (hargs : IndArgsJudgment E Δ Γ b b)
include hE hargs

theorem IndArgsJudgment.names (w : Admissible E Δ Γ σ ρ) :
    IndArgsEq E Δ (b.subst σ) (indArgsName E Δ (b.subst σ)) :=
  eq_indArgsName fun p => by simpa using! w.refl.sub (hargs.params p).eq

include j

/-- The parameters and the types of the block at a valuation, and their names. -/
theorem Related.base (w : Admissible E Δ Γ σ ρ) :
    Related E Δ (b.block E).ctx{b.levels} ((b.subst σ).base E) ((indArgsName E Δ (b.subst σ)).base E)
      (Fin.append (fun p => eval E Δ (b.params p) σ ρ) fun s => eval E Δ (b.former E s) σ ρ) := by
  have hI : InductiveWF E (b.block E) := (hE.entryWF _).block
  have hw := w.comp (ψ := b.base E) (hI.ctxWF.instLevel b.levels) (Judgment.base hE j hargs w.source)
  have e := (hargs.names hE w).base hE
  rw [IndArgs.base_subst] at hw
  rw [eval_base] at hw
  exact (j.ctx b.levels).related hw e

theorem Judgment.fieldType_value (w : Admissible E Δ Γ σ ρ)
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i) (b.fieldType E s c fs i)) {ts : Subst ζ ℓ (ι.nfields s c) n}
    (ef : ∀ i, E[Δ] ⊢ (fs i).subst σ ≡ ts i : (b.subst σ).fieldType E s c (fs.comp σ) i) (i) :
    eval E Δ (b.fieldType E s c fs i) σ ρ =
      eval E Δ ((b.block E).types.type s c i){b.levels}
        (Fin.append ((indArgsName E Δ (b.subst σ)).base E) fun k => ts (k.castLE i.isLt.le))
        (Fin.append (Fin.append (fun p => eval E Δ (b.params p) σ ρ) fun s => eval E Δ (b.former E s) σ ρ)
          fun k => eval E Δ (fs (k.castLE i.isLt.le)) σ ρ) := by
  have h := j.fields (s := s) (c := c) (Related.base hE j hargs w) (fs := fs.comp σ) (gs := ts)
    (ys := fun k => eval E Δ (fs k) σ ρ) (fun i => ef i) (fun i => by
      have h := (hf i).fixed w
      rw [eval_fieldType, IndArgs.fieldType_subst] at h
      exact h) i.val i.isLt.le
  rw [eval_fieldType]
  exact (j.field b.levels s c i).agrees h

end

/-- The projections of a constructor term are its fields. -/
theorem projectedFields {b₁ b₂ : IndArgs ζ ℓ n ι} (hE : EnvWF E) (h : Projectible ι s c)
    {fs : Subst ζ ℓ (ι.nfields s c) n} {t : Expr ζ ℓ n} (hw : ∀ f, (b₁.block E).ProjAllowed s c f b₁.levels)
    (ht : E[Δ] ⊢ b₁.ctor s c fs ≡ t : b₁.ind s h.indices) (i) :
    E[Δ] ⊢ fs i ≡ .proj i.val t : b₁.fieldType E s c fs i := by
  have ⟨hp, hf⟩ := ht.left.ctor_typed hE
  have hargs : IndArgsEq E Δ b₁ b₁ := ⟨rfl, rfl, hp⟩
  have e i := h.proj_ctor hE i (hw i) hp hf
  have q := (e i).symm.trans (hargs.proj hE h i (hw i) ht)
  exact .defeqDF (hargs.fieldType hE i fun g _ => e g) q

theorem project_record {b : IndArgs ζ ℓ n ι} (h : Projectible ι s c) (hl : (b.block E).level{b.levels}.rel)
    (is : Subst ζ ℓ (ι.nindices s) n) (xs : Val ζ ℓ n ι.nparams) (ws : Val ζ ℓ n ι.nsorts)
    (t : Expr ζ ℓ n) (x : V ζ ℓ n) :
    let a := indArgsName E Δ b
    let ts := fun i => name E Δ (a.projType E s c t i) (.proj i.val t)
    let vs := projectField (project E Δ) ts (fun i => .ofFun fun ys =>
      eval E Δ ((b.block E).types.type s c i){b.levels}
        (Fin.append (a.base E) fun j => .proj j.val t) (Fin.append (Fin.append xs ws) ys))
      fun i => (unpack (unpack x).components).field i.val fun z => pack (.ne (.proj i.val z))
    project E Δ t (inductiveCode E Δ b s is (fun _ => eval E Δ) xs ws, x) =
      withFields s c (unpack x).major (pack (.ctor a s c ts vs)) := by
  have hs : ∃ d, Projectible ι s d := ⟨c, h⟩
  obtain rfl := h.ctor_unique hs.choose
  dsimp only
  rw [project_unfold, next, inductiveCode, unpack_pack, reflect]
  simp [indArgsName, -Level.rel, hl, hs]

theorem record_components {b : IndArgs ζ ℓ n ι} (h : Projectible ι s c) (hl : (b.block E).level{b.levels}.rel)
    {is : Subst ζ ℓ (ι.nindices s) n} {xs : Val ζ ℓ n ι.nparams} {ws : Val ζ ℓ n ι.nsorts}
    {t : Expr ζ ℓ n} {x : V ζ ℓ n}
    (hx : project E Δ t (inductiveCode E Δ b s is (fun _ => eval E Δ) xs ws, x) = x) :
    let a := indArgsName E Δ b
    let ts := fun i => name E Δ (a.projType E s c t i) (.proj i.val t)
    let y := fun i : Fin (ι.nfields s c) => field (unpack x).components i.val
    pack (.ctor a s c ts y) = (unpack x).components ∧
    ∀ f, project E Δ (ts f) (eval E Δ ((b.block E).types.type s c f){b.levels}
      (Fin.append (a.base E) fun i => .proj i.val t)
      (Fin.append (Fin.append xs ws) fun i => y (i.castLE f.isLt.le)), y f) = y f := by
  intro a ts y
  let zs (i : Fin (ι.nfields s c)) :=
    (unpack (unpack x).components).field i.val fun z => pack (.ne (.proj i.val z))
  let d (i : Fin (ι.nfields s c)) : (Fin i.val → V ζ ℓ n) →𝒄 V ζ ℓ n :=
    .ofFun fun ys => eval E Δ ((b.block E).types.type s c i){b.levels}
      (Fin.append (a.base E) fun j => .proj j.val t) (Fin.append (Fin.append xs ws) ys)
  let vs := projectField (project E Δ) ts d zs
  have eq : withFields s c (unpack x).major (pack (.ctor a s c ts vs)) = x :=
    (project_record h hl is xs ws t x).symm.trans hx
  have hc : pack (.ctor a s c ts vs) = (unpack x).components := by
    simpa using congrArg (fun v => (unpack v).components) eq
  have hf : vs = y := funext fun i => by
    simpa using congrArg (fun v => field v i.val) hc
  have hv : projectField (project E Δ) ts d vs = vs :=
    projectField_idempotent (project E Δ) (project_idempotent E Δ) ts d zs
  rw [hf] at hv hc
  exact ⟨hc, (projectField_eq_self_iff (project E Δ) ts d y).mp hv⟩

section

variable {b : IndArgs ζ ℓ m ι} (hE : EnvWF E) (j : Block E Δ (b.block E)) (hargs : IndArgsJudgment E Δ Γ b b)
  (h : Projectible ι s c) (w : Admissible E Δ Γ σ ρ)
include hE j hargs h w

theorem record_fixed {fs : Subst ζ ℓ (ι.nfields s c) m} (hl : (b.block E).level{b.levels}.rel)
    (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i) (b.fieldType E s c fs i))
    {is : Subst ζ ℓ (ι.nindices s) m} (ht : E[Γ] ⊢ b.ctor s c fs : b.ind s is) :
    project E Δ (name E Δ ((b.ind s is).subst σ) ((b.ctor s c fs).subst σ))
      (eval E Δ (b.ind s is) σ ρ, eval E Δ (b.ctor s c fs) σ ρ) = eval E Δ (b.ctor s c fs) σ ρ := by
  let B := b.subst σ
  let a := indArgsName E Δ B
  let t := name E Δ (B.ind s h.indices) (B.ctor s c (fs.comp σ))
  have hty : (b.ind s is).subst σ = B.ind s h.indices := congrArg (B.ind s) (h.indices_eq _).symm
  have ht' : E[Δ] ⊢ B.ctor s c (fs.comp σ) ≡ t : B.ind s h.indices := by
    have ht₀ := w.refl.sub ht
    rw [hty, IndArgs.ctor_subst] at ht₀
    exact eq_name ht₀
  have hw f : (B.block E).ProjAllowed s c f B.levels :=
    Inductive.projAllowed_of_ne_zero (ls := b.levels) (by simpa using hl)
  have e := hargs.names hE w
  have ef := projectedFields (b₂ := B) hE h hw ht'
  have en i : name E Δ (B.fieldType E s c (fs.comp σ) i) ((fs i).subst σ) =
      name E Δ (a.projType E s c t i) (.proj i.val t) :=
    name_eq (.ofDefEq (e.fieldType hE i fun g _ => ef g)) (ef i)
  have hl' : (B.block E).level{B.levels}.rel := hl
  rw [hty, IndArgs.ctor_subst, IndArgs.ind.eq_def b, IndArgs.ctor.eq_def b,
    eval_eq E Δ (.ind ..), eval_eq E Δ (.ctor ..), evaluate, evaluate]
  refine (project_record h hl' _ _ _ t _).trans ?_
  rw [constructorValue, ite_eq_left hl']
  simp only [components_withFields_ctor, major_withFields_ctor, unpack_pack, Layer.field_ctor]
  have hv := (projectField_eq_self_iff (project E Δ) (fun i => name E Δ (a.projType E s c t i) (.proj i.val t))
    (fun i => .ofFun fun ys => eval E Δ ((B.block E).types.type s c i){B.levels}
      (Fin.append (a.base E) fun j => .proj j.val t)
      (Fin.append (Fin.append (fun p => eval E Δ (b.params p) σ ρ) fun s => eval E Δ (b.former E s) σ ρ) ys))
    (fun i => eval E Δ (fs i) σ ρ)).mpr fun i => by
      have q := (hf i).fixed w
      rw [IndArgs.fieldType_subst, Judgment.fieldType_value hE j hargs w hf ef i] at q
      rw [← en i]
      exact q
  rw [hv]
  congr 3
  exact (funext en).symm

variable {maj : Expr ζ ℓ m} (hm : E[Γ] ⊢ maj : b.ind s h.indices)
include hm

omit hE j hargs in
theorem Projectible.name_major : E[Δ] ⊢ maj.subst σ ≡ name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ) :
    (b.subst σ).ind s h.indices := by
  have ht := eq_name (w.refl.sub hm)
  have e : (b.ind s h.indices).subst σ = (b.subst σ).ind s h.indices :=
    congrArg ((b.subst σ).ind s) (h.indices_eq _).symm
  rw [e] at ht ⊢
  exact ht

omit j in
/-- The projections of a major premise and of its name are equal. -/
theorem projection_names (hl : (b.block E).level{b.levels}.rel) (f : Fin (ι.nfields s c)) :
    let t := name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ)
    (E[Δ] ⊢ .proj f.val t ≡ .proj f.val (maj.subst σ) :
      (indArgsName E Δ (b.subst σ)).projType E s c t f) ∧
    name E Δ ((b.projType E s c maj f).subst σ) ((Expr.proj f.val maj).subst σ) =
      name E Δ ((indArgsName E Δ (b.subst σ)).projType E s c t f) (.proj f.val t) := by
  intro t
  have ht := h.name_major w hm
  have hw f : ((b.subst σ).block E).ProjAllowed s c f (b.subst σ).levels :=
    Inductive.projAllowed_of_ne_zero (ls := b.levels) (by simpa using hl)
  have e := hargs.names hE w
  have ef := e.proj hE h f (hw f) ht
  have et := TypeEq.ofDefEq (e.projType hE h f (hw f) ht)
  refine ⟨et.conv ef.symm, ?_⟩
  rw [IndArgs.projType_subst]
  exact name_eq et ef

/-- The value of a major premise holds the values of its projections. -/
theorem projection_arguments (hl : (b.block E).level{b.levels}.rel)
    (hx : project E Δ (name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ))
      (eval E Δ (b.ind s h.indices) σ ρ, eval E Δ maj σ ρ) = eval E Δ maj σ ρ) :
    pack (.ctor (indArgsName E Δ (b.subst σ)) s c
      (fun f : Fin (ι.nfields s c) => name E Δ ((b.projType E s c maj f).subst σ) ((Expr.proj f.val maj).subst σ))
      fun f => eval E Δ (.proj f.val maj) σ ρ) = (unpack (eval E Δ maj σ ρ)).components ∧
    ∀ f, project E Δ (name E Δ ((b.projType E s c maj f).subst σ) ((Expr.proj f.val maj).subst σ))
      (eval E Δ (b.projType E s c maj f) σ ρ, eval E Δ (.proj f.val maj) σ ρ) = eval E Δ (.proj f.val maj) σ ρ := by
  have hn := projection_names hE hargs h w hm hl
  dsimp only at hn
  rw [IndArgs.ind, eval_eq E Δ (.ind ..), evaluate] at hx
  have hr := record_components (b := b.subst σ) h hl hx
  dsimp only at hr
  have ⟨ex, q⟩ := hr
  simp only [(hn _).2, eval_proj, projectionValue]
  refine ⟨ex, fun f => ?_⟩
  have hv := j.fields (us := b.levels) (s := s) (c := c) (Related.base hE j hargs w).symm
    (fs := fun i => .proj i.val (name E Δ ((b.ind s h.indices).subst σ) (maj.subst σ)))
    (gs := fun i => .proj i.val (maj.subst σ)) (ys := fun i => field (unpack (eval E Δ maj σ ρ)).components i.val)
    (fun i => (hn i).1) q f.val f.isLt.le
  have d := (j.field b.levels s c f).agrees hv
  rw [show eval E Δ (b.projType E s c maj f) σ ρ = _ from eval_fieldType b _ f]
  simp only [eval_proj, projectionValue]
  exact (congrArg (fun v => project E Δ _ (v, _)) d.symm).trans (q f)

end

variable {a a₁ a₂ : IndArgs ζ ℓ m ι}

theorem not_rel {b : IndArgs ζ ℓ m ι} (h : ¬ (b.block E).level{b.levels}.rel) :
    (b.block E).level{b.levels} = .zero := by
  simpa using h

theorem Judgment.ctor {fs₁ fs₂ : Subst ζ ℓ (ι.nfields s c) m} (hE : EnvWF E) (j : Block E Δ (a₁.block E))
    (hargs : IndArgsJudgment E Δ Γ a₁ a₂)
    (hf : ∀ f, Judgment E Δ Γ (fs₁ f) (fs₂ f) (a₁.fieldType E s c fs₁ f)) :
    Judgment E Δ Γ (a₁.ctor s c fs₁) (a₂.ctor s c fs₂) (a₁.ind s (a₁.target E s c fs₁)) := by
  have h := hargs.eq.ctor hE fun f => (hf f).eq
  refine ⟨h, ?_, ?_⟩
  · intro σ τ ρ w
    have hq : IndArgsEq E Δ (a₁.subst σ) (a₂.subst τ) :=
      ⟨hargs.head, hargs.levels, fun p => by simpa using! w.sub (hargs.params p).eq⟩
    have ef f : name E Δ ((a₁.subst σ).fieldType E s c (fs₁.comp σ) f) (fs₁.comp σ f) =
        name E Δ ((a₂.subst τ).fieldType E s c (fs₂.comp τ) f) (fs₂.comp τ f) := by
      have := name_eq (w.type (hargs.eq.fieldType hE f fun g _ => (hf g).eq)) (w.sub (hf f).eq)
      rwa [IndArgs.fieldType_subst, IndArgs.fieldType_subst] at this
    simp only [IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue]
    have hv := funext fun i => (hf i).agrees w
    have hr : ((a₁.subst σ).block E).level{(a₁.subst σ).levels} = ((a₂.subst τ).block E).level{(a₂.subst τ).levels} := by
      simp only [IndArgs.block, hargs.head, hargs.levels]
    have hs := indArgsName_eq hE hq
    simp only [IndArgs.block] at hr
    rw [hv]
    simp only [IndArgs.subst] at hr hs ef ⊢
    rw [hr, hs]
    simp only [ef]
  · intro σ ρ w
    by_cases hs : (a₁.block E).level{a₁.levels}.rel ∧ Projectible ι s c
    · exact record_fixed hE j hargs.left hs.2 w hs.1 (fun f => (hf f).left) h.left
    rw [IndArgs.ind, IndArgs.ctor, eval_eq E Δ (.ind ..), evaluate,
      eval_eq E Δ (.ctor ..), evaluate, project_unfold, next, inductiveCode, unpack_pack, reflect]
    by_cases hl : (a₁.block E).level{a₁.levels}.rel
    · have hn : ¬ ∃ c, Projectible ι s c :=
        fun hd => hd.elim fun _ hd => hs ⟨hl, (hd.ctor_unique c).symm ▸ hd⟩
      rw [ite_eq_left (show ((indArgsName E Δ (a₁.subst σ)).block E).level{
        (indArgsName E Δ (a₁.subst σ)).levels}.rel from hl), dite_eq_right hn]
    · rw [ite_eq_right (show ¬ ((indArgsName E Δ (a₁.subst σ)).block E).level{
        (indArgsName E Δ (a₁.subst σ)).levels}.rel from hl), constructorValue,
        ite_eq_right (show ¬ ((a₁.subst σ).block E).level{(a₁.subst σ).levels}.rel from hl)]

/-- A value of a proposition is `⊥`. -/
theorem Judgment.ind_empty {x : Expr ζ ℓ m} {is : Subst ζ ℓ (ι.nindices s) m} (hz : (a.block E).level{a.levels} = .zero)
    (hx : Judgment E Δ Γ x x (a.ind s is)) (w : Admissible E Δ Γ σ ρ) : eval E Δ x σ ρ = ⊥ := by
  have hd := hx.fixed w
  rw [IndArgs.ind, eval_eq E Δ (.ind ..), evaluate, project_unfold, next, inductiveCode, unpack_pack, reflect] at hd
  have hl : ¬ ((indArgsName E Δ (a.subst σ)).block E).level{(indArgsName E Δ (a.subst σ)).levels}.rel := by
    change ¬ (a.block E).level{a.levels}.rel
    simp [hz]
  rwa [ite_eq_right hl, eq_comm] at hd

theorem InductiveWF.fieldLevel_zero {I : Inductive ζ ι} (hI : InductiveWF E I) {us : Fin ι.nlevels → Level ℓ} {f}
    (hw : I.ProjAllowed s c f us) (hz : I.level{us} = .zero) : (I.types.fieldLevel s c f){us} = .zero :=
  (hI.levelOK s c f).inst_zero (fun hi => hw hi _ (Nat.le_refl _)) hz

theorem Judgment.projDF {maj₁ maj₂ : Expr ζ ℓ m} {f : Fin (ι.nfields s c)} (hE : EnvWF E)
    (j : Block E Δ (a₁.block E)) (h : Projectible ι s c) (hw : (a₁.block E).ProjAllowed s c f a₁.levels)
    (hargs : IndArgsJudgment E Δ Γ a₁ a₂) (hm : Judgment E Δ Γ maj₁ maj₂ (a₁.ind s h.indices))
    (ht : Judgment E Δ Γ (a₁.projType E s c maj₁ f) (a₂.projType E s c maj₂ f)
      (.sort ((a₁.block E).types.fieldLevel s c f){a₁.levels})) :
    Judgment E Δ Γ (.proj f.val maj₁) (.proj f.val maj₂) (a₁.projType E s c maj₁ f) := by
  refine ⟨.projDF h hw hargs.head hargs.levels hargs.eq.params hm.eq ht.eq, fun w => ?_, fun {σ ρ} w => ?_⟩
  · rw [eval_proj, eval_proj, hm.agrees w]
  by_cases hl : (a₁.block E).level{a₁.levels}.rel
  · exact (projection_arguments hE j hargs.left h w hm.eq.left hl (hm.fixed w)).2 f
  have hz := not_rel hl
  rw [InductiveWF.fieldLevel_zero (hE.entryWF _).block hw hz] at ht
  have e := ht.fixed w
  rw [eval_eq E Δ .prop, evaluate, project_unfold] at e
  have hd : decodeProp E (eval E Δ (a₁.projType E s c maj₁ f) σ ρ) = eval E Δ (a₁.projType E s c maj₁ f) σ ρ := by
    simpa [next, reflect] using e
  have hk := project_decodeProp E Δ
    (name E Δ ((a₁.projType E s c maj₁ f).subst σ) ((Expr.proj f.val maj₁).subst σ))
    (eval E Δ (a₁.projType E s c maj₁ f) σ ρ) ⊥
  simpa [hd, eval_proj, hm.left.ind_empty hz w] using hk

theorem Judgment.projCtor {fs : Subst ζ ℓ (ι.nfields s c) m} {f : Fin (ι.nfields s c)} (hE : EnvWF E)
    (j : Block E Δ (a.block E)) (h : Projectible ι s c) (hw : (a.block E).ProjAllowed s c f a.levels)
    (hargs : IndArgsJudgment E Δ Γ a a) (hf : ∀ i, Judgment E Δ Γ (fs i) (fs i) (a.fieldType E s c fs i))
    (ht : E[Γ] ⊢ a.projType E s c (a.ctor s c fs) f : .sort ((a.block E).types.fieldLevel s c f){a.levels})
    (hl : E[Γ] ⊢ .proj f.val (a.ctor s c fs) : a.projType E s c (a.ctor s c fs) f)
    (hr : Judgment E Δ Γ (fs f) (fs f) (a.projType E s c (a.ctor s c fs) f)) :
    Judgment E Δ Γ (.proj f.val (a.ctor s c fs)) (fs f) (a.projType E s c (a.ctor s c fs) f) := by
  apply ofRight (.projCtor h hw hargs.eq.params (fun i => (hf i).eq) ht hl hr.eq) hr
  intro σ ρ w
  rw [eval_proj, projectionValue]
  by_cases hl : (a.block E).level{a.levels}.rel
  · rw [IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue,
      ite_eq_left (show ((a.subst σ).block E).level{(a.subst σ).levels}.rel from hl), components_withFields_ctor, field_ctor]
  have hz := not_rel hl
  have hq := Judgment.fieldType hE j hargs w.source f fun g _ => hf g
  rw [InductiveWF.fieldLevel_zero (hE.entryWF _).block hw hz] at hq
  rw [(hf f).empty hq w]
  have he := (Judgment.ctor hE j hargs hf).ind_empty hz w
  simpa [projectionValue, he] using projectionValue_bot (ζ := ζ) (ℓ := ℓ) (n := n) f.val

theorem Judgment.etaStruct {maj : Expr ζ ℓ m} {is : Subst ζ ℓ (ι.nindices s) m} (hE : EnvWF E)
    (j : Block E Δ (a.block E)) (h : IsStructure ι s c) (hargs : IndArgsJudgment E Δ Γ a a)
    (hm : Judgment E Δ Γ maj maj (a.ind s is)) (hr : E[Γ] ⊢ a.rebuild s c maj : a.ind s is) :
    Judgment E Δ Γ (a.rebuild s c maj) maj (a.ind s is) := by
  apply Judgment.ofRight (Defeq.etaStruct h hargs.eq.params hm.eq hr) hm
  intro σ ρ w
  by_cases hl : (a.block E).level{a.levels}.rel
  · rw [← h.indices_eq is] at hm
    have hx := hm.fixed w
    have ⟨he, _⟩ := projection_arguments hE j hargs h.toProjectible w hm.eq hl hx
    have hnη : ¬ (Projectible ι s c ∧ ¬IsStructure ι s c) := fun hh => hh.2 h
    have hy : (unpack (eval E Δ maj σ ρ)).components = eval E Δ maj σ ρ := by
      rw [IndArgs.ind, eval_eq E Δ (.ind ..), evaluate, project_record h.toProjectible
        (show ((a.subst σ).block E).level{(a.subst σ).levels}.rel from hl), withFields, ite_eq_right hnη] at hx
      have hy := congrArg (fun v => (unpack v).components) hx
      rw [unpack_pack] at hy
      exact hy.symm.trans hx
    rw [IndArgs.rebuild, IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue,
      ite_eq_left (show ((a.subst σ).block E).level{(a.subst σ).levels}.rel from hl), withFields, ite_eq_right hnη]
    refine Eq.trans ?_ (he.trans hy)
    simp only [IndArgs.projType_subst]
    rfl
  · rw [hm.ind_empty (not_rel hl) w, IndArgs.rebuild, IndArgs.ctor, eval_eq E Δ (.ctor ..), evaluate, constructorValue,
      ite_eq_right (show ¬ ((a.subst σ).block E).level{(a.subst σ).levels}.rel from hl)]

end Metalean
