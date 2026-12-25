/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.Order.Eventually
public import Metalean.Typing.Inductive.Rule

import Metalean.Syntax.Inductive.Naturality

public section

/-! The block rule in a larger environment and over another judgement. The filter covers judgements that depend
on a bound: a block that satisfies the rule over `J₁` satisfies it over `J₂ k` for almost every `k`. -/

namespace Metalean

open Filter

variable {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂} {ℓ ℓ' n m : Nat} {ι : IndSig}

section

variable (pre : Sigs.Prefix ζ₁ ζ₂) {G : GSig} (S : Group ζ₁ ℓ n G)

theorem Group.fams_map : S.fams.map pre = (S.map pre).fams := by
  simp [fams]
  rfl

theorem Group.tele_map (s : Fin G.nsorts) (c : Fin (G.nctors s)) (count : Nat) (h : count ≤ G.nfields s c) :
    (S.tele s c count h).map pre = (S.map pre).tele s c count h := by
  simp [tele]
  rfl

theorem Group.inst_map (ls : Param ℓ → Level ℓ') (σ : Subst ζ₁ ℓ' n m) :
    (S.inst ls σ).map pre = (S.map pre).inst ls (σ.map pre) := by
  simp [inst, map]
  funext s c
  congr 1
  funext i
  exact Expr.map_instL ..

def Role.map {n : Nat} : Role ζ₁ ι n → Role ζ₂ ι n
  | .param v => .param v
  | .type k => .type k
  | .field φ => .field (φ.map pre)

def Roles.map (R : Roles ζ₁ ι n) : Roles ζ₂ ι n := fun v => (R v).map pre

theorem Role.map_subst (r : Role ζ₁ ι n) (σ : Subst ζ₁ ι.nlevels n m) :
    (r.subst σ).map pre = (r.map pre).subst (σ.map pre) := by
  cases r <;> simp [map, subst]

theorem Role.map_plain {r : Role ζ₁ ι n} (h : r.Plain) : (r.map pre).Plain := by
  match r with
  | .param _ | .field .const => trivial

theorem Role.map_fixed {r : Role ζ₁ ι n} (h : r.Fixed) : (r.map pre).Fixed := by
  match r with
  | .param _ | .field _ => trivial

variable (R : Roles ζ₁ ι n)

theorem Roles.map_bind (g : ι.Grp) : (R.bind g).map pre = (R.map pre).bind g := by
  funext v
  cases v using Fin.addCases with
  | left v => simp [bind, map, Role.map_subst]
  | right s =>
    simp [bind, map]
    rfl

theorem Roles.map_snoc : R.snoc.map pre = (R.map pre).snoc := by
  funext v
  cases v using Fin.lastCases with
  | last =>
    simp [snoc, map]
    rfl
  | cast v => simp [snoc, map, Role.map_subst]

theorem Roles.map_fields (count : Nat) (φ : (f : Fin count) → Form ζ₁ ι.nlevels ι.ar (n + f.val)) :
    (R.fields count φ).map pre = (R.map pre).fields count fun f => (φ f).map pre := by
  funext v
  cases v using Fin.addCases with
  | left v => simp [fields, map, Role.map_subst]
  | right f =>
    simp [fields, map, Role.map]
    rfl

end

namespace Inductive

variable (I : Inductive ζ₁ ι) (p : E₁.Prefix E₂)

theorem ctx_map (pre : Sigs.Prefix ζ₁ ζ₂) : I.ctx.map pre = (I.map pre).ctx := by
  simp [ctx, Group.fams_map]
  rfl

theorem ambCtx_map (pre : Sigs.Prefix ζ₁ ζ₂) (g : ι.Grp) : (I.ambCtx g).map pre = (I.map pre).ambCtx g := by
  cases g with
  | none => rfl
  | some g => exact I.ctx_map pre

theorem ambRoles_map (pre : Sigs.Prefix ζ₁ ζ₂) (g : ι.Grp) :
    (ambRoles g : Roles ζ₁ ι _).map pre = ambRoles g := by
  cases g with
  | none => rfl
  | some g => exact Roles.map_bind pre _ none

theorem group_map (g : ι.Grp) : (I.group E₁ g).map p.sigs = (I.map p.sigs).group E₂ g := by
  cases g with
  | none => rfl
  | some g =>
    simp only [group, Group.inst_map]
    have h := (I.inst g).block_map p
    exact (congrArg (fun J : Inductive ζ₂ _ => J.types.inst (I.inst g).levels ((I.inst g).params.map p.sigs)) h).symm

theorem groupForm_map (pre : Sigs.Prefix ζ₁ ζ₂) (g : ι.Grp) (s c f) :
    (I.groupForm g s c f).map pre = (I.map pre).groupForm g s c f := by
  simp only [groupForm, Form.map_subst, Subst.map_append]
  rfl

theorem classIndexType_map (σ : Subst ζ₁ ι.nlevels (ι.nparams + ι.nsorts) n) (k : ι.Cls)
    (is : Subst ζ₁ ι.nlevels (ι.ar k) n) (i : Fin (ι.ar k)) :
    (I.classIndexType E₁ σ k is i).map p.sigs =
      (I.map p.sigs).classIndexType E₂ (σ.map p.sigs) k (is.map p.sigs) i := by
  simp only [classIndexType, Expr.map_subst, Subst.map_append, ← I.group_map p]
  congr 1
  exact Ctx.map_proj ..

theorem former_map (k : ι.Cls) : (I.former E₁ k).map p.sigs = (I.map p.sigs).former E₂ k := by
  obtain ⟨g, s⟩ := k
  cases g with
  | none => rfl
  | some g => exact (I.inst g).former_map p s

theorem close_map (R : Roles ζ₁ ι n) :
    (I.close E₁ R).map p.sigs = (I.map p.sigs).close E₂ (R.map p.sigs) := by
  funext v
  simp only [close, Roles.map, Subst.map]
  cases R v with
  | param v => rfl
  | type k => exact I.former_map p k
  | field φ => rfl

theorem Restrict.map (pre : Sigs.Prefix ζ₁ ζ₂) {Γ : Ctx ζ₁ ι.nlevels 0 n} {R : Roles ζ₁ ι n}
    {Γ₀ : Ctx ζ₁ ι.nlevels 0 m} {R₀ : Roles ζ₁ ι m} {ρ : Ren m n} (h : Restrict Γ R Γ₀ R₀ ρ) :
    Restrict (Γ.map pre) (R.map pre) (Γ₀.map pre) (R₀.map pre) ρ where
  types v := by simp [h.types v]
  roles v := by
    have h := h.roles v
    simp only [Roles.map]
    cases hv : R₀ v with
    | param w =>
      rw [hv] at h
      simp only [Role.map]
      rw [h]
    | type k =>
      rw [hv] at h
      simp only [Role.map]
      rw [h]
    | field φ =>
      rw [hv] at h
      exact h

end Inductive

section

variable {κ : Type _} {F : Filter κ} {J₁ : TypingRel ζ₁ ι.nlevels} {J₂ : κ → TypingRel ζ₂ ι.nlevels}
  (p : E₁.Prefix E₂)
  (hJ : ∀ {n : Nat} {Γ : Ctx ζ₁ ι.nlevels 0 n} {a b t : Expr ζ₁ ι.nlevels n}, J₁ Γ a b t →
    ∀ᶠ k in F, J₂ k (Γ.map p.sigs) (a.map p.sigs) (b.map p.sigs) (t.map p.sigs))
include hJ

theorem Inductive.FormEq.transport {I : Inductive ζ₁ ι} {Γ : Ctx ζ₁ ι.nlevels 0 n} {σ}
    {φ φ' : Form ζ₁ ι.nlevels ι.ar n} (h : I.FormEq E₁ J₁ Γ σ φ φ') :
    ∀ᶠ k in F, (I.map p.sigs).FormEq E₂ (J₂ k) (Γ.map p.sigs) (σ.map p.sigs) (φ.map p.sigs) (φ'.map p.sigs) := by
  induction h with
  | const => exact .of_forall fun _ => .const
  | pi ha _ ih =>
    filter_upwards [hJ ha, ih] with k h₁ h₂ using .pi h₁ (by simpa [Subst.comp, Subst.map, Function.comp_def] using! h₂)
  | recur h =>
    filter_upwards [eventually_all.mpr fun i => hJ (h i)] with k h using .recur fun i => by
      have h := h i
      rwa [I.classIndexType_map p] at h

theorem ArgsEq.transport {κ' : IndSig} {Γ : Ctx ζ₁ ι.nlevels 0 n} {a a' : IndArgs ζ₁ ι.nlevels n κ'}
    (h : ArgsEq J₁ E₁ Γ a a') :
    ∀ᶠ k in F, ArgsEq (J₂ k) E₂ (Γ.map p.sigs) (a.map p.sigs) (a'.map p.sigs) := by
  filter_upwards [eventually_all.mpr fun i => hJ (h.params i)] with k hp
  refine ⟨congrArg (Head.map p.sigs) h.head, h.levels, fun i => ?_⟩
  have h := hp i
  rw [Inductive.paramType_map, ← IndArgs.block_map] at h
  exact h

variable {I : Inductive ζ₁ ι}

namespace Inductive

private theorem groupPos_transport {Γ : Ctx ζ₁ ι.nlevels 0 n} {R : Roles ζ₁ ι n} {g : ι.Grp}
    {S : Group ζ₁ ι.nlevels n (ι.sigOf g).types} {σ : Subst ζ₁ ι.nlevels n (amb ι g)}
    (φ : ∀ s c (f : Fin ((ι.sigOf g).nfields s c)), Form ζ₁ ι.nlevels ι.ar (n + (ι.sigOf g).nsorts + f.val))
    (hp : ∀ s c f, ∀ᶠ k in F, (I.map p.sigs).Pos E₂ (J₂ k)
      ((Γ ++ S.fams ++ S.tele s c f.val f.isLt.le).map p.sigs)
      (((R.bind g).fields f.val fun j => φ s c (j.castLE f.isLt.le)).map p.sigs) ((S.type s c f).map p.sigs)
      (S.fieldLevel s c f) ((φ s c f).map p.sigs))
    (ht : ∀ s c i, ∃ e t, J₁ (Γ ++ S.fams ++ S.tele s c _ le_rfl) (S.target s c i) e t ∧
      e.Only fun v => ((R.bind g).fields _ (φ s c) v).Fixed)
    (hf : ∀ s c f, I.FormEq E₁ J₁ (I.ambCtx g ++ (I.group E₁ g).fams ++ (I.group E₁ g).tele s c f.val f.isLt.le)
      (embed ζ₁ ι g f.val)
      ((φ s c f).subst ((σ.liftN _).liftN _)) (I.groupForm g s c f)) :
    ∀ᶠ k in F, (I.map p.sigs).GroupPos E₂ (J₂ k) (Γ.map p.sigs) (R.map p.sigs) g (S.map p.sigs) (σ.map p.sigs) := by
  have ⟨e, ht⟩ := Classical.skolem.mp fun s => Classical.skolem.mp fun c => Classical.skolem.mp (ht s c)
  have ⟨t, ht⟩ := Classical.skolem.mp fun s => Classical.skolem.mp fun c => Classical.skolem.mp (ht s c)
  filter_upwards [eventually_all.mpr fun s => eventually_all.mpr fun c => eventually_all.mpr (hp s c),
    eventually_all.mpr fun s => eventually_all.mpr fun c => eventually_all.mpr fun i => hJ (ht s c i).1,
    eventually_all.mpr fun s => eventually_all.mpr fun c => eventually_all.mpr fun f =>
      (hf s c f).transport p hJ] with k hp ht₁ hf
  refine .mk (fun s c f => (φ s c f).map p.sigs) (fun s c f => ?_) (fun s c i => ?_) fun s c f => ?_
  · have h := hp s c f
    rw [Ctx.map_append, Ctx.map_append, Group.fams_map, Group.tele_map, Roles.map_fields, Roles.map_bind] at h
    exact h
  · have h := ht₁ s c i
    rw [Ctx.map_append, Ctx.map_append, Group.fams_map, Group.tele_map] at h
    refine ⟨_, _, h, ((ht s c i).2.map p.sigs).mono fun v hv => ?_⟩
    rw [← Roles.map_bind, ← Roles.map_fields]
    exact Role.map_fixed p.sigs hv
  · have h := hf s c f
    rw [Ctx.map_append, Ctx.map_append, Group.fams_map, Group.tele_map, group_map, ambCtx_map,
      groupForm_map, Form.map_subst, Subst.map_liftN, Subst.map_liftN] at h
    exact h

theorem Pos.transport {Γ : Ctx ζ₁ ι.nlevels 0 n} {R t u φ} (h : I.Pos E₁ J₁ Γ R t u φ) :
    ∀ᶠ k in F, (I.map p.sigs).Pos E₂ (J₂ k) (Γ.map p.sigs) (R.map p.sigs) (t.map p.sigs) u (φ.map p.sigs) := by
  induction h using Pos.rec
    (motive_2 := fun {_} Γ R g S σ _ => ∀ᶠ k in F, (I.map p.sigs).GroupPos E₂ (J₂ k) (Γ.map p.sigs)
      (R.map p.sigs) g (S.map p.sigs) (σ.map p.sigs)) with
  | const e h ho =>
    filter_upwards [hJ h] with k h
    exact .const _ h ((ho.map p.sigs).mono fun _ => Role.map_plain p.sigs)
  | pi A b v w h hA ho _ ih =>
    filter_upwards [hJ h, hJ hA, ih] with k h hA hb
    rw [Roles.map_snoc] at hb
    exact .pi _ _ v w h hA ((ho.map p.sigs).mono fun _ => Role.map_plain p.sigs) hb
  | type x c is h hx ho =>
    filter_upwards [hJ h] with k h
    refine .type x c _ (by simpa using! h) ?_ fun i => ((ho i).map p.sigs).mono fun _ => Role.map_fixed p.sigs
    simp only [Roles.map, hx]
    rfl
  | @nest n Γ R t m Γ₀ R₀ ρ g a s is h ha ho hr hσ hc _ ih =>
    filter_upwards [hJ h, ha.transport p hJ, eventually_all.mpr fun v => hJ (hσ v), hc.transport p hJ, ih]
      with k h ha hσ hc hg
    have hcl := I.close_map p R₀
    rw [IndArgs.ind_map, IndArgs.map_subst] at h
    rw [IndArgs.map_subst] at ha
    refine .nest ρ g (a.map p.sigs) s _ h ha (fun i => ((ho i).map p.sigs).mono fun _ => Role.map_fixed p.sigs)
      (hr.map p.sigs) (fun v => ?_) ?_ ?_
    · have h := hσ v
      rw [ctx_map, Expr.map_subst, hcl, ← Ctx.get_map] at h
      rw [← hcl]
      rw [← hcl] at h
      exact h
    · rw [ctx_map, IndArgs.map_subst, hcl] at hc
      exact hc
    · rw [Group.inst_map, hcl] at hg
      rw [IndArgs.block_map]
      exact hg
  | mk φ _ ht hf ihp => exact groupPos_transport p hJ φ ihp ht hf

theorem GroupPos.transport {Γ : Ctx ζ₁ ι.nlevels 0 n} {R g S σ} (h : I.GroupPos E₁ J₁ Γ R g S σ) :
    ∀ᶠ k in F, (I.map p.sigs).GroupPos E₂ (J₂ k) (Γ.map p.sigs) (R.map p.sigs) g (S.map p.sigs) (σ.map p.sigs) :=
  have .mk φ hp ht hf := h
  groupPos_transport p hJ φ (fun s c f => (hp s c f).transport p hJ) ht hf

end Inductive

theorem TypedTele.transport {Γ : Ctx ζ₁ ι.nlevels 0 n} {Δ : Ctx ζ₁ ι.nlevels n m} (h : TypedTele J₁ Γ Δ) :
    ∀ᶠ k in F, TypedTele (J₂ k) (Γ.map p.sigs) (Δ.map p.sigs) := by
  induction h with
  | nil => exact .of_forall fun _ => .nil
  | snoc _ ht ih =>
    have ⟨u, ht⟩ := ht
    filter_upwards [ih, hJ ht] with k h₁ h₂
    exact .snoc h₁ ⟨u, by simpa using h₂⟩

theorem BlockWF.transport (h : BlockWF J₁ E₁ I) : ∀ᶠ k in F, BlockWF (J₂ k) E₂ (I.map p.sigs) := by
  filter_upwards [h.params.transport p hJ, eventually_all.mpr fun s => (h.indices s).transport p hJ,
    eventually_all.mpr fun s => eventually_all.mpr fun c => eventually_all.mpr fun f => hJ (h.fields s c f),
    eventually_all.mpr fun s => eventually_all.mpr fun c => eventually_all.mpr fun i => hJ (h.targets s c i),
    eventually_all.mpr fun g => (h.insts g).transport p hJ,
    eventually_all.mpr fun g => (h.positive g).transport p hJ] with k hp hi hf ht hn hg
  refine ⟨hp, hi, fun s c f => ?_, h.levelOK, fun s c i => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun s hs => ?_⟩
  · have h := hf s c f
    rw [Ctx.map_append, Inductive.ctx_map, Group.tele_map] at h
    exact h
  · have h := ht s c i
    rw [Ctx.map_append, Inductive.ctx_map, Group.tele_map, Expr.map_subst, Subst.map_append, Ctx.map_proj] at h
    exact h
  · have h := hn g
    rw [Inductive.ctx_map] at h
    exact h
  · refine Eq.trans ?_ (h.levels g)
    exact congrArg (fun J : Inductive ζ₂ _ => J.level{(I.inst g).levels}) ((I.inst g).block_map p)
  · have h := hg g
    rw [Inductive.ambCtx_map, Inductive.ambRoles_map, Inductive.group_map] at h
    exact h
  · have ⟨h₁, h₂, h₃⟩ := h.eta s hs
    refine ⟨h₁, h₂, fun c f => ⟨?_, (h₃ c f).2⟩⟩
    exact congrArg (Form.map p.sigs) (h₃ c f).1

end

end Metalean
