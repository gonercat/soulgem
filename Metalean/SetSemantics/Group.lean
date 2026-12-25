/-
Copyright (c) 2026 The soulgem authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Metalean.SetSemantics.Realization
public import Metalean.SetTheory.ZFC.Sort
public import Metalean.Syntax.Inductive.Basic

@[expose] public section

/-! The meaning of a group of mutual types as functions of the values of the types. -/

universe u

namespace Metalean

variable [Universes.{u}]

namespace ZFSet

theorem mem_sort_of_subset {l : Nat} {A B : ZFSet.{u}} (hA : A ∈ S_ l) (h : B ⊆ A) : B ∈ S_ l := by
  cases l with
  | zero => exact mem_powerset.mpr fun _ hx => mem_powerset.mp hA (h hx)
  | succ l => exact mem_type_of_subset hA h

end ZFSet

open ZFSet

variable {G : GSig}

abbrev Slots.pre {n : Nat} (δ : Slots.{u} n) (f : Fin n) : Slots.{u} f.val :=
  fun j => δ (j.castLE f.isLt.le)

structure SemGroup (G : GSig) where
  dom (s : Fin G.nsorts) : Domains.{u} (G.nindices s)
  level : Nat
  type (V : Slots.{u} G.nsorts) (s : Fin G.nsorts) (c : Fin (G.nctors s)) (f : Fin (G.nfields s c))
    (δ : Slots.{u} f.val) : ZFSet.{u}
  target (V : Slots.{u} G.nsorts) (s : Fin G.nsorts) (c : Fin (G.nctors s)) (δ : Slots.{u} (G.nfields s c)) :
    Slots.{u} (G.nindices s)

namespace SemGroup

variable (T : SemGroup.{u} G)

noncomputable def con (s : Fin G.nsorts) (c : Fin (G.nctors s)) (δ : Slots.{u} (G.nfields s c)) : ZFSet.{u} :=
  propVal T.level (entryValue s c δ)

def Fams (V : Slots.{u} G.nsorts) : Prop := ∀ s, V s ∈ (T.dom s).fold Aczel.pi fun _ => S_ T.level

def Fields (V : Slots.{u} G.nsorts) (s : Fin G.nsorts) (c : Fin (G.nctors s)) (δ : Slots.{u} (G.nfields s c)) :
    Prop :=
  ∀ f, δ f ∈ T.type V s c f (δ.pre f)

abbrev Pred (G : GSig) := (s : Fin G.nsorts) → Slots.{u} (G.nindices s) → ZFSet.{u} → Prop

noncomputable def sub (V : Slots.{u} G.nsorts) (P : Pred.{u} G) : Slots.{u} G.nsorts :=
  fun s => (T.dom s).fold Aczel.lam fun xs => (Aczel.apps (V s) xs).sep (P s xs)

/-- `V` are the least types closed under the constructors. -/
structure IsLfp (V : Slots.{u} G.nsorts) : Prop where
  fams : T.Fams V
  intro : ∀ {s c δ}, T.Fields V s c δ → T.con s c δ ∈ Aczel.apps (V s) (T.target V s c δ)
  induct : ∀ P : Pred.{u} G,
    (∀ s c δ, T.Fields (T.sub V P) s c δ → P s (T.target (T.sub V P) s c δ) (T.con s c δ)) →
    ∀ s xs, ∀ v ∈ Aczel.apps (V s) xs, P s xs v
  cases : ∀ {s xs v}, v ∈ Aczel.apps (V s) xs → ∃ c δ, T.Fields V s c δ ∧ T.target V s c δ = xs ∧ v = T.con s c δ

variable {T} {V V' : Slots.{u} G.nsorts} {P : Pred.{u} G} {s : Fin G.nsorts} {xs : Slots.{u} (G.nindices s)}
  {v : ZFSet.{u}}

theorem Fams.lam_apps (h : T.Fams V) (s) : (T.dom s).fold Aczel.lam (Aczel.apps (V s)) = V s :=
  Domains.lam_apps (h s)

theorem Fams.fits (h : T.Fams V) (hv : v ∈ Aczel.apps (V s) xs) : (T.dom s).Fits xs := by
  rw [← h.lam_apps s] at hv
  exact (Domains.mem_apps_lam.mp hv).1

theorem Fams.mem_sort (h : T.Fams V) (hx : (T.dom s).Fits xs) : Aczel.apps (V s) xs ∈ S_ T.level :=
  Domains.apps_mem (h s) hx

theorem mem_sub : v ∈ Aczel.apps (T.sub V P s) xs ↔
    (T.dom s).Fits xs ∧ v ∈ Aczel.apps (V s) xs ∧ P s xs v := by
  rw [sub, Domains.mem_apps_lam, mem_sep]

theorem Fams.sub (h : T.Fams V) : T.Fams (T.sub V P) :=
  fun _ => Domains.lam_mem_pi fun _ hx => mem_sort_of_subset (h.mem_sort hx) fun _ hv => (mem_sep.mp hv).1

theorem con_mem {W A : ZFSet.{u}} (hW : Closed A W) {c : Fin (G.nctors s)} {δ : Slots.{u} (G.nfields s c)}
    (h : ∀ f, δ f ∈ W) : T.con s c δ ∈ W := by
  unfold con
  cases T.level with
  | zero => simpa using hW.empty
  | succ _ =>
    simp only [propVal_succ, entryValue]
    exact hW.pair (hW.pair (hW.numeral _) (hW.numeral _)) (hW.encode h)

theorem con_inj (hl : T.level ≠ 0) {c c' : Fin (G.nctors s)} {δ : Slots.{u} (G.nfields s c)}
    {δ' : Slots.{u} (G.nfields s c')} (h : T.con s c δ = T.con s c' δ') :
    (⟨c, δ⟩ : (c : _) × Slots.{u} (G.nfields s c)) = ⟨c', δ'⟩ := by
  simp only [con, propVal_of_ne_zero hl, entryValue] at h
  have ⟨ht, hv⟩ := pair_inj.mp h
  obtain rfl := Fin.ext (numeral_injective (pair_inj.mp ht).2)
  rw [encode_injective hv]

def Step (T T' : SemGroup.{u} G) (V V' : Slots.{u} G.nsorts) : Prop :=
  ∀ s c δ, T.Fields V s c δ → T'.Fields V' s c δ ∧ T.target V s c δ = T'.target V' s c δ

abbrev Sub (V V' : Slots.{u} G.nsorts) : Prop :=
  ∀ s (xs : Slots.{u} (G.nindices s)), Aczel.apps (V s) xs ⊆ Aczel.apps (V' s) xs

theorem IsLfp.le {T' : SemGroup.{u} G} (h : T.IsLfp V) (h' : T'.IsLfp V') (hl : T.level = T'.level)
    (hs : ∀ W, T.Fams W → Sub W V' → Step T T' W V') : Sub V V' := by
  intro s xs v hv
  refine h.induct (fun s xs v => v ∈ Aczel.apps (V' s) xs) (fun s c δ hδ => ?_) s xs v hv
  have ⟨h₁, h₂⟩ := hs _ h.fams.sub (fun s xs v hv => (mem_sub.mp hv).2.2) s c δ hδ
  rw [h₂, con, hl]
  exact h'.intro h₁

def StepIn (T : SemGroup.{u} G) (W : ZFSet.{u}) : Prop :=
  ∀ V, T.Fams V → (∀ s (xs : Slots.{u} (G.nindices s)), Aczel.apps (V s) xs ⊆ W) →
    ∀ s c δ, T.Fields V s c δ → ∀ f, δ f ∈ W

theorem IsLfp.bounded {W A : ZFSet.{u}} (h : T.IsLfp V) (hW : Closed A W) (hs : T.StepIn W) (s)
    (xs : Slots.{u} (G.nindices s)) : Aczel.apps (V s) xs ⊆ W := by
  intro v hv
  refine h.induct (fun _ _ v => v ∈ W) (fun s c δ hδ => ?_) s xs v hv
  exact con_mem hW (hs _ h.fams.sub (fun s xs v hv => (mem_sub.mp hv).2.2) s c δ hδ)

variable (T) in
def TargetsFit : Prop := ∀ V s c δ, T.Fams V → T.Fields V s c δ → (T.dom s).Fits (T.target V s c δ)

variable (T) in
def ClosedFam (V : Slots.{u} G.nsorts) : Prop :=
  ∀ s c δ, T.Fields V s c δ → T.con s c δ ∈ Aczel.apps (V s) (T.target V s c δ)

variable (T) in
noncomputable def full (W : ZFSet.{u}) : Slots.{u} G.nsorts := fun s => (T.dom s).fold Aczel.lam fun _ => W

theorem mem_full {W : ZFSet.{u}} : v ∈ Aczel.apps (T.full W s) xs ↔ (T.dom s).Fits xs ∧ v ∈ W :=
  Domains.mem_apps_lam

theorem fams_full {W : ZFSet.{u}} (hW : W ∈ S_ T.level) : T.Fams (T.full W) :=
  fun _ => Domains.lam_mem_pi fun _ _ => hW

theorem exists_lfp (hfit : T.TargetsFit) (hstep : ∀ V V', T.Fams V → T.Fams V' → Sub V V' → Step T T V V')
    {W : ZFSet.{u}} (hW : W ∈ S_ T.level) (hc : T.ClosedFam (T.full W)) : ∃ V, T.IsLfp V := by
  let P : Pred.{u} G := fun s xs v => ∀ Z, T.Fams Z → T.ClosedFam Z → v ∈ Aczel.apps (Z s) xs
  let V := T.sub (T.full W) P
  have hF := fams_full hW
  have hV : T.Fams V := hF.sub
  have hVZ (Z) (hZ : T.Fams Z) (hcZ : T.ClosedFam Z) : Sub V Z :=
    fun s xs v hv => (mem_sub.mp hv).2.2 Z hZ hcZ
  have hcV : T.ClosedFam V := by
    intro s c δ hδ
    have hz (Z) (hZ : T.Fams Z) (hcZ : T.ClosedFam Z) : T.con s c δ ∈ Aczel.apps (Z s) (T.target V s c δ) := by
      have ⟨h₁, h₂⟩ := hstep V Z hV hZ (hVZ Z hZ hcZ) s c δ hδ
      exact h₂ ▸ hcZ s c δ h₁
    exact mem_sub.mpr ⟨hfit _ s c δ hV hδ, hz _ hF hc, hz⟩
  have hind (P' : Pred.{u} G) (hP' : ∀ s c δ, T.Fields (T.sub V P') s c δ →
      P' s (T.target (T.sub V P') s c δ) (T.con s c δ)) s xs v (hv : v ∈ Aczel.apps (V s) xs) : P' s xs v := by
    have hsub : T.Fams (T.sub V P') := hV.sub
    refine (mem_sub.mp (hVZ (T.sub V P') hsub (fun s c δ hδ => ?_) s xs hv)).2.2
    refine mem_sub.mpr ⟨hfit _ s c δ hsub hδ, ?_, hP' s c δ hδ⟩
    have ⟨h₁, h₂⟩ := hstep _ V hsub hV (fun s xs v hv => (mem_sub.mp hv).2.1) s c δ hδ
    exact h₂ ▸ hcV s c δ h₁
  refine ⟨V, hV, fun h => hcV _ _ _ h, hind, fun {s xs v} hv => ?_⟩
  refine hind (fun s xs v => ∃ c δ, T.Fields V s c δ ∧ T.target V s c δ = xs ∧ v = T.con s c δ)
    (fun s c δ hδ => ?_) s xs v hv
  have ⟨h₁, h₂⟩ := hstep _ V hV.sub hV (fun s xs v hv => (mem_sub.mp hv).2.1) s c δ hδ
  exact ⟨c, δ, h₁, h₂.symm, rfl⟩

end SemGroup

namespace Group

variable {ζ ζ₁ ζ₂ : Sigs} {ℓ ℓ' n m k : Nat} {ε : SemEnv.{u} ζ ℓ} {ν : Param ℓ → Nat}

noncomputable def sem (ε : SemEnv.{u} ζ ℓ) (ν : Param ℓ → Nat) (S : Group ζ ℓ n G) (θ : Slots.{u} n) :
    SemGroup.{u} G where
  dom s := Ctx.doms ε ν (S.indices s) θ
  level := S.level.eval ν
  type V s c f δ := ε[ν; Fin.append (Fin.append θ V) δ]⟦S.type s c f⟧
  target V s c δ i := ε[ν; Fin.append (Fin.append θ V) δ]⟦S.target s c i⟧

theorem sem_map {ε₁ : SemEnv.{u} ζ₁ ℓ} {ε₂ : SemEnv.{u} ζ₂ ℓ} (pre : Sigs.Prefix ζ₁ ζ₂)
    (hm : SemEnv.Agrees pre ε₁ ε₂) (S : Group ζ₁ ℓ n G) (θ : Slots.{u} n) :
    (S.map pre).sem ε₂ ν θ = S.sem ε₁ ν θ := by
  simp [sem, map, Ctx.doms_map pre hm, Expr.denote_map pre hm]

theorem sem_inst {ε : SemEnv.{u} ζ ℓ'} {ν : Param ℓ' → Nat} (S : Group ζ ℓ m G) (us : Param ℓ → Level ℓ')
    (σ : Subst ζ ℓ' m n) (θ : Slots.{u} n) :
    (S.inst us σ).sem ε ν θ = S.sem (ε.instL us) (Level.eval ν ∘ us) (ε[ν; θ]⟦σ ·⟧) := by
  have h (V : Slots.{u} G.nsorts) {k : Nat} (δ : Slots.{u} k) :
      (ε[ν; Fin.append (Fin.append θ V) δ]⟦(σ.liftN G.nsorts).liftN k ·⟧) =
        Fin.append (Fin.append (ε[ν; θ]⟦σ ·⟧) V) δ := by
    rw [Expr.denote_substLiftN]
    simp only [Fin.append_left, Fin.append_right]
    rw [Expr.denote_substLiftN]
    simp only [Fin.append_left, Fin.append_right]
  simp only [sem, inst, Ctx.doms_substN, Ctx.doms_instL, Level.eval_inst, Subst.comp, Expr.denote_subst, h]
  congr 1
  · funext V s c f δ
    rw [Expr.denote_instL]
  · funext V s c δ i
    exact Expr.denote_instL ..

variable {S : Group ζ ℓ n G} {θ : Slots.{u} n} {V : Slots.{u} G.nsorts} {Γ : Ctx ζ ℓ 0 n}

theorem ctx_fams : ε[ν] ⊨ Fin.append θ V : (Γ ++ S.fams) ↔ ε[ν] ⊨ θ : Γ ∧ (S.sem ε ν θ).Fams V := by
  rw [semCtx_append]
  refine and_congr_right fun _ => forall_congr' fun s => ?_
  simp only [Ctx.doms, fams, Ctx.ofTypes, Ctx.proj_ofEntries, Expr.denote_wkN, Fin.append_left]
  rw [Ctx.denote_pi]
  rfl

variable {s : Fin G.nsorts} {c : Fin (G.nctors s)}

theorem ctx_tele {count : Nat} (h : count ≤ G.nfields s c) {δ : Slots.{u} (G.nfields s c)}
    (hθ : ε[ν] ⊨ θ : Γ) (hV : (S.sem ε ν θ).Fams V)
    (hδ : ∀ f : Fin (G.nfields s c), f.val < count → δ f ∈ (S.sem ε ν θ).type V s c f (δ.pre f)) :
    ε[ν] ⊨ Fin.append (Fin.append θ V) (fun j : Fin count => δ (j.castLE h)) :
      (Γ ++ S.fams ++ S.tele s c count h) := by
  refine semCtx_append.mpr ⟨ctx_fams.mpr ⟨hθ, hV⟩, fun j => ?_⟩
  simp only [Ctx.doms, tele, Ctx.proj_ofEntries]
  exact hδ (j.castLE h) j.isLt

theorem ctx_fields {δ : Slots.{u} (G.nfields s c)} (hθ : ε[ν] ⊨ θ : Γ) (hV : (S.sem ε ν θ).Fams V)
    (hδ : (S.sem ε ν θ).Fields V s c δ) :
    ε[ν] ⊨ Fin.append (Fin.append θ V) δ : (Γ ++ S.fams ++ S.tele s c _ le_rfl) :=
  ctx_tele le_rfl hθ hV fun f _ => hδ f

end Group

end Metalean
