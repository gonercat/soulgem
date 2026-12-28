module

public import Soulgem.Rules.Truth.NestFam
public import Soulgem.Rules.Truth.FieldSem

/-! A new block means what its rules say. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules LeanRules.Term
open Lean (Name)
open Model

universe u

/-- What is used of a block of `E` when it is the container of a nested family. -/
def Declared [Bd] (E : Env) (B : Block) : Prop :=
  (∃ E₁ E₀ O, E = E₁ ++ .induct B :: E₀ ∧ Frame E₀ B O) ∧ Within B.level (Bd.H (blockKey B) + 1)

theorem Declared.own [Bd] {E : Env} {B : Block} (h : Declared E B) : ∀ g ∈ B.own, g.outer = none :=
  let ⟨⟨_, _, _, _, h⟩, _⟩ := h; h.own

theorem Declared.cons [Bd] {E : Env} {B : Block} (h : Declared E B) (d : Decl) : Declared (d :: E) B :=
  let ⟨⟨E₁, E₀, O, e, h⟩, h'⟩ := h; ⟨⟨d :: E₁, E₀, O, by rw [e]; rfl, h⟩, h'⟩

theorem NestedAt.unique {E : Env} {B : Block} (hn : (envNames (.induct B :: E)).Nodup) {j : Nat} {f f' : Family} {ls ls' : List Level} {Ds Ds' : List Term}
    {B₀ B₀' : Block} {g g' : Family} (h : NestedAt E B j f ls Ds B₀ g) (h' : NestedAt E B j f' ls' Ds' B₀' g') :
    f = f' ∧ ls = ls' ∧ Ds = Ds' ∧ B₀ = B₀' ∧ g = g' := by
  cases h.get.symm.trans h'.get
  cases h.outer.symm.trans h'.outer
  cases h.container hn h' (h.ok.inst.name.symm ▸ own_declNames h.ok.outer.2)
  exact ⟨rfl, rfl, rfl, rfl, own_unique (env_nodup' hn) h.ok.outer.1 h.ok.outer.2 h'.ok.outer.2 (h.ok.inst.name.symm.trans h'.ok.inst.name)⟩

section
variable [Bd] {t : Nat} {E : Env} {B : Block} {𝓘 : Itps.{u}} (hm : Models E 𝓘) {o : Bool} (hB : B.OK o E) (hn : (envNames (.induct B :: E)).Nodup)
  (hprev : ∀ B₀, .induct B₀ ∈ E → BlockAt 𝓘 B₀) (hnest : ∀ B₀, .induct B₀ ∈ E → Declared E B₀)
include hprev hnest hn

theorem cont (hC : BlockCosts Bd.H t E B) (hT : Models (Block.typesEnv E B) 𝓘) {j : Nat} {f : Family} {ls : List Level} {Ds : List Term} {B₀ : Block} {g : Family}
    (hN : NestedAt E B j f ls Ds B₀ g) (v : Nat → Nat) (hv : Room (Bd.H (blockKey B)) v) : Ev fun M => ∀ ρ : Nat → M.V, Sat (𝓘 M) v B.params.reverse ρ →
      Cont E B (𝓘 M) v ρ f ls Ds B₀ := by
  obtain ⟨hF, hd₀⟩ := hnest B₀ hN.ok.outer.1
  obtain ⟨hd, ht, B₁, hB₁, hm₁, hf⟩ := hC.nested j f hN.get hN.le ls Ds hN.outer
  cases decl_unique (env_nodup' hn) hB₁ hN.ok.outer.1 (let ⟨_, h, e⟩ := List.mem_map.1 hm₁; e ▸ own_declNames h) (hN.ok.inst.name.symm ▸ own_declNames hN.ok.outer.2)
  obtain ⟨_, hd₁⟩ := hd B₀ hN.ok.outer.1 (hN.ok.inst.name.symm ▸ List.mem_map_of_mem hN.ok.outer.2)
  exact ((nestedSem hT (hprev B₀ hN.ok.outer.1) (hC.level.mono (Nat.succ_le_succ hC.le)) hd₀ hd₁ ht (unique_types hn) hN.outer hN.ok hN.args v hv).and
    (hf.finite.elim fun _ h => (Ev.all_mem fun x hx => defEq_sound hT v hv (h.1 x hx)).mono fun _ hM => h.2 _ hM)).mono fun M hM ρ hρ => ⟨hF, hM.1 ρ hρ, hM.2⟩

include hB
theorem setup (hC : BlockCosts Bd.H t E B) (hT : Models (Block.typesEnv E B) 𝓘) (v : Nat → Nat) (hv : Room (Bd.H (blockKey B)) v) : Ev fun M => ∀ ρ : Nat → M.V, Sat (𝓘 M) v B.params.reverse ρ →
    BlockSem (𝓘 M) v B ρ → (∀ (j : Nat) (f : Family), B.own[j]? = some f → val (𝓘 M) v (f.at B f.name) ρ = famVal (𝓘 M) v B ρ j f) →
      Setup E B (𝓘 M) v ρ := by
  have hown := fun B₀ h => (hnest B₀ h).own
  have h1 : Ev fun M => ∀ (j : Nat) (f : Family), B.fams[j]? = some f → B.own.length ≤ j → ∀ ρ : Nat → M.V,
      Sat (𝓘 M) v B.params.reverse ρ → ∃ ls Ds B₀ g, NestedAt E B j f ls Ds B₀ g ∧ Cont E B (𝓘 M) v ρ f ls Ds B₀ := by
    refine .all_getElem? fun j f hf => ?_
    by_cases hj : B.own.length ≤ j
    · obtain ⟨ls, Ds, B₀, g, hN⟩ := nestedAt hB hn hown hj hf
      exact (cont hn hprev hnest hC hT hN v hv).mono fun M hM _ ρ hρ => ⟨ls, Ds, B₀, g, hN, hM ρ hρ⟩
    · exact .of_all fun _ h => absurd h hj
  refine h1.mono fun M hM ρ hρ hS hownv => ?_
  have hcont {j f ls Ds B₀ g} (hN : NestedAt E B j f ls Ds B₀ g) : Cont E B (𝓘 M) v ρ f ls Ds B₀ := by
    obtain ⟨_, _, _, _, hN', h⟩ := hM j f hN.get hN.le ρ hρ
    obtain ⟨_, rfl, rfl, rfl, rfl⟩ := hN.unique hn hN'
    exact h
  refine ⟨hB.older_true, hn, hown, hS, hρ, hownv, hcont, fun j a ha hj => ?_⟩
  · refine acyclic (V := fun t => val (𝓘 M) v t ρ) (atoms hB hn hown) (fun _ _ => val_apps) (fun i a hi ha h => ?_)
      (creation hB hn hown (HasIdx B (𝓘 M) v ρ)) hj ha
    obtain ⟨hle, f', hf', rfl, _⟩ := ha
    obtain ⟨_, hf'', xs, hx⟩ := hi
    cases hf'.symm.trans hf''
    obtain ⟨ls, Ds, B₀, g, hN⟩ := nestedAt hB hn hown hle hf'
    have h3 := aps_mem (hcont hN).real.type hx
    rw [show val (𝓘 M) v (f'.at B f'.name) ρ = empty from val_nf.symm.trans h, aps_empty] at h3
    exact (U_Ty hS.lvl_le h3).ne rfl

variable (hE : LocEnv.{u} E) (hI : ∀ M, BlockItp (𝓘 M) B) (hx : BlockCosts Bd.H t E B)
include hm hE hI hx

theorem blockAt : BlockAt 𝓘 B ∧ Models (Block.typesEnv E B) 𝓘 := by
  have hsem := blockSem hm hE hB hx.toBlockCost
  have hT := models_types hm hI hx.types hsem
  refine ⟨fun v hv => ?_, hT⟩
  refine ((hsem v (hv.mono hx.le)).and (setup hB hn hprev hnest hx hT v hv)).mono fun M hM ρ => ⟨(hM.1 ρ).1, fun ps hp => ?_⟩
  obtain ⟨hTy, hS⟩ := hM.1 ρ
  have hown {ps} (hp : TelSat (𝓘 M) v ρ B.params ps) (j : Nat) (f : Family) (hf' : B.own[j]? = some f) :
      val (𝓘 M) v (f.at B f.name) (ext ρ ps) = famVal (𝓘 M) v B (ext ρ ps) j f := by
    rw [Family.at, hB.own f (List.mem_of_getElem? hf')]
    show val _ _ (Term.apps _ _) _ = _
    rw [val_apps, val_vars0 hp.length.symm]
    exact (own_fam hI hTy hS hf').2 ps hp
  have hset {ps} (hp : TelSat (𝓘 M) v ρ B.params ps) : Setup E B (𝓘 M) v (ext ρ ps) :=
    hM.2 (ext ρ ps) (by simpa only [List.append_nil] using sat_nil.ext hTy hp) (hS ps hp) (hown hp)
  have hBS := hS ps hp
  refine ⟨hBS, at_ok (hset hp) fun {j k f c fs xs t} hrl hj => ?_⟩
  have hf' : B.own[j]? = some f := by
    have := hrl.1
    rw [Block.fams, List.getElem?_append_left hj] at this; exact this
  have hfm := List.mem_of_getElem? hf'
  have hfam {ps} (hp : TelSat (𝓘 M) v ρ B.params ps) := fun j f hf => fam_real (hset hp) (j := j) (f := f) hf
  have htop {ps} (hp : TelSat (𝓘 M) v ρ B.params ps) : ∀ fs, TelSat (𝓘 M) v (ext ρ ps) (B.types c) fs → Top (ctorVal v B k fs) := by
    intro fs hs
    obtain ⟨h1, h2⟩ := mk_rule (hS ps hp) hrl.1 hrl.2 ((types_sat (hfam hp)).1 hs)
    exact good_top (hS ps hp) (good_ind (hS ps hp)) hrl.1 h2 (ind_intro (hS ps hp) h1)
  rw [Family.at, hB.own f hfm]
  show aps (val _ _ (Term.apps _ _) _) _ = _
  rw [val_apps, val_vars0 hp.length.symm, val, (hI M).ctor f hfm k c hrl.2 v ρ,
    aps_lamT hTy (fun ps hp => lamT_top (types_ty (hS ps hp) (hfam hp) hrl.1 hrl.2) (htop hp)) hp,
    aps_lamT (types_ty hBS (hfam hp) hrl.1 hrl.2) (htop hp) ((types_sat (hfam hp)).2 hrl.3), hrl.5]
end
end OwnTheory
