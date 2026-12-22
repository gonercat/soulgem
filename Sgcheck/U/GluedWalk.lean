module

public import Sgcheck.U.GluedProp
public import Sgcheck.U.CoreOrdered
public import Sgcheck.U.EtaKind
public import Sgcheck.U.EtaT2
public import Soulgem.Model.BlockEtaM
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Staged derivations and a table of kinds -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Core

/-- An `Ordered` derivation from the core base whose rule steps carry `S` at their stage. -/
inductive OrdS (p : Spec.KProfile) (S : VEnv → VDefEq → Prop) : VEnv → Prop where
  | base : OrdS p S (Sgcheck.U.baseU p)
  | const {E E' : VEnv} {n : Name} {ci : VConstant} : OrdS p S E → ci.WF E → E.addConst n ci = some E' →
      OrdS p S E'
  | defeq {E : VEnv} {df : VDefEq} : OrdS p S E → df.WF E → S E df → OrdS p S (E.addDefEq df)

theorem baseU_eq (p : Spec.KProfile) : coreEnvOfK p CoreGroup.all = coreEnvK p := coreEnvOfK_all p

theorem coreEnvK_defeqs (p : Spec.KProfile) {df : VDefEq} (h : (coreEnvK p).defeqs df) : df ∈ coreDefeqs := by
  rcases p with ⟨_, _, _, _, _, _ | _, _⟩ <;> exact h

theorem OrdS.ordered {p : Spec.KProfile} {S : VEnv → VDefEq → Prop} {E : VEnv} (h : OrdS p S E) : E.Ordered := by
  induction h with
  | base => show (coreEnvOfK p CoreGroup.all).Ordered; rw [baseU_eq]; exact CoreOrd.coreEnvK_ordered p
  | const _ hci hadd ih => exact .const ih hci hadd
  | defeq _ hdf _ ih => exact .defeq ih hdf

theorem OrdS.base_le {p : Spec.KProfile} {S : VEnv → VDefEq → Prop} {E : VEnv} (h : OrdS p S E) :
    coreEnvOfK p CoreGroup.all ≤ E := by
  induction h with
  | base => exact .rfl
  | const _ _ hadd ih => exact ih.trans (addConst_le hadd)
  | defeq _ _ _ ih => exact ih.trans addDefEq_le

/-- A rule that needs no table entry: a core equation, or a delta row typed at its constant's declared type. -/
def BaseRule (E : VEnv) (df : VDefEq) : Prop :=
  df ∈ coreDefeqs ∨ ∃ c ci, DeltaRow df c ∧ E.constants c = some ci ∧ ci.type = df.type

structure Kind where
  names : List Name
  deps : List Name
  depEta : VEnv → Name → Prop
  rows : Base → RowKind
  mono : ∀ K, (rows K).Mono
  eta : VEnv → Name → Prop
  eta_names : ∀ env n, eta env n → n ∈ names
  rule : VEnv → VDefEq → Prop
  sound : ∀ {K : Base} {P : RowKind}, K.env.Ordered → OnCtx K.Γ (K.env.IsType K.U) → P.Mono →
    (∀ O c ls, c ∈ names ++ deps → P O c ls = rows K O c ls) → (∀ n ∈ names, K.etaT n ↔ eta K.env n) →
    (∀ n ∈ deps, K.etaT n ↔ depEta K.env n) → ∀ {E : VEnv} {df : VDefEq}, rule E df → E.Ordered → E.InjChain → Valid K (rowO K P) E → E ≤ K.env →
      df.WF E → K.env.defeqs df → DefeqSound K (rowO K P) df

/-- A rule of the walk at stage `E`: a base rule, or a rule of a tabled kind with its stage facts. -/
def RuleAt (tbl : List Kind) (E : VEnv) (df : VDefEq) : Prop := BaseRule E df ∨ ∃ k ∈ tbl, k.rule E df

structure TableOK (tbl : List Kind) (env : VEnv) : Prop where
  disj : ∀ k ∈ tbl, ∀ k' ∈ tbl, ∀ c ∈ k.names, c ∈ k'.names → k = k'
  core : ∀ k ∈ tbl, ∀ c ∈ k.names, c ∉ coreNames
  noDelta : ∀ k ∈ tbl, ∀ c ∈ k.names, ∀ df, env.defeqs df → ¬DeltaRow df c
  coreNoDelta : ∀ df, env.defeqs df → ∀ c, DeltaRow df c → c ∉ coreNames
  deltaUniq : ∀ df df' c, env.defeqs df → env.defeqs df' → DeltaRow df c → DeltaRow df' c → df' = df
  dep_owner : ∀ k ∈ tbl, ∀ c ∈ k.deps, ∃ k' ∈ tbl, c ∈ k'.names ∧ (∀ K O ls, k.rows K O c ls = k'.rows K O c ls) ∧
    ∀ env, k.depEta env c ↔ k'.eta env c

theorem TableOK.le {tbl : List Kind} {env E : VEnv} (h : TableOK tbl env) (hle : E ≤ env) : TableOK tbl E :=
  ⟨h.disj, h.core, fun k hk c hc df hd => h.noDelta k hk c hc df (hle.2 hd),
    fun df hd => h.coreNoDelta df (hle.2 hd),
    fun df df' c hd hd' => h.deltaUniq df df' c (hle.2 hd) (hle.2 hd'), h.dep_owner⟩

/-- The rows of a walk: the base rows, and each kind's rows at its names. -/
def tblRows (tbl : List Kind) (K : Base) : RowKind := fun O c ls τ =>
  baseRows K O c ls τ ∨ ∃ k ∈ tbl, c ∈ k.names ∧ k.rows K O c ls τ

theorem tblRows_mono (tbl : List Kind) (K : Base) : (tblRows tbl K).Mono :=
  fun O O' hO c ls τ h => h.imp (baseRows_mono K O O' hO c ls τ)
    fun ⟨k, hk, hc, h⟩ => ⟨k, hk, hc, k.mono K O O' hO c ls τ h⟩

/-- The model's base for a walk's environment: its η types are the kinds'. -/
def tblBase (tbl : List Kind) (env : VEnv) (U : Nat) (Γ : List VExpr) : Base :=
  ⟨env, U, Γ, fun n => ∃ k ∈ tbl, k.eta env n⟩

section Rows
variable {tbl : List Kind} {env : VEnv} {U : Nat} {Γ : List VExpr} (ht : TableOK tbl env)
include ht

theorem tblRows_core {c : Name} (hc : c ∈ coreNames) (O : Oracle) (ls : List VLevel) :
    tblRows tbl (tblBase tbl env U Γ) O c ls = baseRows (tblBase tbl env U Γ) O c ls := by
  funext τ
  exact propext (or_iff_left fun ⟨k, hk, hck, _⟩ => ht.core k hk c hck hc)

theorem tblRows_kind {k : Kind} (hk : k ∈ tbl) {c : Name} (hc : c ∈ k.names) (O : Oracle) (ls : List VLevel) :
    tblRows tbl (tblBase tbl env U Γ) O c ls = k.rows (tblBase tbl env U Γ) O c ls := by
  funext τ
  refine propext ⟨fun h => ?_, fun h => .inr ⟨k, hk, hc, h⟩⟩
  rcases h with h | ⟨k', hk', hc', h⟩
  · rw [baseRows_delta (ht.core k hk c hc)] at h
    obtain ⟨df, hd, hr, _⟩ := h
    exact (ht.noDelta k hk c hc df hd hr).elim
  · rwa [ht.disj k hk k' hk' c hc hc']

theorem tblRows_dep {k : Kind} (hk : k ∈ tbl) {c : Name} (hc : c ∈ k.names ++ k.deps) (O : Oracle)
    (ls : List VLevel) : tblRows tbl (tblBase tbl env U Γ) O c ls = k.rows (tblBase tbl env U Γ) O c ls := by
  rcases List.mem_append.1 hc with hc | hc
  · exact tblRows_kind ht hk hc O ls
  · obtain ⟨k', hk', hc', hrows, -⟩ := ht.dep_owner k hk c hc
    rw [tblRows_kind ht hk' hc' O ls]
    exact (hrows _ O ls).symm

theorem tblBase_eta {k : Kind} (hk : k ∈ tbl) {n : Name} (hn : n ∈ k.names) :
    (tblBase tbl env U Γ).etaT n ↔ k.eta env n :=
  ⟨fun ⟨k', hk', h⟩ => by rwa [ht.disj k hk k' hk' n hn (k'.eta_names env n h)], fun h => ⟨k, hk, h⟩⟩

theorem tblBase_depEta {k : Kind} (hk : k ∈ tbl) {n : Name} (hn : n ∈ k.deps) :
    (tblBase tbl env U Γ).etaT n ↔ k.depEta env n := by
  obtain ⟨k', hk', hc', -, hη⟩ := ht.dep_owner k hk n hn
  rw [tblBase_eta ht hk' hc', hη]

theorem tblRows_delta {c : Name} {df : VDefEq} (hd : env.defeqs df) (hr : DeltaRow df c) (O : Oracle) :
    tblRows tbl (tblBase tbl env U Γ) O c = deltaRows (tblBase tbl env U Γ) O c := by
  funext ls τ
  rw [← baseRows_delta (ht.coreNoDelta df hd c hr)]
  exact propext (or_iff_left fun ⟨k, hk, hck, _⟩ => ht.noDelta k hk c hck df hd hr)

theorem tblBase_quot : ¬(tblBase tbl env U Γ).etaT `Quot :=
  fun ⟨k, hk, h⟩ => ht.core k hk _ (k.eta_names env _ h) (by decide)

end Rows

theorem ruleAt_sound {p : Spec.KProfile} {tbl : List Kind} {env : VEnv} {U : Nat} {Γ : List VExpr} (henv : env.Ordered)
    (hΓ : OnCtx Γ (env.IsType U)) (ht : TableOK tbl env) (hb : coreEnvOfK p CoreGroup.all ≤ env) {E : VEnv} {df : VDefEq}
    (hr : RuleAt tbl E df) (hE : E.Ordered) (hI : E.InjChain)
    (hv : Valid (tblBase tbl env U Γ) (rowO (tblBase tbl env U Γ) (tblRows tbl (tblBase tbl env U Γ))) E) (hle : E ≤ env)
    (hwf : df.WF E) (hd : env.defeqs df) :
    DefeqSound (tblBase tbl env U Γ) (rowO (tblBase tbl env U Γ) (tblRows tbl (tblBase tbl env U Γ))) df := by
  intro E' h1 h2 h3 h4 ls hls hlen
  rcases hr with (h | ⟨c, ci, hrow, hc, hty⟩) | ⟨k, hk, h⟩
  · have hK : CoreEnv env :=
      (coreEnvK_coreEnv p).of_le (baseU_eq p ▸ hb) ht.coreNoDelta
    exact coreRule_sound (K := tblBase tbl env U Γ) henv hΓ hK (tblRows_mono _ _)
      (fun O c ls hc => tblRows_core ht hc O ls) (tblBase_quot ht) h hd h1 h2 h3 h4 hls hlen
  · exact deltaSound (K := tblBase tbl env U Γ) henv hΓ (tblRows_mono _ _) hrow hd (hle.1 hc) hty
      (tblRows_delta ht hd hrow) (fun df' hd' hr' => ht.deltaUniq df df' c hd hd' hrow hr') h1 h2 h3 h4 hls hlen
  · exact k.sound (K := tblBase tbl env U Γ) henv hΓ (tblRows_mono _ _)
      (fun O c ls hc => tblRows_dep ht hk hc O ls) (fun n hn => tblBase_eta ht hk hn) (fun n hn => tblBase_depEta ht hk hn) h hE hI hv hle hwf hd
      h1 h2 h3 h4 hls hlen

theorem valid_staged {p : Spec.KProfile} {tbl : List Kind} {env : VEnv} {U : Nat} {Γ : List VExpr}
    (henv : env.Ordered) (hΓ : OnCtx Γ (env.IsType U)) (ht : TableOK tbl env) (hb : coreEnvOfK p CoreGroup.all ≤ env)
    {E : VEnv} (h : OrdS p (fun E df => RuleAt tbl E df ∧ E.InjChain) E) (hle : E ≤ env) :
    Valid (tblBase tbl env U Γ) (rowO (tblBase tbl env U Γ) (tblRows tbl (tblBase tbl env U Γ))) E := by
  induction h with
  | base =>
    have hc : CoreEnv env :=
      (coreEnvK_coreEnv p).of_le (baseU_eq p ▸ hb) ht.coreNoDelta
    refine valid_rowO_le (K := tblBase tbl env U Γ) henv hΓ (tblRows_mono _ _)
      (OrdS.base (p := p) (S := fun _ _ => True)).ordered hle fun df hd => ?_
    exact coreRule_sound (K := tblBase tbl env U Γ) henv hΓ hc (tblRows_mono _ _)
      (fun O c ls hc => tblRows_core ht hc O ls) (tblBase_quot ht) (coreEnvK_defeqs p (baseU_eq p ▸ hd)) (hle.2 hd)
  | const hS hci hadd ih =>
    exact Valid.addConst_rowO (K := tblBase tbl env U Γ) henv hΓ (tblRows_mono _ _) hS.ordered
      (ih ((addConst_le hadd).trans hle)) hci hadd hle
  | defeq hS hwf hr ih =>
    have hle' := addDefEq_le.trans hle
    have hv := ih hle'
    exact hv.addDefEq hle fun hls hlen σ₁ σ₂ ρ τ =>
      ruleAt_sound henv hΓ ht hb hr.1 hS.ordered hr.2 hv hle' hwf (hle.2 addDefEq_self) hS.ordered hv hle' hwf
        hls hlen σ₁ σ₂ ρ τ

theorem injChain_strong {p : Spec.KProfile} {tbl : List Kind} {env : VEnv}
    (h : OrdS p (fun E df => RuleAt tbl E df ∧ E.InjChain) env)
    (ht : TableOK tbl env) : env.InjChain :=
  injChain_of_valid (fun n => ∃ k ∈ tbl, k.eta env n) h.ordered fun {U Γ} hΓ =>
    ⟨_, valid_staged (U := U) (Γ := Γ) h.ordered hΓ ht h.base_le h .rfl⟩

theorem OrdS.strong {p : Spec.KProfile} {tbl : List Kind} {env : VEnv} (h : OrdS p (RuleAt tbl) env)
    (ht : TableOK tbl env) : OrdS p (fun E df => RuleAt tbl E df ∧ E.InjChain) env := by
  suffices H : ∀ {E : VEnv}, OrdS p (RuleAt tbl) E → E ≤ env →
      OrdS p (fun E df => RuleAt tbl E df ∧ E.InjChain) E from H h .rfl
  intro E hE
  induction hE with
  | base => exact fun _ => .base
  | const _ hci hadd ih => exact fun hle => .const (ih ((addConst_le hadd).trans hle)) hci hadd
  | defeq _ hwf hr ih =>
    intro hle
    have h' := ih (addDefEq_le.trans hle)
    exact .defeq h' hwf ⟨hr, injChain_strong h' (ht.le (addDefEq_le.trans hle))⟩

theorem injChain_of_staged {p : Spec.KProfile} {tbl : List Kind} {env : VEnv} (h : OrdS p (RuleAt tbl) env)
    (ht : TableOK tbl env) :
    env.InjChain :=
  injChain_strong (h.strong ht) ht

theorem tableOK_baseU (p : Spec.KProfile) : TableOK [] (coreEnvOfK p CoreGroup.all) where
  disj := nofun
  dep_owner := nofun
  core := nofun
  noDelta := nofun
  coreNoDelta df hd := (coreEnvK_coreEnv p).noDelta df (baseU_eq p ▸ hd)
  deltaUniq df _ c hd _ hr _ := by
    have hd := coreEnvK_defeqs p (baseU_eq p ▸ hd)
    simp only [coreDefeqs, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> cases hr

example (p : Spec.KProfile) : (coreEnvOfK p CoreGroup.all).InjChain :=
  injChain_of_staged (tbl := []) .base (tableOK_baseU p)

/-! ## The kind of a plain block whose level is never zero (M0/M1) -/

theorem eq_of_mem_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α} {x y : α}, (l.map f).Nodup → x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => nomatch hx
  | a :: l, x, y, hn, hx, hy, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    cases hx <;> cases hy
    · rfl
    · rename_i hy; exact absurd (by rw [h]; exact List.mem_map_of_mem hy) hn.1
    · rename_i hx; exact absurd (by rw [← h]; exact List.mem_map_of_mem hx) hn.1
    · rename_i hx hy; exact eq_of_mem_nodup_map hn.2 hx hy h

theorem nodup_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => .nil
  | _ :: _, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun ha => h.1 (List.mem_map_of_mem ha), nodup_of_nodup_map h.2⟩

theorem flatMap_nodup_idx {α β : Type} {f : α → List β} :
    ∀ {l : List α} {i j : Nat} (hi : i < l.length) (hj : j < l.length), (l.flatMap f).Nodup →
      ∀ {x : β}, x ∈ f l[i] → x ∈ f l[j] → i = j
  | _ :: _, 0, 0, _, _, _, _, _, _ => rfl
  | _ :: l, 0, j + 1, _, hj, hn, x, hx, hx' => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    exact (hn.2.2 x hx x (List.mem_flatMap.2 ⟨_, List.getElem_mem (Nat.lt_of_succ_lt_succ hj), hx'⟩) rfl).elim
  | _ :: l, i + 1, 0, hi, _, hn, x, hx, hx' => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    exact (hn.2.2 x hx' x (List.mem_flatMap.2 ⟨_, List.getElem_mem (Nat.lt_of_succ_lt_succ hi), hx⟩) rfl).elim
  | _ :: _, i + 1, j + 1, hi, hj, hn, _, hx, hx' => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    exact congrArg (· + 1)
      (flatMap_nodup_idx (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hn.2.1 hx hx')

open Soulgem.Spec in
/-- A block's names are distinct: its type formers, its constructors, and its recursors against both. -/
structure BlockNames (b : SBlock) : Prop where
  types : (b.types.map (·.name)).Nodup
  ctors : (b.ctors.map (·.name)).Nodup
  tc : ∀ t ∈ b.types, ∀ c ∈ b.ctors, t.name ≠ c.name
  rt : ∀ d < b.ntypes, ∀ t ∈ b.types, b.recName d ≠ t.name
  rc : ∀ d < b.ntypes, ∀ c ∈ b.ctors, b.recName d ≠ c.name

open Soulgem.Spec Soulgem.Nested Soulgem.BlockModel in
theorem BlockAt.names {kp : Soulgem.Spec.KProfile} {b : SBlock} {E : VEnv} (hb : BlockAt kp b E) : BlockNames b := by
  obtain ⟨env₀, envT, env₂, env₃, hwb, hwt, h2, h3, -⟩ := hb
  rw [withTypes_eq] at hwt
  have hn := List.nodup_append.1 hwb.syn.nodup
  have hT2 := (addFold_spec h2).2.2.1
  have hty : ∀ t ∈ b.types, env₂.constants t.name ≠ none := fun t ht h => by
    rw [hT2.1 (addFold_get hwt (List.mem_map_of_mem ht))] at h; cases h
  have hct : ∀ c ∈ b.ctors, env₂.constants c.name ≠ none := fun c hc h => by
    rw [addFold_get h2 (List.mem_map_of_mem hc)] at h; cases h
  have hfr : ∀ d < b.ntypes, env₂.constants (b.recName d) = none := fun d hd =>
    (addFold_spec h3).1 _ (List.mem_map_of_mem (List.mem_range.2 hd))
  exact ⟨hn.1, hn.2.1, fun t ht c hc => hn.2.2 _ (List.mem_map_of_mem ht) _ (List.mem_map_of_mem hc),
    fun d hd t ht h => hty t ht (h ▸ hfr d hd), fun d hd c hc h => hct c hc (h ▸ hfr d hd)⟩

section BlockRows
open Soulgem.Spec
variable {K : Base} {b : SBlock} (N : BlockNames b) {d : Nat} (hd : d < b.ntypes)
include N hd

omit N hd in
theorem types_mem {b : SBlock} {j : Nat} (hj : j < b.ntypes) : b.types[j]! ∈ b.types := by
  rw [getElem!_pos b.types j hj]; exact List.getElem_mem hj

theorem blockRows_type {kp : Soulgem.Spec.KProfile} (O : Oracle) (ls : List VLevel) :
    blockRows kp K [b] O (b.types[d]!).name ls = typeRow K b d O ls := by
  funext τ
  refine propext ⟨fun ⟨b', hb', h⟩ => ?_, fun h => ⟨b, List.mem_singleton_self b, .inl ⟨d, hd, rfl, h⟩⟩⟩
  have hbb := List.mem_singleton.1 hb'
  subst b'
  rcases h with ⟨j, hj, hc, h⟩ | ⟨j, hj, c', hc', hc, -⟩ | ⟨d', hd', hc, -⟩
  · rw [getElem!_pos b.types j hj, getElem!_pos b.types d hd] at hc
    obtain rfl := nodup_map_inj _ N.types hj hd hc.symm
    exact h
  · exact (N.tc _ (types_mem hd) c' (List.mem_flatMap.2 ⟨_, types_mem hj, hc'⟩) hc).elim
  · exact (N.rt d' hd' _ (types_mem hd) hc.symm).elim

theorem blockRows_ctor {kp : Soulgem.Spec.KProfile} {q : Nat} (hq : q < (b.types[d]!).ctors.length) (O : Oracle) (ls : List VLevel) :
    blockRows kp K [b] O (iCtor b d q).name ls = ctorRow b d (iCtor b d q) ls := by
  have hcm : iCtor b d q ∈ b.ctors := List.mem_flatMap.2 ⟨_, types_mem hd, iCtor_mem hq⟩
  funext τ
  refine propext ⟨fun ⟨b', hb', h⟩ => ?_,
    fun h => ⟨b, List.mem_singleton_self b, .inr (.inl ⟨d, hd, _, iCtor_mem hq, rfl, h⟩)⟩⟩
  have hbb := List.mem_singleton.1 hb'
  subst b'
  rcases h with ⟨j, hj, hc, -⟩ | ⟨j, hj, c', hc', hc, h⟩ | ⟨d', hd', hc, -⟩
  · exact (N.tc _ (types_mem hj) _ hcm hc.symm).elim
  · obtain rfl : c' = iCtor b d q :=
      eq_of_mem_nodup_map N.ctors (List.mem_flatMap.2 ⟨_, types_mem hj, hc'⟩) hcm hc.symm
    have hq' := iCtor_mem hq
    rw [getElem!_pos b.types j hj] at hc'
    rw [getElem!_pos b.types d hd] at hq'
    obtain rfl := flatMap_nodup_idx (f := (·.ctors)) hj hd (nodup_of_nodup_map N.ctors) hc' hq'
    exact h
  · exact (N.rc d' hd' _ hcm hc.symm).elim

theorem blockRows_rec {kp : Soulgem.Spec.KProfile} (O : Oracle) (ls : List VLevel) :
    blockRows kp K [b] O (b.recName d) ls = recRow kp K b d O ls := by
  funext τ
  refine propext ⟨fun ⟨b', hb', h⟩ => ?_,
    fun h => ⟨b, List.mem_singleton_self b, .inr (.inr ⟨d, hd, rfl, h⟩)⟩⟩
  have hbb := List.mem_singleton.1 hb'
  subst b'
  rcases h with ⟨j, hj, hc, -⟩ | ⟨j, hj, c', hc', hc, -⟩ | ⟨d', hd', hc, h⟩
  · exact (N.rt d hd _ (types_mem hj) hc).elim
  · exact (N.rc d hd c' (List.mem_flatMap.2 ⟨_, types_mem hj, hc'⟩) hc).elim
  · unfold SBlock.recName at hc
    injection hc with h1
    rw [getElem!_pos b.types d hd, getElem!_pos b.types d' hd'] at h1
    obtain rfl := nodup_map_inj _ N.types hd' hd h1.symm
    exact h

end BlockRows

theorem _root_.Soulgem.Spec.SBlock.large_or_largeEta_of_largeK {kp : Soulgem.Spec.KProfile} {b : Soulgem.Spec.SBlock}
    (h : b.largeK kp = true) : b.large = true ∨ (kp.largeEta = true ∧ b.largeEta = true) := by
  unfold Soulgem.Spec.SBlock.largeK at h; cases hk : kp.largeEta <;> simp_all [cond]

theorem TelTyped.defeq_lamTel {env : VEnv} {U : Nat} : ∀ {Γ tel : List VExpr} {b b' res : VExpr},
    Infer.TelTyped env U Γ tel b res → env.IsDefEq U (tel.reverse ++ Γ) b b' res →
    env.IsDefEq U Γ (lamTelE tel b) (lamTelE tel b') (forallTel tel res)
  | _, [], _, _, _, _, e => e
  | _, _ :: _, _, _, _, ⟨⟨_, hA⟩, h⟩, e => by
    rw [List.reverse_cons, List.append_assoc] at e
    exact .lamDF hA (TelTyped.defeq_lamTel h e)

theorem hasType_appN_res_sort {env : VEnv} (hI : env.InjChain) (henv : env.Ordered) {U : Nat} {Γ : List VExpr}
    (hΓ : OnCtx Γ (env.IsType U)) : ∀ (as tel : List VExpr) (f res : VExpr) (σ : Subst) {R : VExpr},
    as.length = tel.length → env.HasType U Γ (appN f as) R →
    env.HasType U Γ f ((Soulgem.forallTel tel res).subst σ) →
    ∃ u, env.IsDefEq U Γ R (res.subst (tσ σ as)) (.sort u)
  | [], [], f, res, σ, _, _, h, hf => by
    obtain ⟨u, e⟩ := hI.uniq henv hΓ h hf
    exact ⟨u, e⟩
  | [], _ :: _, _, _, _, _, hl, _, _ => absurd hl (by simp)
  | _ :: _, [], _, _, _, _, hl, _, _ => absurd hl (by simp)
  | a :: as, A :: tel, f, res, σ, _, hl, h, hf => by
    obtain ⟨T, hT⟩ := appN_head_typed henv hΓ as (.app f a) h
    obtain ⟨A', B', hf', ha⟩ := HasType.app_inv henv hΓ hT
    obtain ⟨u, e⟩ := hI.uniq henv hΓ hf hf'
    obtain ⟨⟨v, eA⟩, -⟩ := hI.forallE_inv' henv hΓ ⟨_, e⟩
    have ha' : env.HasType U Γ a (A.subst σ) := .defeqDF eA.symm ha
    have hfa : env.HasType U Γ (.app f a) ((Soulgem.forallTel tel res).subst (σ.cons a)) := by
      have := IsDefEq.appDF hf ha'; rwa [inst_subst_lift] at this
    exact hasType_appN_res_sort hI henv hΓ as tel (.app f a) res (σ.cons a) (by simpa using hl) h hfa

open Soulgem.Spec Soulgem.BlockModel in
theorem etaRuleM_derivable_prop {kp : Soulgem.Spec.KProfile} {b : SBlock} {E : VEnv} (hI : E.InjChain) (hE : E.Ordered)
    (hb : BlockAt kp b E) (hz : b.level.isAlwaysZero = true) {df : VDefEq}
    (hdf : df ∈ (List.range b.ntypes).filterMap (b.etaRuleM kp)) (hwf : df.WF E) :
    E.IsDefEq df.uvars [] df.lhs df.rhs df.type := by
  obtain ⟨j, -, hM⟩ := List.mem_filterMap.1 hdf
  obtain ⟨c, hc⟩ : ∃ c, b.etaCtorM? kp j = some c := by
    cases h : b.etaCtorM? kp j with
    | none => simp [SBlock.etaRuleM, h] at hM
    | some c => exact ⟨c, rfl⟩
  obtain ⟨-, hj, hidx, -, -⟩ := etaCtorM_spec hc
  rw [etaRuleM_eq hc] at hM
  obtain rfl := Option.some.inj hM
  obtain ⟨h1, h2⟩ := hwf
  dsimp only [ruleM] at h1 h2 ⊢
  simp only [spec_lamTel_eq, spec_forallTel_eq] at h1 h2 ⊢
  have T1 := telTyped_of_hasType hI hE (Γ := []) trivial h1
  have T2 := telTyped_of_hasType hI hE (Γ := []) trivial h2
  have hΓ := TelTyped.ctx T1 trivial
  have hx := TelTyped.body T1
  have hmk := TelTyped.body T2
  obtain ⟨v, hS⟩ := IsDefEq.isType hE hΓ hx
  obtain ⟨env₀, envT, env₂, env₃, hwb, hwt, h2', h3, h3E⟩ := hb
  rw [withTypes_eq] at hwt
  have h0T := (addFold_spec hwt).2.2.1
  have hTE : envT ≤ E := ((addFold_spec h2').2.2.1.trans (addFold_spec h3).2.2.1).trans h3E
  have htm := types_mem hj
  have hcS : E.constants (b.types[j]!).name = some ⟨b.uvars, (b.types[j]!).type⟩ :=
    hTE.constants (Soulgem.Nested.addFold_get hwt (List.mem_map_of_mem htm))
  obtain ⟨u, hT⟩ := (hwb.types _ htm).2
  have hT := hT.mono (h0T.trans hTE)
  have hls : ∀ l ∈ ownLevels b.uvars, l.WF b.uvars := fun l hl =>
    Soulgem.Spec.SBlock.ownLevels_wf b.uvars .zero (by simp [VLevel.WF]) l (List.mem_cons_of_mem _ hl)
  have hinst : ((b.types[j]!).type).instL (ownLevels b.uvars) = (b.types[j]!).type := by
    simpa [ownLevels, VLevel.params] using (hT.levelWF (W := trivial)).1.instL_id
  have key : ∀ Γ, E.HasType b.uvars Γ (.const (b.types[j]!).name (ownLevels b.uvars))
      (Soulgem.forallTel b.params (.sort b.level)) := by
    intro Γ
    have hconst := VEnv.IsDefEq.constDF (Γ := Γ) hcS hls hls (by simp [ownLevels]) (lvs_refl _)
    have e : ({ uvars := b.uvars, type := (b.types[j]!).type } : VConstant).type.instL (ownLevels b.uvars) =
        (b.types[j]!).type := hinst
    rw [e] at hconst
    have hc1 := VEnv.IsDefEq.defeqDF (hT.weak0 hE (Γ := Γ)) hconst
    simp only [hidx, List.append_nil, spec_forallTel_eq] at hc1
    exact hc1
  obtain ⟨w, ew⟩ := hasType_appN_res_sort hI hE hΓ (Soulgem.Spec.vars (b.nparams + 1) 0 b.nparams) b.params _
    (.sort b.level) .id (by simp [Soulgem.Spec.vars, SBlock.nparams]) hS (by rw [VExpr.subst_id]; exact key _)
  have hS1 := IsDefEq.defeqDF ew hS
  have hzz : b.level ≈ .zero := VLevel.equiv_def.2 fun _ => VLevel.eval_of_isAlwaysZero hz
  have hS0 := IsDefEq.defeqDF (.sortDF hwb.level (by simp [VLevel.WF]) hzz) hS1
  exact TelTyped.defeq_lamTel T1 (.proofIrrel hS0 hx hmk)

open Soulgem.Spec in
def Kind.block (kp : Soulgem.Spec.KProfile) (b : SBlock) : Kind where
  names := b.types.map (·.name) ++ b.ctors.map (·.name) ++ (List.range b.ntypes).map b.recName
  deps := []
  depEta _ _ := False
  rows K := blockRows kp K [b]
  mono K := blockRows_mono K [b]
  eta env n := b.EtaIn kp env n
  eta_names env n := by
    rintro ⟨c, hc, rfl, -⟩
    obtain ⟨t, ht, -⟩ := SBlock.etaCtor_facts hc
    simp [ht]
  rule E df := (b.etaRuleS kp = some df ∧ BlockAt kp b E ∧ E.defeqs (b.iota kp 0 0)) ∨
    (b.etaRule kp = some df ∧ BlockAt kp b E ∧ E.defeqs (b.iota kp 0 0) ∧ ∃ rS, b.etaRuleS kp = some rS ∧ E.defeqs rS) ∨
    (kp.statedFlags = true ∧ b.level.isAlwaysZero = true ∧ df ∈ (List.range b.ntypes).filterMap (b.etaRuleM kp) ∧
      BlockAt kp b E) ∨
    ∃ d q, d < b.ntypes ∧ q < (b.types[d]!).ctors.length ∧ df = b.iota kp d q ∧ BlockAt kp b E
  sound := by
    intro K P henv hΓ hP hrows heta _ E df hrule hE hI hv hle hwf hK
    rcases hrule with ⟨hS, hb, hiota⟩ | ⟨hO, hb, hiota, rS, hS, hdf⟩ | ⟨-, hz, hdfM, hb⟩ | ⟨d, q, hd, hq, hdf, hb⟩
    · obtain ⟨c, hc⟩ : ∃ c, b.etaCtor? kp = some c := by
        cases h : b.etaCtor? kp with
        | none => simp [SBlock.etaRuleS, h] at hS
        | some c => exact ⟨c, rfl⟩
      obtain ⟨hEE, hctx⟩ := SBlock.etaStage hc hb hE hI hiota
      obtain ⟨t, ht, -, -, hcs, -⟩ := SBlock.etaCtor_facts hc
      have hd0 : 0 < b.ntypes := by simp [SBlock.ntypes, ht]
      have hq0 : 0 < (b.types[0]!).ctors.length := by simp [ht, hcs]
      have hmT : (b.types[0]!).name ∈ b.types.map (·.name) ++ b.ctors.map (·.name) ++
          (List.range b.ntypes).map b.recName := by simp [ht]
      have hη : K.etaT (b.types[0]!).name :=
        (heta _ hmT).2 ⟨c, hc, rfl, ⟨df, hS, hK⟩, E, hle, hEE, hctx⟩
      have N := hb.names
      have mC := List.mem_append_left ((List.range b.ntypes).map b.recName)
        (List.mem_append_right (b.types.map (·.name))
          (List.mem_map_of_mem (f := (·.name)) (List.mem_flatMap.2 ⟨_, types_mem hd0, iCtor_mem hq0⟩ : iCtor b 0 0 ∈ b.ctors)))
      obtain ⟨hcT, hcC⟩ := SBlock.blockAt_consts hb hle hd0 hq0
      have hT : Infer.TelTyped K.env b.uvars [] (b.params ++ [b.Sd b.nparams]) (Spec.var (b.nparams + 1) b.nparams)
          (b.Sd (b.nparams + 1)) := by
        have hrS := SBlock.etaRuleS_eq hc
        rw [hS] at hrS
        obtain rfl := Option.some.inj hrS
        have h1 := hwf.1
        simp only [spec_lamTel_eq, spec_forallTel_eq] at h1
        exact TelTyped.mono hle (telTyped_of_hasType hI hE trivial h1)
      exact (SBlock.etaSound_rS ⟨hP, fun O ls => by rw [hrows O _ ls (List.mem_append_left [] hmT)]; exact blockRows_type N hd0 O ls,
        fun O ls => by rw [hrows O _ ls (List.mem_append_left [] mC)]; exact blockRows_ctor N hd0 hq0 O ls, hcT, hcC⟩ hv henv hΓ hEE hctx hη hS hK hT : DefeqSound K (rowO K P) df)
    · obtain ⟨c, hc⟩ : ∃ c, b.etaCtor? kp = some c := by
        cases h : b.etaCtor? kp with
        | none => simp [SBlock.etaRule, h] at hO
        | some c => exact ⟨c, rfl⟩
      obtain ⟨hEE, hctx⟩ := SBlock.etaStage hc hb hE hI hiota
      have C : SBlock.S1Ctx kp E E b c rS := ⟨hEE, ⟨fun h => h, fun h => h⟩, hE, hS, hdf, hE.defEqWF hdf, hctx⟩
      intro E' _ _ _ _ ls hls hlen σ₁ σ₂ ρ τ
      exact obs_closed henv hΓ hE hv (etaRule_derivable_ctx C hc hO hls hlen) σ₁ σ₂ ρ τ
    · intro E' _ _ _ _ ls hls _ σ₁ σ₂ ρ τ
      exact obs_closed henv hΓ hE hv ((etaRuleM_derivable_prop hI hE hb hz hdfM hwf).instL hls) σ₁ σ₂ ρ τ
    subst hdf
    by_cases hlg : b.largeK kp = true
    · have N := hb.names
      have hcm : iCtor b d q ∈ b.ctors := List.mem_flatMap.2 ⟨_, types_mem hd, iCtor_mem hq⟩
      have mT := List.mem_append_left ((List.range b.ntypes).map b.recName)
        (List.mem_append_left (b.ctors.map (·.name)) (List.mem_map_of_mem (f := (·.name)) (types_mem hd)))
      have mC := List.mem_append_left ((List.range b.ntypes).map b.recName)
        (List.mem_append_right (b.types.map (·.name)) (List.mem_map_of_mem (f := (·.name)) hcm))
      have mR := List.mem_append_right (b.types.map (·.name) ++ b.ctors.map (·.name))
        (List.mem_map_of_mem (f := b.recName) (List.mem_range.2 hd))
      have hEtaC : K.etaT (b.types[d]!).name → ∃ c, b.etaCtor? kp = some c := fun h => by
        obtain ⟨c, hc, -⟩ := (heta _ mT).1 h
        exact ⟨c, hc⟩
      have hEta : b.EtaAt kp K := fun c hc hη => by
        obtain ⟨t, ht, -⟩ := SBlock.etaCtor_facts hc
        have hmem : (b.types[0]!).name ∈ b.types.map (·.name) ++ b.ctors.map (·.name) ++
            (List.range b.ntypes).map b.recName := by simp [ht]
        obtain ⟨c', hc', -, -, E', hE', H, hctx⟩ := (heta _ hmem).1 hη
        obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
        exact ⟨E', hE', H, hctx⟩
      refine iota_sound henv hΓ hP hd hq ?_ hEtaC hEta (fun O ls => ?_) (fun O ls => ?_)
        (fun O ls => ?_) hb hE hI hv hle hwf hK
      · by_cases hnz : b.level.isNeverZero = true
        · exact .inl hnz
        · exact .inr ⟨SBlock.large_or_largeEta_of_largeK hlg, by revert hnz; cases b.level.isNeverZero <;> simp⟩
      · rw [hrows O _ ls (List.mem_append_left [] mT)]; exact blockRows_type N hd O ls
      · rw [hrows O _ ls (List.mem_append_left [] mC)]; exact blockRows_ctor N hd hq O ls
      · rw [hrows O _ ls (List.mem_append_left [] mR)]; exact blockRows_rec N hd O ls
    · have hlg' : b.largeK kp = false := by revert hlg; cases b.largeK kp <;> simp
      have hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length := by
        obtain ⟨env₀, -, -, -, hwb, -⟩ := hb
        exact (hwb.syn.ctors d hd _ (iCtor_mem hq)).idx_len
      have heq := iota_eq (kp := kp) b d q
      exact propRule_sound (K := K) (O := rowO K P) henv hΓ (by rw [heq]; exact ⟨rfl, rfl, rfl⟩) hE hv hwf
        (by rw [heq]; exact iotaRes_prop hlg' hd hidx hE hI hwf)

end Glued
end VEnv
end Lean4Lean

