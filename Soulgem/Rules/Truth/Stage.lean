module

public import Soulgem.Rules.Truth.Agree

/-! Values for the constants of a new block. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)
open Model

universe u
variable {M : Model.{u}}

/-- The level values at which the motive's universe comes last. -/
def elimVal (B : Block) (v : Nat → Nat) : Nat → Nat :=
  if B.largeElim then
    fun i => (((List.range B.univs).map (Level.param <| · + 1) ++ [Level.param 0])[i]?.getD (Level.param i)).eval v
  else v

theorem val_motiveFirst {I : Itp M} {v : Nat → Nat} {B : Block} {t : Term} {ρ : Nat → M.V} :
    val I v (B.motiveFirst t) ρ = val I (elimVal B v) t ρ := by
  simp only [Block.motiveFirst, elimVal]
  split
  · exact val_instL
  · rfl

theorem elimVal_recLevels {B : Block} {v : Nat → Nat} :
    B.recLevels.map (·.eval (elimVal B v)) = (Level.params B.recUnivs).map (·.eval v) := by
  simp only [Block.recLevels, elimVal, Block.recUnivs]
  split
  · refine List.ext_getElem (by simp [Level.params]) fun i h1 h2 => ?_
    simp only [Level.params, List.length_map, List.length_cons, List.length_range] at h1
    cases i with
    | zero => simp [Level.params, Level.eval]
    | succ i =>
      have : i < B.univs := by omega
      simp [Level.params, Level.eval, List.getElem?_append_left, this]
  · rfl

noncomputable section
def base : Nat → M.V := fun _ => default

def typeEntries (I : Itp M) (B : Block) : List (Entry M) := B.own.mapIdx fun j f =>
  ⟨f.name, B.univs, fun v => lamT I v base B.params fun ps => famVal I v B (ext base ps) j f⟩
def ctorEntries (I : Itp M) (B : Block) : List (Entry M) := B.own.flatMap fun f => f.ctors.mapIdx fun k c =>
  ⟨c.name, B.univs, fun v => lamT I v base B.params fun ps => lamT I v (ext base ps) (B.types c) (ctorVal v B k)⟩
def recEntries (I : Itp M) (B : Block) : List (Entry M) := B.fams.mapIdx fun j f =>
  ⟨B.recName j, B.recUnivs, fun v => recVal I (elimVal B v) B base j f⟩

def withTypes (I : Itp M) (B : Block) : Itp M := extend I (typeEntries I B)
def withCtors (I : Itp M) (B : Block) : Itp M := extend (withTypes I B) (ctorEntries (withTypes I B) B)
def withBlock (I : Itp M) (B : Block) : Itp M := extend (withCtors I B) (recEntries (withCtors I B) B)
end

/-- What an interpretation has to say about the constants of a block. -/
structure BlockItp (I : Itp M) (B : Block) : Prop where
  type : ∀ (j : Nat) (f : Family), B.own[j]? = some f → ∀ (v : Nat → Nat) ρ,
    I f.name ((Level.params B.univs).map (·.eval v)) = lamT I v ρ B.params fun ps => famVal I v B (ext ρ ps) j f
  arity : ∀ f ∈ B.own, ∀ us : List Nat, us.length ≠ B.univs → I f.name us = empty
  ctor : ∀ f ∈ B.own, ∀ (k : Nat) (c : Ctor), f.ctors[k]? = some c → ∀ (v : Nat → Nat) ρ,
    I c.name ((Level.params B.univs).map (·.eval v)) =
      lamT I v ρ B.params fun ps => lamT I v (ext ρ ps) (B.types c) (ctorVal v B k)
  recr : ∀ (j : Nat) (f : Family), B.fams[j]? = some f → ∀ (v : Nat → Nat) ρ,
    I (B.recName j) ((Level.params B.recUnivs).map (·.eval v)) = recVal I (elimVal B v) B ρ j f

def NewName (B : Block) (c : Name) : Prop := ∃ k ∈ B.typeConsts ++ B.ctorConsts ++ B.recConsts, k.name = c

theorem typeEntries_names {I : Itp M} {B : Block} : (typeEntries I B).map (·.name) = B.typeConsts.map (·.name) := by
  refine List.ext_getElem? fun i => ?_
  simp only [typeEntries, Block.typeConsts, List.getElem?_map, List.getElem?_mapIdx]
  cases B.own[i]? <;> rfl

theorem ctorEntries_names {I : Itp M} {B : Block} : (ctorEntries I B).map (·.name) = B.ctorConsts.map (·.name) := by
  simp only [ctorEntries, Block.ctorConsts, List.map_flatMap]
  refine congrArg (List.flatMap · B.own) (funext fun f => List.ext_getElem? fun i => ?_)
  simp only [List.getElem?_map, List.getElem?_mapIdx]
  cases f.ctors[i]? <;> rfl

theorem recEntries_names {I : Itp M} {B : Block} : (recEntries I B).map (·.name) = B.recConsts.map (·.name) := by
  refine List.ext_getElem? fun i => ?_
  simp only [recEntries, Block.recConsts, List.getElem?_map, List.getElem?_mapIdx]
  cases B.fams[i]? <;> rfl

theorem extend_agree {I : Itp M} {es : List (Entry M)} {C : Name → Nat → Prop} (h : ∀ c m, C c m → ∀ e ∈ es, e.name ≠ c) :
    AgreeOn C I (extend I es) := fun c m hc => (extend_other (h c m hc)).symm

theorem own_get {B : Block} {j : Nat} {f : Family} (h : B.own[j]? = some f) : B.fams[j]? = some f := by
  rw [Block.fams, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

section
variable {E : Env} (hE : LocEnv.{u} E) {B : Block} {o : Bool} (hB : B.OK o E)
  (hn : ((Env.consts (.induct B :: E)).map (·.name)).Nodup)
include hn

theorem names_disjoint : ((B.typeConsts ++ B.ctorConsts).map (·.name)).Nodup ∧ (B.recConsts.map (·.name)).Nodup ∧
    (∀ k ∈ B.typeConsts ++ B.ctorConsts, ∀ k' ∈ B.recConsts, k.name ≠ k'.name) ∧
    ∀ k ∈ E.consts, ¬ NewName B k.name := by
  have e : Env.consts (.induct B :: E) = (B.typeConsts ++ B.ctorConsts ++ B.recConsts) ++ E.consts := rfl
  rw [e, List.map_append, List.nodup_append, List.map_append, List.nodup_append] at hn
  obtain ⟨⟨h1, h2, h3⟩, _, h4⟩ := hn
  refine ⟨h1, h2, fun k hk k' hk' => h3 _ (List.mem_map_of_mem hk) _ (List.mem_map_of_mem hk'), ?_⟩
  rintro k hk ⟨k', hk', e⟩
  rw [← List.map_append] at h4
  exact h4 _ (List.mem_map_of_mem hk') _ (List.mem_map_of_mem hk) e

omit hn in
theorem withBlock_other (I : Itp M) {c : Name} (hc : ¬ NewName B c) : withBlock I B c = I c := by
  have h1 : ∀ e ∈ typeEntries I B, e.name ≠ c := fun e he h => by
    obtain ⟨k, hk, e'⟩ := List.mem_map.1 (typeEntries_names (I := I) ▸ List.mem_map_of_mem (f := Entry.name) he)
    exact hc ⟨k, List.mem_append_left _ (List.mem_append_left _ hk), e'.trans h⟩
  have h2 : ∀ e ∈ ctorEntries (withTypes I B) B, e.name ≠ c := fun e he h => by
    obtain ⟨k, hk, e'⟩ := List.mem_map.1 (ctorEntries_names (I := withTypes I B) ▸ List.mem_map_of_mem (f := Entry.name) he)
    exact hc ⟨k, List.mem_append_left _ (List.mem_append_right _ hk), e'.trans h⟩
  have h3 : ∀ e ∈ recEntries (withCtors I B) B, e.name ≠ c := fun e he h => by
    obtain ⟨k, hk, e'⟩ := List.mem_map.1 (recEntries_names (I := withCtors I B) ▸ List.mem_map_of_mem (f := Entry.name) he)
    exact hc ⟨k, List.mem_append_right _ hk, e'.trans h⟩
  rw [withBlock, extend_other h3, withCtors, extend_other h2, withTypes, extend_other h1]

include hE hB

theorem block_loc : BlockLoc.{u} (Names E) (Names (Block.typesEnv E B)) B := by
  have hd := names_disjoint hn
  refine blockLoc hE hB (fun f hf m ⟨k, hk, e, _⟩ => hd.2.2.2 k hk ?_) fun k hk k' hk' e => ?_
  · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hf)), e.symm⟩
  · have h1 : (E.consts.map (·.name)).Nodup := by
      have e : Env.consts (.induct B :: E) = (B.typeConsts ++ B.ctorConsts ++ B.recConsts) ++ E.consts := rfl
      rw [e, List.map_append, List.nodup_append] at hn
      exact hn.2.1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk'
    have h2 := List.pairwise_iff_getElem.1 h1
    simp only [List.length_map, List.getElem_map] at h2
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (h2 i j hi hj h e).elim
    · subst h; rfl
    · exact (h2 j i hj hi h e.symm).elim

def CtorNamed (E : Env) (B : Block) (c : Name) (m : Nat) : Prop :=
  ∃ k ∈ B.typeConsts ++ B.ctorConsts ++ E.consts, k.name = c ∧ k.univs = m

omit hE hB hn in
theorem typesEnv_names {c : Name} {m : Nat} (h : Names (Block.typesEnv E B) c m) :
    ∃ k ∈ B.typeConsts ++ E.consts, k.name = c ∧ k.univs = m := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k, ?_, e⟩
  simp only [Block.typesEnv, Env.consts, List.flatMap_append, List.flatMap_map, Decl.consts] at hk
  rcases List.mem_append.1 hk with hk | hk
  · obtain ⟨k', hk', h⟩ := List.mem_flatMap.1 hk
    cases List.mem_singleton.1 h
    exact List.mem_append_left _ hk'
  · exact List.mem_append_right _ hk

omit hE hB hn in
theorem ctorNamed_ok : CtorNames (CtorNamed E B) B ∧ ∀ c m, Names (Block.typesEnv E B) c m → CtorNamed E B c m := by
  refine ⟨⟨fun f hf c hc => ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_map_of_mem hc⟩)), rfl, rfl⟩⟩, fun c m h => ?_⟩
  obtain ⟨k, hk, e⟩ := typesEnv_names h
  refine ⟨k, ?_, e⟩
  rcases List.mem_append.1 hk with hk | hk
  · exact List.mem_append_left _ (List.mem_append_left _ hk)
  · exact List.mem_append_right _ hk

theorem withBlock_ok (I : Itp M) {I' : Itp M} (ha : AgreeOn (Names (.induct B :: E)) (withBlock I B) I') :
    BlockItp I' B ∧ AgreeOn (Names E) I I' := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := names_disjoint hn
  have hL := block_loc hE hB hn
  obtain ⟨hc2, h2⟩ := ctorNamed_ok (E := E) (B := B)
  rw [List.map_append, List.nodup_append] at hd1
  have mt {I : Itp M} {e : Entry M} (he : e ∈ typeEntries I B) : ∃ k ∈ B.typeConsts, k.name = e.name :=
    List.mem_map.1 (typeEntries_names (I := I) ▸ List.mem_map_of_mem (f := Entry.name) he)
  have mc {I : Itp M} {e : Entry M} (he : e ∈ ctorEntries I B) : ∃ k ∈ B.ctorConsts, k.name = e.name :=
    List.mem_map.1 (ctorEntries_names (I := I) ▸ List.mem_map_of_mem (f := Entry.name) he)
  have mr {I : Itp M} {e : Entry M} (he : e ∈ recEntries I B) : ∃ k ∈ B.recConsts, k.name = e.name :=
    List.mem_map.1 (recEntries_names (I := I) ▸ List.mem_map_of_mem (f := Entry.name) he)
  have a0 : AgreeOn (Names E) I I' := fun c m ⟨k, hk, e, e'⟩ =>
    (withBlock_other I (e ▸ hd4 k hk)).symm.trans (ha c m ⟨k, List.mem_append_right _ hk, e, e'⟩)
  have a2 : AgreeOn (CtorNamed E B) (withCtors I B) I' := fun c m ⟨k, hk, e, e₂⟩ =>
    (extend_other fun e' he' h => by
      obtain ⟨k', hk', h'⟩ := mr he'
      rcases List.mem_append.1 hk with hk | hk
      · exact hd3 k hk k' hk' (by rw [h', h, e])
      · exact hd4 k hk ⟨k', List.mem_append_right _ hk', by rw [h', h, e]⟩).symm.trans (ha c m ⟨k, by
      rcases List.mem_append.1 hk with hk | hk
      · exact List.mem_append_left _ (List.mem_append_left _ hk)
      · exact List.mem_append_right _ hk, e, e₂⟩)
  have a1' : AgreeOn (Names (Block.typesEnv E B)) (withTypes I B) (withCtors I B) := extend_agree fun c m hc e' he' h => by
    obtain ⟨k, hk, e, _⟩ := typesEnv_names hc
    obtain ⟨k', hk', h'⟩ := mc he'
    rcases List.mem_append.1 hk with hk | hk
    · exact hd1.2.2 _ (List.mem_map_of_mem hk) _ (List.mem_map_of_mem hk') (by rw [h', h, e])
    · exact hd4 k hk ⟨k', List.mem_append_left _ (List.mem_append_right _ hk'), by rw [h', h, e]⟩
  have a1 : AgreeOn (Names (Block.typesEnv E B)) (withTypes I B) I' :=
    fun c m hc => (a1' c m hc).trans (a2 c m (h2 c m hc))
  have nt : ((typeEntries I B).map (·.name)).Nodup := typeEntries_names ▸ hd1.1
  have nc : ((ctorEntries (withTypes I B) B).map (·.name)).Nodup := ctorEntries_names ▸ hd1.2.1
  have nr : ((recEntries (withCtors I B) B).map (·.name)).Nodup := recEntries_names ▸ hd2
  have getT {f : Family} (hf : f ∈ B.own) (us : List Nat) : I' f.name us = withTypes I B f.name us :=
    (congrFun (a1 _ _ (hL.own f hf).2) us).symm
  have lv (v : Nat → Nat) (n : Nat) : ∀ i, i < n → (((Level.params n).map (·.eval v))[i]?.getD 0) = v i := (params_val v).2
  refine ⟨⟨fun j f hf v ρ => ?_, fun f hf us hu => ?_, fun f hf k c hc v ρ => ?_, fun j f hf v ρ => ?_⟩, a0⟩
  · have hm := List.mem_of_getElem? hf
    have he : (⟨f.name, B.univs, fun v => lamT I v base B.params fun ps => famVal I v B (ext base ps) j f⟩ : Entry M) ∈ typeEntries I B :=
      List.mem_mapIdx.2 ⟨j, (List.getElem?_eq_some_iff.1 hf).1, by rw [(List.getElem?_eq_some_iff.1 hf).2]⟩
    rw [getT hm, withTypes, extend_get nt he, ite_eq_left (params_val v).1]
    have a : Agr (Names E) B.univs 0 I I' (fun i => ((Level.params B.univs).map (·.eval v))[i]?.getD 0) v base ρ :=
      ⟨a0, lv v B.univs, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    refine a.lamT hL.params fun ps hp => ?_
    have := a.ext hp.length
    rw [Nat.zero_add] at this
    exact famVal_congr hL this (own_get hf)
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hf
    have he : (⟨f.name, B.univs, fun v => lamT I v base B.params fun ps => famVal I v B (ext base ps) j f⟩ : Entry M) ∈ typeEntries I B :=
      List.mem_mapIdx.2 ⟨j, (List.getElem?_eq_some_iff.1 hj).1, by rw [(List.getElem?_eq_some_iff.1 hj).2]⟩
    rw [getT hf, withTypes, extend_get nt he, ite_eq_right hu]
  · have he : (⟨c.name, B.univs, fun v => lamT (withTypes I B) v base B.params fun ps =>
        lamT (withTypes I B) v (ext base ps) (B.types c) (ctorVal v B k)⟩ : Entry M) ∈ ctorEntries (withTypes I B) B :=
      List.mem_flatMap.2 ⟨f, hf, List.mem_mapIdx.2 ⟨k, (List.getElem?_eq_some_iff.1 hc).1, by rw [(List.getElem?_eq_some_iff.1 hc).2]⟩⟩
    have hcm := List.mem_of_getElem? hc
    have hfm : f ∈ B.fams := List.mem_append_left _ hf
    rw [← a2 c.name _ (hc2.own f hf c hcm), withCtors, extend_get nc he, ite_eq_left (params_val v).1]
    have a : Agr (Names (Block.typesEnv E B)) B.univs 0 (withTypes I B) I'
        (fun i => ((Level.params B.univs).map (·.eval v))[i]?.getD 0) v base ρ :=
      ⟨a1, lv v B.univs, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    refine a.lamT (hL.params.mono hL.sub (Nat.le_refl _)) fun ps hp => ?_
    have := a.ext hp.length
    rw [Nat.zero_add] at this
    refine this.lamT (types_loc hL hfm hcm) fun fs _ => ?_
    simp only [ctorVal, Level.eval_congr hL.level (lv v B.univs)]
  · have he : (⟨B.recName j, B.recUnivs, fun v => recVal (withCtors I B) (elimVal B v) B base j f⟩ : Entry M) ∈ recEntries (withCtors I B) B :=
      List.mem_mapIdx.2 ⟨j, (List.getElem?_eq_some_iff.1 hf).1, by rw [(List.getElem?_eq_some_iff.1 hf).2]⟩
    have hN : Names (.induct B :: E) (B.recName j) B.recUnivs := ⟨(B.recConsts)[j]'(by
        simpa only [Block.recConsts, List.length_mapIdx] using (List.getElem?_eq_some_iff.1 hf).1),
      List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem _)), by simp [Block.recConsts], by simp [Block.recConsts]⟩
    rw [← ha _ _ hN, withBlock, extend_get nr he, ite_eq_left (params_val v).1]
    refine recVal_congr hL h2 hc2 ⟨a2, fun i hi => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩ hf
    have hv := lv v B.recUnivs
    simp only [Block.recUnivs, elimVal] at hi hv ⊢
    split at hi
    · rename_i hl
      simp only [hl, ite_true] at hv ⊢
      have : i < B.univs ∨ i = B.univs := by omega
      rcases this with h | rfl
      · simpa [List.getElem?_append_left, h, Level.eval] using hv (i + 1) (by omega)
      · simpa [Level.eval] using hv 0 (by omega)
    · rename_i hl
      simp only [hl] at hv ⊢
      exact hv i hi
end

end OwnTheory
