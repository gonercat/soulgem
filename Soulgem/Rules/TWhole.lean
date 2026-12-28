module

public import Soulgem.Rules.TProj

/-! A whole block: its constants, equations and projections over an environment. -/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace TE

open LeanRules LeanRules.Term
open Lean (Name)
open Inj
open OwnTheory (Within Fits key blockKey)

theorem ok_of_parts {E : Sig} (hE : SigOK E) {ps : List Projection} (h : ∀ p ∈ ps, ∃ S, SigOK S ∧ S.Le (addPj E ps) ∧ p ∈ S.projections) : SigOK (addPj E ps) where
  closed := ⟨hE.closed.const, hE.closed.eqn, fun p hp => (List.mem_append.1 hp).elim (fun hp => let ⟨_, h1, _, h2⟩ := h p hp; h1.closed.proj p h2) (hE.closed.proj p), hE.closed.prf⟩
  lev := ⟨hE.lev.const, hE.lev.eqn, fun p hp => (List.mem_append.1 hp).elim (fun hp => let ⟨_, h1, _, h2⟩ := h p hp; h1.lev.proj p h2) (hE.lev.proj p)⟩
  const c hc := SigOK.uses_mono le_addPj (hE.const c hc)
  eqn q hq := ⟨SigOK.uses_mono le_addPj (hE.eqn q hq).1, SigOK.uses_mono le_addPj (hE.eqn q hq).2⟩
  proj p hp := (List.mem_append.1 hp).elim (fun hp => let ⟨_, h1, hs, h2⟩ := h p hp; ⟨.mono hs (h1.proj p h2).1, SigOK.uses_mono hs (h1.proj p h2).2⟩)
    fun hp => ⟨.mono le_addPj (hE.proj p hp).1, SigOK.uses_mono le_addPj (hE.proj p hp).2⟩

def addEq (E : Sig) (qs : List Eqn) : Sig := { E with eqns := qs ++ E.eqns }

theorem le_addEq {E : Sig} {qs : List Eqn} : E.Le (addEq E qs) := ⟨fun _ h => h, fun _ h => List.mem_append_right _ h, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩

theorem ok_addEq {E : Sig} (hE : SigOK E) {qs : List Eqn} (h : ∀ q ∈ qs, ∃ S, SigOK S ∧ S.Le (addEq E qs) ∧ EqnTele S q) : SigOK (addEq E qs) where
  closed := ⟨hE.closed.const, fun q hq ls => (List.mem_append.1 hq).elim (fun hq => by
    obtain ⟨S, h1, _, h2⟩ := h q hq
    obtain ⟨_, _, _, h3, h4⟩ := h2.typed h1.closed
    exact fun σ => ⟨(below_instL.2 (h3.free h1.closed).1).closed σ, (below_instL.2 (h4.free h1.closed).1).closed σ⟩) fun hq => hE.closed.eqn q hq ls, hE.closed.proj, hE.closed.prf⟩
  lev := ⟨hE.lev.const, fun q hq => (List.mem_append.1 hq).elim (fun hq => by
    obtain ⟨S, h1, _, h2⟩ := h q hq
    obtain ⟨_, _, _, h3, h4⟩ := h2.typed h1.closed
    exact ⟨h3.levels.1, h4.levels.1⟩) (hE.lev.eqn q), hE.lev.proj⟩
  const c hc := SigOK.uses_mono le_addEq (hE.const c hc)
  eqn q hq := (List.mem_append.1 hq).elim (fun hq => by
    obtain ⟨S, h1, hs, h2⟩ := h q hq
    obtain ⟨_, _, _, h3, h4⟩ := h2.typed h1.closed
    exact ⟨SigOK.uses_mono hs h3.uses.1, SigOK.uses_mono hs h4.uses.1⟩) fun hq => ⟨SigOK.uses_mono le_addEq (hE.eqn q hq).1, SigOK.uses_mono le_addEq (hE.eqn q hq).2⟩
  proj p hp := ⟨.mono le_addEq (hE.proj p hp).1, SigOK.uses_mono le_addEq (hE.proj p hp).2⟩

/-- A projection type: a typed family over the parameters and a structure `f` of the block, not above the level of the block. -/
structure ProjTyped (E : Sig) (B : Block) (p : Projection) (f : Family) (C : Term) (l : Level) : Prop where
  own : f ∈ B.own ∧ f.outer = none ∧ f.indices = []
  name : p.typeName = f.name
  univs : p.univs = B.univs
  type : p.type = lams (B.params ++ [f.at B f.name]) C
  tele : IsTel E B.univs [] (B.params ++ [f.at B f.name])
  typed : J E B.univs (B.params ++ [f.at B f.name]).reverse C C (.sort l)
  level : l.LE B.level ∧ Within l E.M

theorem ProjTyped.mono {E E' : Sig} (hs : E.Le E') {B : Block} {p : Projection} {f : Family} {C : Term} {l : Level} (h : ProjTyped E B p f C l) : ProjTyped E' B p f C l :=
  ⟨h.own, h.name, h.univs, h.type, h.tele.mono hs, h.typed.mono hs, h.level.1, h.level.2.mono hs.bud⟩

/-- The height of the projections of `T`. -/
def pjH (H : Name → Nat) (T : Name) : Nat := H (.str T "rec") + 2

/-- Every constant, equation and projection of the environment is typed within its height. -/
structure TypedEnv (H : Name → Nat) (E : Env) : Prop where
  ok : SigOK (sg H 0 E)
  const : ∀ c ∈ E.consts, ConstTyped (sg H 0 E) c
  eqn : ∀ q ∈ E.eqns, EqnTele (sg H (H (eqnName q) + 2) E) q
  proj : ∀ B, .induct B ∈ E → ∀ p ∈ B.projections, ∃ f C l, ProjTyped (sg H (pjH H p.typeName) E) B p f C l

theorem TypedEnv.at {H : Name → Nat} {E : Env} (h : TypedEnv H E) (M : Nat) : SigOK (sg H M E) := h.ok.at (M := M)

theorem le_cons {H : Name → Nat} {M : Nat} {E : Env} {d : Decl} : (sg H M E).Le (sg H M (d :: E)) :=
  ⟨fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, rfl, Nat.le_refl _⟩

section
variable {B : Block} {E : Env} {S : Sig} {t : Nat} (hB : BlockJ E S t B) (hG₁ : Good (E₁ S B)) (hN : ((E₁ S B).consts.map (·.name)).Nodup)
include hB hG₁ hN

theorem le₁₃ : (E₁ S B).Le (E₃ S B) := le_axs.trans le_axs

/-- A structure of the block, over the constants of the block. -/
theorem struct₃ {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) : Struct (E₃ S B) B f c ∧
    J (E₃ S B) B.univs B.params.reverse (f.at B c.name) (f.at B c.name) (pis (B.types c) ((f.at B f.name).subst (wk c.fields.length))) := by
  have hf' : f ∈ B.fams := List.mem_append_left _ hf
  obtain ⟨j, hj⟩ := mem_fams_get hf'
  have h := ctorF hB hG₁ hj hc
  have hi := (hB.proj f hf hp).2.1
  have hs := le₁₃ hB hG₁ hN
  have h1 := (fam_ty hB hG₁ hf').mono hs
  have h2 := (con_at hB hG₁ hN hj hc).mono (le_axs (cs := B.recConsts))
  have ha := h.args
  rw [hi] at ha
  have hci : c.indices = [] := by cases hc : c.indices with
    | nil => rfl
    | cons => rw [hc] at ha; exact ha.elim
  simp only [Block.ctorType, hci, shift_wk] at h2
  simp only [Block.famType, hi] at h1
  exact ⟨⟨wf₃ hB hG₁ hN, fun i A => ⟨S.M, Nat.le_refl _, hB.pkey f hf hp _ rfl⟩, hB.params.mono (hB.up₁.trans hs), hB.own f hf, h1, h.tele.mono hs,
    fun p a ha => (h.lev p a ha).imp fun _ h' => ⟨h'.1, ((hB.ctors j f hj c hc).univ a (List.mem_of_getElem? ha)).2, h'.2.mono hs⟩⟩, h2⟩

abbrev F₀ (S : Sig) (B : Block) : Sig := addPj (E₃ S B) B.projections

theorem pjs_le {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) : (addPj (E₃ S B) ((pjs B f c).take c.fields.length)).Le (F₀ S B) :=
  ⟨fun _ h => h, fun _ h => h, fun p h => (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (by
    rw [projections_eq]
    exact List.mem_flatMap.2 ⟨f, hf, by simp only [hp, Bool.not_true]; exact List.mem_flatMap.2 ⟨c, hc, List.mem_of_mem_take h⟩⟩)) (List.mem_append_right _), fun _ h => h, rfl, Nat.le_refl _⟩

theorem wf_F₀ : SigOK (F₀ S B) := by
  refine ok_of_parts (wf₃ hB hG₁ hN) fun p hp => ?_
  rw [projections_eq] at hp
  obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
  split at hp
  · cases hp
  · rename_i hh
    have hh : f.hasProj := by simpa using hh
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    have h1 := (stage_c (struct₃ hB hG₁ hN hf hh hc).1 _ (Nat.le_refl _)).1
    exact ⟨_, h1, pjs_le hB hG₁ hN hf hh hc, List.mem_append_left _ (by rwa [List.take_of_length_le (by simp [pjs, types_length])])⟩

theorem full₀ {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) : Full (F₀ S B) B f c := by
  obtain ⟨h1, h2⟩ := struct₃ hB hG₁ hN hf hp hc
  refine ⟨h1.mono le_addPj (wf_F₀ hB hG₁ hN), fun j hj A hA => ?_, fun i hi => ⟨S.M, Nat.le_refl _, hB.ekey _ ?_⟩, h2.mono le_addPj⟩
  · obtain ⟨h3, l, hl, h4⟩ := (stage_c h1 _ (Nat.le_refl _)).2 j hj A hA
    have hs := pjs_le hB hG₁ hN hf hp hc
    exact ⟨hs.proj _ h3, l, hl, h4.mono hs⟩
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [projEqns_eq]
    exact List.mem_flatMap.2 ⟨f, hf, by simp only [hp, Bool.not_true]; exact List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩⟩

/-- The projection equations of one structure, by the number of them that are there. -/
theorem pjEqns_wf {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) : ∀ i, i ≤ c.fields.length →
    SigOK (addEq (F₀ S B) ((List.range i).map (pjEqn B f c))) ∧ ∀ q ∈ (List.range i).map (pjEqn B f c), EqnTele (addEq (F₀ S B) ((List.range i).map (pjEqn B f c))) q := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨wf_F₀ hB hG₁ hN, nofun⟩
  | succ i ih =>
    intro hi
    obtain ⟨hw, ht⟩ := ih (by omega)
    have hF := (full₀ hB hG₁ hN hf hp hc).mono le_addEq hw
    have h1 : EqnTele _ (pjEqn B f c i) := pjEqn_tele hF hi fun j hj => List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    have hs : (addEq (F₀ S B) ((List.range i).map (pjEqn B f c))).Le (addEq (F₀ S B) ((List.range (i + 1)).map (pjEqn B f c))) := by
      refine ⟨fun _ h => h, fun q h => ?_, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩
      simp only [addEq, List.range_succ, List.map_append, List.mem_append] at h ⊢
      exact h.imp_left .inl
    have hm {q : Eqn} (hq : q ∈ (List.range (i + 1)).map (pjEqn B f c)) : EqnTele (addEq (F₀ S B) ((List.range i).map (pjEqn B f c))) q := by
      rw [List.range_succ, List.map_append] at hq
      rcases List.mem_append.1 hq with hq | hq
      · exact ht q hq
      · rw [List.map_singleton] at hq; cases List.mem_singleton.1 hq; exact h1
    exact ⟨ok_addEq (wf_F₀ hB hG₁ hN) fun q hq => ⟨_, hw, hs, hm hq⟩, fun q hq => (hm hq).mono hs⟩

abbrev F₁ (S : Sig) (B : Block) : Sig := addEq (F₀ S B) (B.iotaEqns ++ B.projEqns ++ B.etaEqns)

/-- (e): each equation is typed over a well-formed part of the signature with all of them. -/
theorem block_eqn {q : Eqn} (hq : q ∈ B.iotaEqns ++ B.projEqns ++ B.etaEqns) : ∃ S', SigOK S' ∧ S'.Le (F₁ S B) ∧ EqnTele S' q := by
  rcases List.mem_append.1 hq with hq | hq
  · rcases List.mem_append.1 hq with hq | hq
    · exact ⟨_, wf₃ hB hG₁ hN, le_addPj.trans le_addEq, iota_typed hB hG₁ hN q hq⟩
    · rw [projEqns_eq] at hq
      obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
      split at hq
      · cases hq
      · rename_i hh
        have hh : f.hasProj := by simpa using hh
        obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq
        obtain ⟨h1, h2⟩ := pjEqns_wf hB hG₁ hN hf hh hc _ (Nat.le_refl _)
        refine ⟨_, h1, ⟨fun _ h => h, fun q h => ?_, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩, h2 q hq⟩
        refine (List.mem_append.1 h).elim (fun h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))) (List.mem_append_right _)
        rw [projEqns_eq]
        exact List.mem_flatMap.2 ⟨f, hf, by simp only [hh, Bool.not_true]; exact List.mem_flatMap.2 ⟨c, hc, h⟩⟩
  · rw [etaEqns_eq] at hq
    obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    split at hq
    · cases hq
    · rename_i hh
      have hh : f.hasEta := by simpa using hh
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
      exact ⟨_, wf_F₀ hB hG₁ hN, le_addEq, eta_typed (full₀ hB hG₁ hN hf (hB.eta f hf hh).1 hc)⟩

theorem wf_F₁ : SigOK (F₁ S B) := ok_addEq (wf_F₀ hB hG₁ hN) fun _ hq => block_eqn hB hG₁ hN hq

omit hG₁ hN in
theorem same_F {H : Name → Nat} {M : Nat} : (F₁ (sg H M E) B).Same (sg H M (.induct B :: E)) := by
  have hc : ∀ c, c ∈ (F₁ (sg H M E) B).consts ↔ c ∈ (sg H M (.induct B :: E)).consts := fun c => by
    show c ∈ B.recConsts ++ (B.ctorConsts ++ (B.typeConsts ++ E.consts)) ↔ c ∈ (B.typeConsts ++ B.ctorConsts ++ B.recConsts) ++ E.consts
    simp only [List.mem_append]; grind
  exact ⟨⟨fun c h => (hc c).1 h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩, ⟨fun c h => (hc c).2 h, fun _ h => h, fun _ h => h, fun _ h => h, rfl, Nat.le_refl _⟩⟩

/-- A field of a structure with projections is not above the level of the block. -/
theorem fld_level {f : Family} (hf : f ∈ B.own) (hp : f.hasProj) {c : Ctor} (hc : c ∈ f.ctors) {a : Field} (ha : a ∈ c.fields) : a.level.LE B.level := by
  have hf' : f ∈ B.fams := List.mem_append_left _ hf
  obtain ⟨j, hj⟩ := mem_fams_get hf'
  rcases ((hB.ctors j f hj c hc).univ a ha).1 with h | h
  · intro v
    have h1 : a.level.AlwaysProp := Classical.byContradiction fun h2 => (hB.proj f hf hp).2.2 ⟨h, f, hf', c, hc, a, ha, h2⟩
    rw [h1 v]; exact Nat.zero_le _
  · exact h

end

/-- Everything that a block adds is typed. -/
theorem TypedEnv.block {H : Name → Nat} {E : Env} {B : Block} {t : Nat} (hT : TypedEnv H E) (hB : BlockJ E (sg H (H (blockKey B) + 2) E) t B) (hG₁ : Good (E₁ (sg H (H (blockKey B) + 2) E) B))
    (hN : ((E₁ (sg H (H (blockKey B) + 2) E) B).consts.map (·.name)).Nodup) : TypedEnv H (.induct B :: E) := by
  have hF := same_F (H := H) (M := H (blockKey B) + 2) hB
  have hs := hF.1
  have hs₃ : (E₃ (sg H (H (blockKey B) + 2) E) B).Le (sg H (H (blockKey B) + 2) (.induct B :: E)) := (le_addPj.trans le_addEq).trans hs
  have up {S' : Sig} {c : Const} (h : ConstTyped S' c) (h' : S'.Le (sg H (H (blockKey B) + 2) (.induct B :: E))) : ConstTyped (sg H 0 (.induct B :: E)) c := h.mono h'
  refine ⟨((wf_F₁ hB hG₁ hN).same hF).at (M := 0), fun c hc => ?_, fun q hq => ?_, fun B' hB' p hp => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · exact up (types_typed hB c hc) le_cons
        · exact up (ctors_typed hB hG₁ c hc) ((le₁₃ hB hG₁ hN).trans hs₃)
      · exact up (recs_typed hB hG₁ hN c hc) (le_axs.trans hs₃)
    · exact (hT.const c hc).mono le_cons
  · rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨S', _, h2, h3⟩ := block_eqn hB hG₁ hN hq
      have h4 := h3.mono (h2.trans hs)
      have h5 : H (blockKey B) + 2 = H (eqnName q) + 2 := hB.ekey q hq
      rwa [h5] at h4
    · exact (hT.eqn q hq).mono le_cons
  · cases hB' with
    | tail _ h => exact let ⟨f, C, l, h⟩ := hT.proj B' h p hp; ⟨f, C, l, h.mono le_cons⟩
    | head =>
      rw [projections_eq] at hp
      obtain ⟨f, hf, hp⟩ := List.mem_flatMap.1 hp
      split at hp
      · cases hp
      · rename_i hh
        have hh : f.hasProj := by simpa using hh
        obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
        simp only [pjs, List.getElem?_mapIdx, Option.map_eq_some_iff] at hi
        obtain ⟨A, hA, rfl⟩ := hi
        have hl : i < c.fields.length := by have := (List.getElem?_eq_some_iff.1 hA).1; rwa [types_length] at this
        have hF := full₀ hB hG₁ hN hf hh hc
        obtain ⟨A', hA', hw, h⟩ := fam_typed hF.toStruct (List.getElem?_eq_getElem hl) fun j hj => hF.below j (by omega)
        cases hA.symm.trans hA'
        have h5 : H (blockKey B) + 2 = pjH H f.name := hB.pkey f hf hh (pj B f c i A) rfl
        have h6 : ProjTyped (sg H (H (blockKey B) + 2) (.induct B :: E)) B (pj B f c i A) f (fam f c i A) _ :=
          ProjTyped.mono (le_addEq.trans hs) ⟨⟨hf, hF.own, (hB.proj f hf hh).2.1⟩, rfl, rfl, rfl, hF.dom, by simpa [pj] using h, fld_level hB hG₁ hN hf hh hc (List.getElem_mem hl), hw⟩
        rw [h5] at h6
        exact ⟨f, _, _, h6⟩
end TE
