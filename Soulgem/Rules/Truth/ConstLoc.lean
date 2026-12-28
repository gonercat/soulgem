module

public import Soulgem.Rules.Truth.BlockLoc
public import Soulgem.Rules.TStage

/-! Scoping of the generated constants and equations. -/

@[expose] public section

set_option autoImplicit false

namespace OwnTheory

open LeanRules
open Lean (Name)

universe u

/-- `C₂` allows the types and the constructors of the block, too. -/
structure CtorNames (C₂ : Name → Nat → Prop) (B : Block) : Prop where
  own : ∀ f ∈ B.own, ∀ c ∈ f.ctors, C₂ c.name B.univs

section
variable {C C' C₂ : Name → Nat → Prop} {B : Block} (h : BlockLoc.{u} C C' B)
include h

theorem at_loc {f : Family} (hf : f ∈ B.fams) : Loc.{u} C' B.univs B.params.length (f.at B f.name) := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨h1, h2⟩ := h.own f hf
    rw [Family.at, h1]
    refine loc_apps.2 ⟨⟨?_, Level.params_scoped⟩, loc_vars (Nat.le_refl _)⟩
    simpa [Level.params] using h2
  · obtain ⟨ls, Ds, h1, h2, h3, h4, _⟩ := h.nested f hf
    rw [Family.at, h1]
    exact loc_apps.2 ⟨⟨h2, h3⟩, h4⟩

theorem atCtor_loc (h2 : ∀ c m, C' c m → C₂ c m) (hc : CtorNames C₂ B) {f : Family} (hf : f ∈ B.fams) {c : Ctor}
    (hcf : c ∈ f.ctors) : Loc.{u} C₂ B.univs B.params.length (f.at B c.name) := by
  rcases List.mem_append.1 hf with hf | hf
  · rw [Family.at, (h.own f hf).1]
    refine loc_apps.2 ⟨⟨?_, Level.params_scoped⟩, loc_vars (Nat.le_refl _)⟩
    simpa [Level.params] using hc.own f hf c hcf
  · obtain ⟨ls, Ds, h1, _, h3, h4, h5⟩ := h.nested f hf
    rw [Family.at, h1]
    exact loc_apps.2 ⟨⟨h2 _ _ (h.sub _ _ (h5 c hcf)), h3⟩, fun D hD => (h4 D hD).mono h2 (Nat.le_refl _)⟩

theorem close_loc {A : Term} {p : Nat} (hA : Loc.{u} C B.univs (B.params.length + B.fams.length + p) A) :
    Loc.{u} C' B.univs (B.params.length + p) (B.close p A) := by
  refine loc_subst (hA.mono h.sub (Nat.le_refl _)) fun i hi => ?_
  split
  · exact show i < _ by omega
  · split
    · rename_i f hf
      split
      · exact loc_shift0.2 (at_loc h (List.mem_of_getElem? hf))
      · exact show i - _ < _ by omega
    · rename_i hn
      have := List.getElem?_eq_none_iff.1 hn
      exact show i - _ < _ by omega

omit h in
theorem types_length {c : Ctor} : (B.types c).length = c.fields.length := by
  simp only [Block.types, List.length_mapIdx]

theorem types_loc {f : Family} (hf : f ∈ B.fams) {c : Ctor} (hc : c ∈ f.ctors) :
    LocTele.{u} C' B.univs B.params.length (B.types c) := by
  refine locTele_iff.2 fun p A hA => ?_
  simp only [Block.types, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
  obtain ⟨a, ha, rfl⟩ := hA
  exact close_loc h (h.field f hf c hc p a ha)

theorem typeConst_loc {f : Family} (hf : f ∈ B.own) : Loc.{u} C B.univs 0 (Term.pis B.params (B.famType f)) :=
  loc_pis.2 ⟨h.params, loc_pis.2 ⟨by rw [Nat.zero_add]; exact h.indices f (List.mem_append_left _ hf), h.level⟩⟩

theorem ctorConst_loc {f : Family} (hf : f ∈ B.fams) {c : Ctor} (hc : c ∈ f.ctors) :
    Loc.{u} C' B.univs 0 (Term.pis B.params (B.ctorType f c)) := by
  refine loc_pis.2 ⟨h.params.mono h.sub (Nat.le_refl _), loc_pis.2 ⟨by rw [Nat.zero_add]; exact types_loc h hf hc, ?_⟩⟩
  rw [types_length, Nat.zero_add]
  exact loc_apps.2 ⟨loc_shift0.2 (at_loc h hf), fun i hi => (h.idx f hf c hc i hi).mono h.sub (Nat.le_refl _)⟩

/-! ### Recursors -/

variable (h2 : ∀ c m, C' c m → C₂ c m) (hcn : CtorNames C₂ B)

omit h in
theorem loc_up {t : Term} {n m k : Nat} (h2 : ∀ c m, C' c m → C₂ c m) (hnm : n ≤ m) (ht : Loc.{u} C' n k t) : Loc.{u} C₂ m k t := by
  have hs {l : Level} (hl : l.Scoped n) : l.Scoped m := by
    induction l with
    | zero => trivial
    | succ l ih => exact ih hl
    | max a b iha ihb | imax a b iha ihb => exact ⟨iha hl.1, ihb hl.2⟩
    | param i => exact Nat.lt_of_lt_of_le hl hnm
  induction t generalizing k with
  | var i => exact ht
  | sort l => exact hs ht
  | const c ls => exact ⟨h2 _ _ ht.1, fun l hl => hs (ht.2 l hl)⟩
  | app f a ihf iha => exact ⟨ihf ht.1, iha ht.2⟩
  | lam A b ihA ihb | pi A b ihA ihb => exact ⟨ihA ht.1, ihb ht.2⟩
  | letE A e b ihA ihe ihb => exact ⟨ihA ht.1, ihe ht.2.1, ihb ht.2.2⟩
  | proj _ _ s ih => exact ⟨ht.1.imp fun m => h2 _ m, ih ht.2⟩
  | lit l => exact ⟨fun M I I' hI => ht.1 M I I' fun c m hc => hI c m (h2 c m hc), fun M I hI => ht.2 M I fun c hc => hI c (h2 c _ hc)⟩

omit h in
theorem locTele_up {Δ : Tele} {n m k : Nat} (h2 : ∀ c m, C' c m → C₂ c m) (hnm : n ≤ m) (ht : LocTele.{u} C' n k Δ) :
    LocTele.{u} C₂ m k Δ :=
  locTele_iff.2 fun i A hA => loc_up h2 hnm (locTele_iff.1 ht i A hA)

omit h in
theorem univs_le : B.univs ≤ B.recUnivs := by unfold Block.recUnivs; split <;> omega

omit h in
theorem motiveLevel_scoped : B.motiveLevel.Scoped B.recUnivs := by
  unfold Block.motiveLevel Block.recUnivs; split
  · exact Nat.lt_succ_self _
  · trivial

omit h in
theorem motives_length : B.motives.length = B.fams.length := by simp only [Block.motives, List.length_mapIdx]
omit h in
theorem minors_length : B.minors.length = B.allCtors.length := by simp only [Block.minors, List.length_mapIdx]

omit h in
theorem mem_allCtors {q j : Nat} {f : Family} {c : Ctor} (hq : B.allCtors[q]? = some (j, f, c)) :
    f ∈ B.fams ∧ c ∈ f.ctors ∧ j < B.fams.length :=
  let ⟨h1, _, h2, _⟩ := allCtors_get.1 hq
  ⟨List.mem_of_getElem? h1, List.mem_of_getElem? h2, (List.getElem?_eq_some_iff.1 h1).1⟩

include h2 in
theorem motives_loc : LocTele.{u} C₂ B.recUnivs B.params.length B.motives := by
  refine locTele_iff.2 fun j A hA => ?_
  simp only [Block.motives, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
  obtain ⟨f, hf, rfl⟩ := hA
  have hf := List.mem_of_getElem? hf
  refine loc_pis.2 ⟨locTele_append.2 ⟨(locTele_shift (Nat.zero_le _)).2 ?_, ?_, trivial⟩, motiveLevel_scoped⟩
  · exact locTele_up (fun c m hc => h2 c m (h.sub c m hc)) univs_le (h.indices f hf)
  · refine loc_apps.2 ⟨?_, loc_vars (by rw [shift_length]; omega)⟩
    rw [shift_length, Nat.add_assoc]
    exact loc_shift0.2 (loc_up h2 univs_le (at_loc h hf))

omit h in
theorem move_loc {X K p s e k : Nat} {t : Term} {n : Nat} (hp : p ≤ K) (ht : Loc.{u} C₂ n (k + p + e) t) :
    Loc.{u} C₂ n (k + X + K + s + e) (Block.move X K p s e t) := by
  rw [Block.move, show k + X + K + s + e = (k + X + p + e) + (K - p + s) by omega, loc_shift (by omega),
    show k + X + p + e = (k + p + e) + X by omega, loc_shift (by omega)]
  exact ht

omit h in
theorem locTele_move {X K p s k : Nat} {γ : Tele} {n : Nat} (hp : p ≤ K) (ht : LocTele.{u} C₂ n (k + p) γ) :
    LocTele.{u} C₂ n (k + X + K + s) (γ.mapIdx fun e t => Block.move X K p s e t) := by
  refine locTele_iff.2 fun e A hA => ?_
  simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
  obtain ⟨A, hA, rfl⟩ := hA
  exact move_loc hp (locTele_iff.1 ht e A hA)

include h2 hcn in
theorem minor_loc {q j : Nat} {f : Family} {c : Ctor} (hf : f ∈ B.fams) (hc : c ∈ f.ctors) (hj : j < B.fams.length) :
    Loc.{u} C₂ B.recUnivs (B.params.length + B.fams.length + q) (B.minor q j f c) := by
  have hsub := fun c m hc => h2 c m (h.sub c m hc)
  refine loc_pis.2 ⟨locTele_append.2 ⟨?_, locTele_iff.2 fun s A hA => ?_⟩, ?_⟩
  · rw [Nat.add_assoc]
    exact (locTele_shift (Nat.zero_le _)).2 (locTele_up h2 univs_le (types_loc h hf hc))
  · simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
    obtain ⟨⟨p, γ, j', is⟩, hs, rfl⟩ := hA
    obtain ⟨a, ha, hr⟩ := mem_recs.1 (List.mem_of_getElem? hs)
    obtain ⟨h3, h4, h5⟩ := h.recur f hf c hc p a ha γ j' is hr
    have hp := (List.getElem?_eq_some_iff.1 ha).1
    rw [shift_length, types_length, show B.params.length + B.fams.length + q + c.fields.length + s =
      B.params.length + (B.fams.length + q) + c.fields.length + s by omega]
    refine loc_pis.2 ⟨locTele_move (Nat.le_of_lt hp) (locTele_up hsub univs_le h4), loc_apps.2 ⟨?_, fun t ht => ?_⟩⟩
    · rw [List.length_mapIdx]; simp only [Loc]; omega
    · rw [List.length_mapIdx]
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
        exact move_loc (Nat.le_of_lt hp) (loc_up hsub univs_le (h5 i hi))
      · cases List.mem_singleton.1 ht
        exact loc_apps.2 ⟨by simp only [Loc]; omega, loc_vars (by omega)⟩
  · simp only [List.length_append, shift_length, types_length, List.length_mapIdx]
    refine loc_apps.2 ⟨by simp only [Loc]; omega, fun t ht => ?_⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      have := move_loc (X := B.fams.length + q) (s := c.recs.length) (e := 0) (Nat.le_refl c.fields.length)
        (loc_up hsub univs_le (h.idx f hf c hc i hi))
      exact this.mono (fun _ _ h => h) (by omega)
    · cases List.mem_singleton.1 ht
      refine loc_apps.2 ⟨?_, loc_vars (by omega)⟩
      rw [show B.params.length + B.fams.length + q + (c.fields.length + c.recs.length) =
        B.params.length + (B.fams.length + q + c.fields.length + c.recs.length) by omega]
      exact loc_shift0.2 (loc_up (fun _ _ h => h) univs_le (atCtor_loc h h2 hcn hf hc))

include h2 hcn in
theorem recPrefix_loc : LocTele.{u} C₂ B.recUnivs 0 B.recPrefix := by
  have hsub := fun c m hc => h2 c m (h.sub c m hc)
  refine locTele_append.2 ⟨locTele_append.2 ⟨locTele_up hsub univs_le h.params, ?_⟩, ?_⟩
  · rw [Nat.zero_add]; exact motives_loc h h2
  · rw [Nat.zero_add, List.length_append, motives_length]
    refine locTele_iff.2 fun q A hA => ?_
    simp only [Block.minors, List.getElem?_mapIdx, Option.map_eq_some_iff] at hA
    obtain ⟨⟨j, f, c⟩, hq, rfl⟩ := hA
    obtain ⟨h3, h4, h5⟩ := mem_allCtors hq
    exact minor_loc h h2 hcn h3 h4 h5

omit h in
theorem recPrefix_length : B.recPrefix.length = B.params.length + (B.fams.length + B.minors.length) := by
  simp only [Block.recPrefix, List.length_append, motives_length]; omega

omit h in
theorem motiveFirst_loc {C : Name → Nat → Prop} {k : Nat} {t : Term} (ht : Loc.{u} C B.recUnivs k t) :
    Loc.{u} C B.recUnivs k (B.motiveFirst t) := by
  unfold Block.motiveFirst; unfold Block.recUnivs at ht ⊢; split
  · rename_i hl
    rw [ite_eq_left hl] at ht
    refine loc_instL ht (by simp) fun l hl => ?_
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      exact Nat.succ_lt_succ (List.mem_range.1 hi)
    · cases List.mem_singleton.1 hl; exact Nat.succ_pos _
  · rename_i hl; rwa [ite_eq_right hl] at ht

include h2 hcn in
theorem recConst_loc {k : Const} (hk : k ∈ B.recConsts) : k.univs = B.recUnivs ∧ Loc.{u} C₂ B.recUnivs 0 k.type := by
  have hsub := fun c m hc => h2 c m (h.sub c m hc)
  simp only [Block.recConsts, List.mem_mapIdx] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  have hf := List.getElem_mem hj
  refine ⟨rfl, motiveFirst_loc (loc_pis.2 ⟨locTele_append.2 ⟨locTele_append.2 ⟨recPrefix_loc h h2 hcn, ?_⟩, ?_, trivial⟩, ?_⟩)⟩
  · rw [Nat.zero_add, recPrefix_length]
    exact (locTele_shift (Nat.zero_le _)).2 (locTele_up hsub univs_le (h.indices _ hf))
  · rw [List.length_append, recPrefix_length, shift_length]
    refine loc_apps.2 ⟨?_, loc_vars (by omega)⟩
    rw [show 0 + (B.params.length + (B.fams.length + B.minors.length) + B.fams[j].indices.length) =
      B.params.length + (B.fams.length + B.minors.length + B.fams[j].indices.length) by omega]
    exact loc_shift0.2 (loc_up h2 univs_le (at_loc h hf))
  · simp only [List.length_append, recPrefix_length, shift_length, List.length_singleton]
    exact loc_apps.2 ⟨by simp only [Loc]; omega, loc_vars (by omega)⟩

/-! ### Equations -/

variable {C₃ : Name → Nat → Prop} (h3 : ∀ c m, C₂ c m → C₃ c m)
  (hrn : ∀ j, j < B.fams.length → C₃ (B.recName j) B.recUnivs)

include h2 hcn h3 hrn in
theorem iota_loc {q : Eqn} (hq : q ∈ B.iotaEqns) : q.univs = B.recUnivs ∧ Loc.{u} C₃ B.recUnivs 0 q.lhs ∧
    Loc.{u} C₃ B.recUnivs 0 q.rhs := by
  have hsub := fun c m hc => h2 c m (h.sub c m hc)
  have hsub' := fun c m hc => h3 c m (hsub c m hc)
  simp only [Block.iotaEqns, List.mem_mapIdx] at hq
  obtain ⟨i, hi, rfl⟩ := hq
  have hq := List.getElem?_eq_getElem hi
  generalize B.allCtors[i] = x at hq ⊢
  obtain ⟨j, f, c⟩ := x
  obtain ⟨hf, hc, hj⟩ := mem_allCtors hq
  dsimp only
  have hi' : i < B.minors.length := by rw [minors_length]; exact hi
  have hΘ : LocTele.{u} C₃ B.recUnivs 0 (B.recPrefix ++ Tele.shift (B.types c) (B.fams.length + B.minors.length) 0) := by
    refine locTele_append.2 ⟨locTele_up h3 (Nat.le_refl _) (recPrefix_loc h h2 hcn), ?_⟩
    rw [Nat.zero_add, recPrefix_length]
    exact (locTele_shift (Nat.zero_le _)).2 (locTele_up (fun c m hc => h3 c m (h2 c m hc)) univs_le (types_loc h hf hc))
  have hlen : 0 + (B.recPrefix ++ Tele.shift (B.types c) (B.fams.length + B.minors.length) 0).length =
      B.params.length + (B.fams.length + B.minors.length) + c.fields.length := by
    simp only [List.length_append, recPrefix_length, shift_length, types_length]; omega
  have hrec {j e k : Nat} {as : List Term} (hj : j < B.fams.length)
      (hk : B.params.length + (B.fams.length + B.minors.length) + e ≤ k) (has : ∀ a ∈ as, Loc.{u} C₃ B.recUnivs k a) :
      Loc.{u} C₃ B.recUnivs k (Term.apps (.const (B.recName j) B.recLevels)
        (vars (B.params.length + (B.fams.length + B.minors.length)) e ++ as)) :=
    loc_apps.2 ⟨⟨TE.recLevels_ok.1 ▸ hrn j hj, TE.recLevels_ok.2⟩, fun a ha =>
      (List.mem_append.1 ha).elim (loc_vars hk a) (has a)⟩
  refine ⟨rfl, motiveFirst_loc (loc_lams.2 ⟨hΘ, ?_⟩), motiveFirst_loc (loc_lams.2 ⟨hΘ, ?_⟩)⟩ <;> rw [hlen]
  · refine hrec hj (Nat.le_refl _) fun a ha => ?_
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
      rw [show B.params.length + (B.fams.length + B.minors.length) + c.fields.length =
        B.params.length + c.fields.length + (B.fams.length + B.minors.length) by omega]
      exact (loc_shift (Nat.le_add_left _ _)).2 (loc_up hsub' univs_le (h.idx f hf c hc t ht))
    · cases List.mem_singleton.1 ha
      refine loc_apps.2 ⟨?_, loc_vars (by omega)⟩
      rw [Nat.add_assoc]
      exact loc_shift0.2 (loc_up h3 univs_le (atCtor_loc h h2 hcn hf hc))
  · refine loc_apps.2 ⟨by simp only [Loc]; omega, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact loc_vars (by omega) a ha
    · obtain ⟨⟨p, γ, j', is⟩, hs, rfl⟩ := List.mem_map.1 ha
      obtain ⟨a, ha, hr⟩ := mem_recs.1 hs
      obtain ⟨h5, h6, h7⟩ := h.recur f hf c hc p a ha γ j' is hr
      have hp := (List.getElem?_eq_some_iff.1 ha).1
      refine loc_lams.2 ⟨locTele_move (s := 0) (Nat.le_of_lt hp) (locTele_up hsub' univs_le h6), ?_⟩
      rw [List.length_mapIdx]
      refine hrec h5 (by omega) fun a ha => ?_
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        exact move_loc (s := 0) (Nat.le_of_lt hp) (loc_up hsub' univs_le (h7 i hi))
      · cases List.mem_singleton.1 ha
        exact loc_apps.2 ⟨by simp only [Loc]; omega, loc_vars (by omega)⟩

theorem projType_loc {f : Family} (hf : f ∈ B.own) {c : Ctor} (hc : c ∈ f.ctors) {i : Nat} {A : Term} (hA : (B.types c)[i]? = some A) :
    Loc.{u} C' B.univs 0 (.lams (B.params ++ [f.at B f.name]) (A.subst fun v => if v < i then .proj f.name (i - 1 - v) (.var 0) else .var (v - i + 1))) := by
  have hf' := List.mem_append_left B.nested hf
  refine loc_lams.2 ⟨locTele_append.2 ⟨h.params.mono h.sub (Nat.le_refl _), ?_, trivial⟩, ?_⟩
  · rw [Nat.zero_add]; exact at_loc h hf'
  · have := locTele_iff.1 (types_loc h hf' hc) i _ hA
    simp only [List.length_append, List.length_singleton]
    refine loc_subst this fun v hv => ?_
    split
    · exact ⟨⟨_, (h.own f hf).2⟩, Nat.succ_pos _⟩
    · simp only [Loc]; omega

theorem projection_loc {p : Projection} (hp : p ∈ B.projections) : p.univs = B.univs ∧
    Loc.{u} C' B.univs 0 p.type ∧ ∃ f ∈ B.own, p.typeName = f.name := by
  simp only [Block.projections, List.mem_flatMap] at hp
  obtain ⟨f, hf, hp⟩ := hp
  split at hp
  · cases hp
  · obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hp
    exact ⟨rfl, projType_loc h hf hc (List.getElem?_eq_getElem hi), f, hf, rfl⟩

theorem proof_loc {p : ProofProjection} (hp : p ∈ B.proofProjections) : p.univs = B.univs ∧
    Loc.{u} C' B.univs 0 p.type ∧ ∃ f ∈ B.own, p.typeName = f.name := by
  simp only [Block.proofProjections, List.mem_flatMap] at hp
  obtain ⟨f, hf, hp⟩ := hp
  split at hp
  · cases hp
  · obtain ⟨c, hc, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hp
    exact ⟨rfl, projType_loc h hf hc (List.getElem?_eq_getElem hi), f, hf, rfl⟩

include h2 hcn in
theorem projEqn_loc {q : Eqn} (hq : q ∈ B.projEqns ++ B.etaEqns) : q.univs = B.univs ∧ Loc.{u} C₂ B.univs 0 q.lhs ∧
    Loc.{u} C₂ B.univs 0 q.rhs := by
  have hps := h.params.mono (fun c m hc => h2 c m (h.sub c m hc)) (Nat.le_refl _)
  rcases List.mem_append.1 hq with hq | hq
  · simp only [Block.projEqns, List.mem_flatMap] at hq
    obtain ⟨f, hf, hq⟩ := hq
    split at hq
    · cases hq
    · obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      have hi := List.mem_range.1 hi
      have hf' := List.mem_append_left B.nested hf
      have hΘ : LocTele.{u} C₂ B.univs 0 (B.params ++ B.types c) :=
        locTele_append.2 ⟨hps, by rw [Nat.zero_add]; exact (types_loc h hf' hc).mono h2 (Nat.le_refl _)⟩
      refine ⟨rfl, loc_lams.2 ⟨hΘ, ?_⟩, loc_lams.2 ⟨hΘ, ?_⟩⟩ <;>
        simp only [List.length_append, types_length, Nat.zero_add]
      · exact ⟨⟨_, h2 _ _ (h.own f hf).2⟩, loc_apps.2 ⟨loc_shift0.2 (atCtor_loc h h2 hcn hf' hc), loc_vars (by omega)⟩⟩
      · simp only [Loc]; omega
  · simp only [Block.etaEqns, List.mem_flatMap] at hq
    obtain ⟨f, hf, hq⟩ := hq
    split at hq
    · cases hq
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
      have hf' := List.mem_append_left B.nested hf
      have hΘ : LocTele.{u} C₂ B.univs 0 (B.params ++ [f.at B f.name]) :=
        locTele_append.2 ⟨hps, by rw [Nat.zero_add]; exact (at_loc h hf').mono h2 (Nat.le_refl _), trivial⟩
      refine ⟨rfl, loc_lams.2 ⟨hΘ, ?_⟩, loc_lams.2 ⟨hΘ, ?_⟩⟩ <;>
        simp only [List.length_append, List.length_singleton, Nat.zero_add]
      · exact Nat.succ_pos _
      · refine loc_apps.2 ⟨loc_shift0.2 (atCtor_loc h h2 hcn hf' hc), fun a ha => ?_⟩
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
        exact ⟨⟨_, h2 _ _ (h.own f hf).2⟩, Nat.succ_pos _⟩

end
end OwnTheory
