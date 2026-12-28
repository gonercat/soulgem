module

public import Soulgem.Checker.Blocks.RecFlags
public import Soulgem.Checker.Blocks.RecNum
public import Soulgem.Checker.Blocks.BlkJoin
public import Soulgem.Theory.Blocks.RecUndo

@[expose] public section

namespace Soulgem

section
variable {ps : List Name} {us : List RawLevel} (hl : us.length = ps.length) (W : Whole ps us) {a c : RawLevel}
include hl W

theorem level_le (ha : a.levelsIn ps = true) (hc : c.levelsIn ps = true) : LeIn ps a c ↔ LevelLe (a.subst ps us) (c.subst ps us) := by
  constructor
  · intro h v
    have h1 : ∀ p ∈ ps, ((RawLevel.param p).subst ps us).at v = ownValue ps (fun i => ((us.getD i .zero).at v)) p := fun p hp => by
      have : ps.idxOf p < us.length := hl ▸ List.idxOf_lt_length_of_mem hp
      simp [ownValue, hp, RawLevel.subst, this]
    rw [RawLevel.at_whole h1 ha, RawLevel.at_whole h1 hc]; exact h _
  · intro h ν
    obtain ⟨v', h1⟩ := W (ownValue ps ν)
    rw [← RawLevel.at_whole h1 ha, ← RawLevel.at_whole h1 hc]; exact h v'

theorem level_zero (ha : a.levelsIn ps = true) : ZeroIn ps a ↔ LevelEq (a.subst ps us) .zero := by
  have h := level_le hl W (c := .zero) ha rfl
  exact ⟨fun h1 => R.Blk.LevelLe.zero (h.mp fun ν => Nat.le_of_eq (h1 ν)), fun h1 ν => Nat.le_zero.mp (h.mpr (R.Blk.LevelEq.le_zero h1) ν)⟩

theorem one_le (ha : a.levelsIn ps = true) (h : LevelLe (.succ .zero) (a.subst ps us)) : LeIn ps (.succ .zero) a :=
  (level_le hl W (a := .succ .zero) rfl ha).mpr h

end

theorem inVars_bvar {ps : List Name} {ls : List RawLevel} {r : Nat → Nat} {Γ : List Tree} {i d : Nat} {A : Tree} (h : Γ[d]? = some A) (hi : i = Γ.length - 1 - d) :
    (Tree.bvar i).inVars ps ls r Γ = .atom (r d) (A.inVars ps ls r (Γ.take d)) := by
  subst hi
  simp [Tree.inVars, Tree.within, Tree.instL, Tree.close, atomAt, vars_get Γ h]

namespace R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {us : List RawLevel} {I q z p e : Nat} {m M : Mem} {G : Ghost}
  {T : Nat → Option Tree} {b : Nat → Nat} {r : RawBlock}

def fieldLv (T : Nat → Option Tree) (b : Nat → Nat) (q s c j : Nat) : RawLevel := lvAt T (b (b (ownCtor b q s c + 1) + 2 * j + 1))

structure CtorAt (T : Nat → Option Tree) (b : Nat → Nat) (q s c : Nat) (C : RCtor) : Prop where
  length : C.fields.length = b (ownCtor b q s c)
  nodup : (C.fields.map Prod.fst).Nodup
  level : ∀ (j : Nat) y, C.fields[j]? = some y → y.2 = fieldLv T b q s c j
  target : ∀ (j : Nat) y (i : Nat), C.fields[j]? = some y → (argsOf (b (ownType b q s + 1)) (tmAt T (b (ownCtor b q s c + 3))))[i]? =
    some (.bvar (b (ownCtor b q s c) - 1 - j)) → Tree.atom y.1.1 y.1.2 ∈ C.targets

theorem open_at {s : Nat} {R : RType} (h : ((skelAt T b q).open_ (b := r)).types[s]? = some R) : s < b (q + 3) ∧
    R.indices.length = b (ownType b q s + 1) ∧ R.ctors.length = b (ownType b q s + 3) ∧ ∀ (c : Nat) C, R.ctors[c]? = some C → CtorAt T b q s c C := by
  simp only [DSkel.open_, DSkel.skel, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff, Nat.zero_add] at h
  obtain ⟨_, ⟨Cs, h1, rfl⟩, rfl⟩ := h
  simp only [skelAt, eachCtor, List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at h1
  obtain ⟨_, ⟨hs, rfl⟩, rfl⟩ := h1
  refine ⟨hs, by simp [withLevels, skelAt, hs, tele_len, ownType, List.getD_eq_getElem?_getD], by simp [ownType], fun c C hC => ?_⟩
  simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff, Nat.zero_add] at hC
  obtain ⟨_, ⟨C₀, h2, rfl⟩, rfl⟩ := hC
  simp only [Option.map_eq_some_iff, List.getElem?_eq_some_iff, List.length_range, List.getElem_range] at h2
  obtain ⟨_, ⟨hc, rfl⟩, rfl⟩ := h2
  have hv : (((skelAt T b q).levels[s]?).bind (·[c]?)).getD ([]) = levelsAt T b (ownCtor b q s c) := by
    rw [show ((skelAt T b q).levels[s]?).bind (·[c]?) = _ from eachCtor_at (fun _ => levelsAt T b) hs hc]; rfl
  simp only [hv]
  have field {j : Nat} {y} (hy : (withLevels r.params (selfLevels r.params) (newVars r.params (selfLevels r.params) (2 * ·) ((skelAt T b q).base.map Prod.fst)
      (ctorAt T b (b (ownType b q s + 1)) (ownCtor b q s c)).fields) (levelsAt T b (ownCtor b q s c)))[j]? = some y) : j < b (ownCtor b q s c) ∧
      y.2 = fieldLv T b q s c j ∧ y.1 = (2 * (((skelAt T b q).base.map Prod.fst).length + j), (tmAt T (b (b (ownCtor b q s c + 1) + 2 * j))).inVars r.params
        (selfLevels r.params) (2 * ·) ((skelAt T b q).base.map Prod.fst ++ (ctorAt T b (b (ownType b q s + 1)) (ownCtor b q s c)).fields.take j)) := by
    simp only [withLevels, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff, Nat.zero_add] at hy
    obtain ⟨_, ⟨x, h3, rfl⟩, rfl⟩ := hy
    have hj : j < b (ownCtor b q s c) := by
      have := (List.getElem?_eq_some_iff.mp h3).1
      rwa [newVars_length, ctorAt_length] at this
    rw [newVars_get _ _ (ctor_field hj)] at h3
    cases h3
    refine ⟨hj, ?_, rfl⟩
    simp only [RawLevel.subst_self, levelsAt, List.getD_eq_getElem?_getD, List.getElem?_map, teleAt_get hj, Option.map_some, Option.getD_some]; rfl
  refine ⟨by simp [withLevels, DCtor.inVars, ctorAt_length, ownCtor, ownType], ?_, fun j y hy => (field hy).2.1, fun j y i hy hi => ?_⟩
  · simp only [DCtor.inVars, withLevels_fst]
    exact newVars_nodup double_inj _ _
  · obtain ⟨hj, -, e1⟩ := field hy
    refine List.mem_map.mpr ⟨_, List.mem_of_getElem? hi, ?_⟩
    have h4 : ((skelAt T b q).base.map Prod.fst ++ (ctorAt T b (b (ownType b q s + 1)) (ownCtor b q s c)).fields)[((skelAt T b q).base.map Prod.fst).length + j]? =
        some (tmAt T (b (b (ownCtor b q s c + 1) + 2 * j))) := by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact ctor_field hj
    refine (inVars_bvar h4 ?_).trans ?_
    · rw [List.length_append, ctorAt_length]; omega
    · rw [List.take_length_add_append, e1]

theorem open_types : ((skelAt T b q).open_ (b := r)).types.length = b (q + 3) := by simp [DSkel.open_, DSkel.skel, skelAt, eachCtor]

theorem open_level : ((skelAt T b q).open_ (b := r)).level = lvAt T (b (q + 5)) := RawLevel.subst_self _ _

theorem open_eta {s : Nat} (hs : s < b (q + 3)) : ((skelAt T b q).open_ (b := r)).eta.getD s false = decide (b (ownType b q s + 5) ≠ 0) := by
  simp only [DSkel.open_, DSkel.skel, skelAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some, ownType]
  exact decide_eq_decide.mpr Iff.rfl

theorem open_noInsts (h : b (q + 6) = 0) : ((skelAt T b q).open_ (b := r)).insts = [] := by simp [DSkel.open_, DSkel.skel, skelAt, h]

section
variable (S : BlockSays B r.params us I T b q m G) (hO : Due B m G I) (h0 : T noBound = none) (hl : us.length = r.params.length)
  (W : Whole r.params us) (V : LevSays r.params us T b q z p)

include V in
theorem low (hz : z = 1) : p = 0 :=
  Classical.byContradiction fun hp => Nat.not_succ_le_zero 0 ((V.one hp fun _ => 0).trans (LevelEq.le_zero (V.zero.mp hz) _))

include S h0 in
theorem block_level : b (q + 5) ≠ noBound ∧ (lvAt T (b (q + 5))).levelsIn r.params = true := by
  obtain ⟨l, h1, h2⟩ := S.level
  exact ⟨fun e => (by rw [e, h0] at h1; cases h1), by simpa [lvAt, h1] using h2⟩

include S in
theorem own_ctor {s c : Nat} (hs : s < b (q + 3)) (hc : c < b (ownType b q s + 3)) : ∃ place, CtorSays B r.params us I T b q place (b (q + 3)) s
    (b (ownType b q s + 1)) (b (q + 8)) (b (q + 5)) (ownCtor b q s c) (baseAt T b q) m G := by
  have h1 := S.own
  · exact ⟨_, h1 s hs c hc⟩

include S hO h0

theorem field_level {s c j : Nat} (hs : s < b (q + 3)) (hc : c < b (ownType b q s + 3)) (hj : j < b (ownCtor b q s c)) :
    (fieldLv T b q s c j).levelsIn r.params = true ∧
      (IsZero r.params us T (b (q + 5)) ∨ LevelLe ((fieldLv T b q s c j).subst r.params us) ((lvAt T (b (q + 5))).subst r.params us)) := by
  obtain ⟨_, h1⟩ := own_ctor S hs hc
  have h2 := h1.tele j _ (teleAt_get hj)
  exact ⟨(h2.1.2.1 hO).1, h2.2 hO (block_level S h0).1⟩

include V

theorem fields_small {s c : Nat} (hs : s < b (q + 3)) (hc : c < b (ownType b q s + 3)) {j : Nat} (hj : j < b (ownCtor b q s c))
    (h : z = 1 → markAt b q s c = 0 ∨ b (markAt b q s c + j) = 0) : LevelLe ((fieldLv T b q s c j).subst r.params us) ((lvAt T (b (q + 5))).subst r.params us) := by
  by_cases hz : z = 1
  · have h1 : IsZero r.params us T _ := (V.marks (low V hz) s hs c hc).proof j hj (h hz)
    exact fun v => le_of_eq_of_le (h1 v) (Nat.zero_le _)
  · exact (field_level S hO h0 hs hc hj).2.resolve_left (mt V.zero.mpr hz)

omit S hO h0 in
theorem field_large {s c : Nat} (hs : s < b (q + 3)) (hc : c < b (ownType b q s + 3)) (hz : z = 1) (hw : markAt b q s c ≠ 0) :
    ∃ j < b (ownCtor b q s c), ¬ LevelLe ((fieldLv T b q s c j).subst r.params us) ((lvAt T (b (q + 5))).subst r.params us) := by
  obtain ⟨h1, h2⟩ := (V.marks (low V hz) s hs c hc).data hw
  exact ⟨_, h1, fun h => h2 (LevelLe.zero fun v => (h v).trans (LevelEq.le_zero (V.zero.mp hz) v))⟩

include hl W

theorem below_iff {s c j : Nat} (hs : s < b (q + 3)) (hc : c < b (ownType b q s + 3)) (hj : j < b (ownCtor b q s c)) {l : RawLevel} (h : l = fieldLv T b q s c j) :
    ((skelAt T b q).open_ (b := r)).Below l ↔ LevelLe ((fieldLv T b q s c j).subst r.params us) ((lvAt T (b (q + 5))).subst r.params us) := by
  subst h
  rw [← level_le hl W (field_level S hO h0 hs hc hj).1 (block_level S h0).2, Skel.Below, open_level]
  exact Iff.rfl

theorem zero_iff : ZeroIn r.params ((skelAt T b q).open_ (b := r)).level ↔ z = 1 := by
  rw [open_level, level_zero hl W (block_level S h0).2]; exact V.zero.symm

theorem small_iff {s : Nat} (hs : s < b (q + 3)) : ((skelAt T b q).open_ (b := r)).Small s ↔
    b (ownType b q s + 3) = 1 ∧ b (ownType b q s + 1) = 0 ∧ (z = 1 → markAt b q s 0 = 0) := by
  constructor
  · rintro ⟨R, C, h1, h2, h3, h4⟩
    obtain ⟨-, a1, a2, a3⟩ := open_at h1
    rw [h2] at a2 a3
    rw [h3] at a1
    have hc : 0 < b (ownType b q s + 3) := by rw [← a2]; exact Nat.one_pos
    refine ⟨a2.symm, a1.symm, fun hz => Classical.byContradiction fun hw => ?_⟩
    obtain ⟨j, hj, h5⟩ := field_large V hs hc hz hw
    have a4 := a3 0 C rfl
    have h6 := List.getElem?_eq_getElem (a4.length ▸ hj)
    exact h5 ((below_iff S hO h0 hl W V hs hc hj (a4.level j _ h6)).mp (h4 _ (List.getElem_mem _)))
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨R, hR⟩ : ∃ R, ((skelAt T b q).open_ (b := r)).types[s]? = some R := ⟨_, List.getElem?_eq_getElem (by rw [open_types]; exact hs)⟩
    obtain ⟨-, a1, a2, a3⟩ := open_at hR
    obtain ⟨C, hC⟩ := List.length_eq_one_iff.mp (a2.trans h1)
    refine ⟨R, C, hR, hC, List.eq_nil_of_length_eq_zero (a1.trans h2), fun y hy => ?_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
    have a4 := a3 0 C (by rw [hC]; rfl)
    have hj' := a4.length ▸ (List.getElem?_eq_some_iff.mp hj).1
    have hc : 0 < b (ownType b q s + 3) := by omega
    exact (below_iff S hO h0 hl W V hs hc hj' (a4.level j _ hj)).mpr (fields_small S hO h0 V hs hc hj' fun hz => .inl (h3 hz))

omit hO hl W V h0 in
theorem eta_small {s : Nat} (hs : s < b (q + 3)) (he : b (ownType b q s + 5) ≠ 0) : b (ownType b q s + 3) = 1 ∧ b (ownType b q s + 1) = 0 ∧
    ∀ j < b (ownCtor b q s 0), LevelLe ((fieldLv T b q s 0 j).subst r.params us) ((lvAt T (b (q + 5))).subst r.params us) := by
  obtain ⟨h1, h2, _, _, h3⟩ := S.eta s hs he
  exact ⟨h1, h2, fun j hj => h3 _ (List.mem_of_getElem? (i := j) (by
    show (levelsAt T b (ownCtor b q s 0))[j]? = _
    rw [levelsAt, List.getElem?_map, teleAt_get hj]; rfl))⟩

theorem large (F : LargeFit T b q p e) (he : e ≠ 0) : ((skelAt T b q).open_ (b := r)).Large := by
  by_cases hp : p = 0
  rotate_left; · exact .inl (by rw [open_level]; exact one_le hl W (block_level S h0).2 (V.one hp))
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (F.resolve_left he).resolve_left fun h => h hp
  refine .inr ⟨open_noInsts h1, open_types.trans h2, fun R hR => ?_⟩
  obtain ⟨s, hR⟩ := List.getElem?_of_mem hR
  obtain ⟨hs, -, a2, a3⟩ := open_at hR
  obtain rfl : s = 0 := by omega
  refine ⟨by omega, fun C hC => ?_⟩
  obtain ⟨c, hC⟩ := List.getElem?_of_mem hC
  have hc := a2 ▸ (List.getElem?_eq_some_iff.mp hC).1
  obtain rfl : c = 0 := by omega
  have a4 := a3 0 C hC
  refine ⟨a4.nodup, fun y hy => ?_⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
  have hj' := a4.length ▸ (List.getElem?_eq_some_iff.mp hj).1
  have zero (h : markAt b q 0 0 = 0 ∨ b (markAt b q 0 0 + j) = 0) : ZeroIn r.params y.2 := by
    rw [a4.level j y hj]
    exact (level_zero hl W (field_level S hO h0 hs hc hj').1).mpr ((V.marks hp 0 hs 0 hc).proof j hj' h)
  by_cases he : b (ownType b q 0 + 5) = 0
  rotate_left; · exact .inr (.inr ⟨by rw [open_eta hs]; exact decide_eq_true he, (below_iff S hO h0 hl W V hs hc hj' (a4.level j _ hj)).mpr ((eta_small S hs he).2.2 j hj')⟩)
  by_cases hw : markAt b q 0 0 = 0
  · exact .inl (zero (.inl hw))
  obtain ⟨x, args, h5, h6, h7⟩ := h4 (by omega) he hw
  rcases h7 j hj' with h8 | ⟨i, h8⟩
  · exact .inl (zero (.inr h8))
  · refine .inr (.inl (a4.target j y i hj ?_))
    rw [h6, ← h5, argsOf_apps]; exact h8

theorem small_eta {s : Nat} (hs : s < b (q + 3)) (he : b (ownType b q s + 5) ≠ 0) : ((skelAt T b q).open_ (b := r)).Small s := by
  obtain ⟨h1, h2, h3⟩ := eta_small S hs he
  refine (small_iff S hO h0 hl W V hs).mpr ⟨h1, h2, fun hz => Classical.byContradiction fun hw => ?_⟩
  obtain ⟨j, hj, h4⟩ := field_large V hs (by omega) hz hw
  exact h4 (h3 j hj)

omit S hO hl W V h0 in
theorem instPlain (hL : Linked Φ M T b q r) (h : ∀ g < b (q + 6), InstPlain M b q g) : ∀ J ∈ ((skelAt T b q).open_ (b := r)).insts, ∀ b',
    Φ.decl J.head = some (.block b') → ∃ t ∈ b'.types, t.predicative = true := by
  intro J hJ b' hb'
  obtain ⟨x, hx, e⟩ : ∃ x ∈ (skelAt T b q).insts, x.head = J.head := by
    simp only [DSkel.open_, DSkel.skel, List.mem_map] at hJ
    obtain ⟨x, hx, rfl⟩ := hJ; exact ⟨x.1, List.fst_mem_of_mem_zipIdx hx, rfl⟩
  rw [← e] at hb'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  have hg := List.mem_range.mp hg
  obtain ⟨n, ls, h1, h2, r', h3, rows⟩ := hL.inst g hg
  cases (show some (RawDecl.block r') = some (.block b') by
    rw [← h3, ← hb', show (instAt T b (b (q + 7) + 16 * g)).head = nameOf M n by rw [instAt, h1]])
  refine ⟨_, List.mem_of_getElem? (rows.type_get rows.pos), ?_⟩
  obtain ⟨h4, h5⟩ := h g hg
  simp only [IndType.predicative, typeOf, flag_iff.mpr h4, ite_true, flag_false.mpr h5, Bool.not_false]

theorem flags (hL : Linked Φ M T b q r) (hH : HeadSays M b q) (hr : RecsAt b M r (b (q + 9)) (b (q + 10))) {a : Nat} (hN : NoMarks M b q a)
    (F : AllFit M b q z p a) {s : Nat} {t : IndType} {R : RType} (ht : r.types[s]? = some t)
    (hR : ((skelAt T b q).open_ (b := r)).types[s]? = some R) : FlagsSyn ((skelAt T b q).open_ (b := r)) Φ r s t
      (ZeroIn r.params ((skelAt T b q).open_ (b := r)).level ∧ ∃ C, R.ctors = [C] ∧ C.fields = []) := by
  obtain ⟨hs, a1, a2, a3⟩ := open_at hR
  have rows := hL.record (Nat.zero_le _)
  have nt : r.types.length = b (q + 3) := rows.length
  obtain rfl : typeOf M (typeRow b (b (q + 4)) s) = t := Option.some.inj ((rows.type_get hs).symm.trans ht)
  have small := small_iff S hO h0 hl W V hs
  have zero := zero_iff S hO h0 hl W V
  have ctor (h : b (ownType b q s + 3) = 1) : ∃ C, R.ctors = [C] ∧ CtorAt T b q s 0 C := by
    obtain ⟨C, hC⟩ := List.length_eq_one_iff.mp (a2.trans h)
    exact ⟨C, hC, a3 0 C (by rw [hC]; rfl)⟩
  unfold FlagsSyn
  rw [open_eta hs]
  rcases F s hs with ⟨f2, h1, h2, h3, h4, h5⟩ | ⟨f2, h1⟩
  · simp only [typeOf, flag_iff.mpr f2, ite_true]
    refine ⟨?_, fun he => ?_, fun hp => ?_, fun hk => ?_, fun hd => ?_, ?_⟩
    · rcases h1 with ⟨h6, h7, _⟩ | ⟨h6, h7⟩
      · rw [flag_iff.mpr h7]; simpa using h6
      · rw [flag_false.mpr h7]; simpa using h6
    · have he := flag_iff.mp he
      rcases h1 with ⟨_, _, h7, h8, h9⟩ | ⟨_, h7⟩
      · exact ⟨flag_iff.mpr h7, nt.trans h9, flag_false.mpr h8⟩
      · omega
    · have hp := flag_iff.mp hp
      obtain ⟨h6, h7, h9⟩ := h2.resolve_left (by omega)
      exact small.mpr ⟨h6, h7, fun hz => h9.resolve_left (fun h => h hz)⟩
    · have hk := flag_iff.mp hk
      obtain ⟨h6, h7, h8⟩ := h3.resolve_left (by omega)
      obtain ⟨C, hC, h9⟩ := ctor h7
      exact ⟨zero.mpr h6, C, hC, List.eq_nil_of_length_eq_zero (h9.length.trans h8)⟩
    · have hd := flag_iff.mp hd
      rcases h4.resolve_left (by omega) with h6 | ⟨h6, h7, h8⟩
      · exact .inl (by rw [open_level]; exact one_le hl W (block_level S h0).2 (V.one h6))
      · refine .inr ⟨open_noInsts h6, open_types.trans h7, fun R' hR' => ?_⟩
        obtain ⟨s', hs'⟩ := List.getElem?_of_mem hR'
        have := (open_at hs').1
        obtain rfl : s' = s := by omega
        cases hR.symm.trans hs'
        rcases h8 with h8 | ⟨h8, h9⟩
        · exact .inl (List.eq_nil_of_length_eq_zero (a2.trans h8))
        · obtain ⟨C, hC, h10⟩ := ctor h8
          exact .inr ⟨C, hC, by simpa only [Bool.or_eq_true, flag_iff] using h9⟩
    · rcases h5 with ⟨hz, h6, h7, h8⟩ | ⟨h6, h7⟩
      · simp only [flag_iff.mpr h6, flag_false.mpr h7, flag_false.mpr h8, ite_true]
        exact ⟨zero.mpr hz, trivial, trivial⟩
      · simp only [flag_false.mpr h6, Bool.false_eq_true, ite_false]
        by_cases hz : z = 1
        rotate_left; · exact ⟨fun h => absurd (zero.mp h) hz, fun h => absurd (zero.mp h) hz⟩
        have ha : a = 1 := h7.resolve_right fun h => h hz
        refine ⟨?_, fun _ => instPlain hL (hN ha).2⟩
        intro _ R' hR' C hC y hy
        obtain ⟨s', hs'⟩ := List.getElem?_of_mem hR'
        obtain ⟨hs₁, -, b2, b3⟩ := open_at hs'
        obtain ⟨c, hc⟩ := List.getElem?_of_mem hC
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
        have b4 := b3 c C hc
        have hc' := b2 ▸ (List.getElem?_eq_some_iff.mp hc).1
        have hj' := b4.length ▸ (List.getElem?_eq_some_iff.mp hj).1
        rw [b4.level j y hj]
        exact (level_zero hl W (field_level S hO h0 hs₁ hc' hj').1).mpr ((V.marks (low V hz) s' hs₁ c hc').proof j hj' (.inl ((hN ha).1 s' hs₁ c hc')))
  · have h6 : ¬ flag M (typeRow b (b (q + 4)) s) 2 = true := by rw [flag_iff]; omega
    simp only [typeOf, h6, ite_false, Bool.false_eq_true]
    rcases h1 with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · simp only [h7, ne_eq, not_false_eq_true, decide_true, true_iff]
      exact ⟨flag_false.mpr h8, small_eta S hO h0 hl W V hs h7⟩
    · simp only [h7, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, false_iff, not_and]
      intro h9 h10
      have h9 := flag_false.mp h9
      obtain ⟨g1, g2, g3⟩ := small.mp h10
      rcases h8 with h8 | h8 | h8 | ⟨h8, h11⟩
      · omega
      · exact h8 g1
      · exact h8 g2
      · exact h11 (g3 h8)

theorem kFits (hL : Linked Φ M T b q r) (hH : HeadSays M b q) (hr : RecsAt b M r (b (q + 9)) (b (q + 10))) (F : KFit M b q z) {k : Nat × Nat}
    (hk : k ∈ (skelAt T b q).classes Φ r) (h : (recAt M b q k).k = true) : (skelAt T b q).KFits Φ r k := by
  have h1 := List.mem_of_getElem? (recFacts hL hH hr hk).1
  rw [hr.recs] at h1
  obtain ⟨i, hi, e⟩ := List.mem_map.mp h1
  rw [← e] at h
  obtain ⟨h2, h3, h4, h5⟩ := (F i (List.mem_range.mp hi)).resolve_left (by have := flag_iff.mp h; omega)
  have len := (classes_length hL hH).trans h3
  have k0 : (0, 0) ∈ (skelAt T b q).classes Φ r := by
    rw [hL.classes]
    exact List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨0, List.mem_range.mpr (hL.record (Nat.zero_le _)).pos, rfl⟩⟩
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp len
  rw [hy, List.mem_singleton] at hk k0
  subst hk
  subst k0
  refine ⟨(zero_iff S hO h0 hl W V).mpr h2, len, ctorOf M (ctorRow b (b (q + 4)) 0 0), ?_, h5⟩
  rw [hL.ctorsAt (by rw [hy]; exact List.mem_singleton_self _), show ctorCount b (groupTypes b q 0) 0 = 1 from h4]; rfl

end

theorem isRec_iff (S : BlockSays B r.params us I T b q m G) (hL : Linked Φ M T b q r) (R : RecurSays M T b q) {t : IndType} (ht : t ∈ r.types) :
    t.isRec = true ↔ ∃ s < b (q + 3), ∃ c < b (ownType b q s + 3), ∃ j < b (ownCtor b q s c), ∃ o < b (q + 3),
      (tmAt T (b (b (ownCtor b q s c + 1) + 2 * j))).reads (j + o) := by
  have rows := hL.record (Nat.zero_le _)
  obtain ⟨s₀, h1⟩ := List.getElem?_of_mem ht
  have nt : r.types.length = b (q + 3) := rows.length
  have hs₀ : s₀ < b (q + 3) := nt ▸ (List.getElem?_eq_some_iff.mp h1).1
  obtain rfl : typeOf M (typeRow b (b (q + 4)) s₀) = t := Option.some.inj ((rows.type_get hs₀).symm.trans h1)
  refine (flag_iff (M := M) (k := 1)).trans ?_
  rw [R.same s₀ hs₀]
  refine ⟨fun h => R.yes (by omega), ?_⟩
  rintro ⟨s, hs, c, hc, j, hj, o, ho, h2⟩
  refine (flagAt_bit _ _).resolve_left fun h3 => ?_
  obtain ⟨p1, p2, p3⟩ := R.no h3 s hs c hc j hj
  obtain ⟨_, h4⟩ := own_ctor S hs hc
  have lb : (baseAt T b q).length = b (q + 1) + b (q + 3) := by simp [baseAt, paramsAt, boundAt, tele_len]
  have h5 := (h4.forms j hj).kind
  have lk : (baseAt T b q ++ ((teleAt T b (b (ownCtor b q s c + 1)) (b (ownCtor b q s c))).map Prod.fst).take j).length = b (q + 1) + b (q + 3) + j := by
    rw [List.length_append, lb, List.length_take, List.length_map, tele_len, Nat.min_eq_left (Nat.le_of_lt hj)]
  rw [lk, EndSays, p2, p1, p3] at h5
  have h5 : OnlyAt b (b (q + 1) + b (q + 3) + j) (b (ownCtor b q s c + 4)) 1 (b (q + 1) + b (q + 3) + j + 0) (tmAt T (b (b (ownCtor b q s c + 1) + 2 * j))) := h5
  refine h5 (b (q + 1) + (b (q + 3) - 1 - o)) (by omega) ?_ ?_
  · rw [h4.outer _ (by omega), show b (q + 8) + (b (q + 1) + (b (q + 3) - 1 - o)) = b (q + 8) + b (q + 1) + (b (q + 3) - 1 - o) by omega,
      S.inner _ (by omega), codeOf]
    omega
  · rwa [show b (q + 1) + b (q + 3) + j + 0 - 1 - (b (q + 1) + (b (q + 3) - 1 - o)) = j + o by omega]

end R.Blk

end Soulgem
