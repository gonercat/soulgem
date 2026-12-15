import Soulgem.Model.NestedPlain
import Soulgem.Model.NestedScope

/-! # Nested blocks: a container's plain field read through the container's own restoration

`FieldCorr`'s second plain disjunct (spec Spec/WF.lean) lets our field be the container field's restoration at the
key, when every occurrence of a container user type in the container's field is uniform (`uniformOcc`). The model
reads it in four moves: our restoration, the key, the container's restoration in `contOverride` (its auxiliary types
read as the container's carriers, `CanonR.restoreHyp`), and the uniform occurrences read through `CanonR.slots`
(`contOverride_uniform`). -/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel

universe u
variable {V : Type u} [SetTheory V]

/-- The container's user type names, the names `uniformOcc` watches. -/
def _root_.Soulgem.Spec.RBlock.userNames (r : RBlock) : List Name := (r.b.types.take r.nuser).map (·.name)

namespace CanonR
variable {M MJ : CInterp V} {env envJ envJ₁ : VEnv} {r : RBlock}
  (C : CanonR M env r MJ envJ envJ₁)
include C

theorem names_split : r.b.names = r.userNames ++ r.tr.aux.map (·.name) := by
  rw [RBlock.userNames, ← C.syn.names, ← List.map_append, List.take_append_drop]; rfl

theorem aux_slot {i : Nat} {a : Aux} (ha : r.tr.aux[i]? = some a) :
    r.nuser + i < r.b.ntypes ∧ (r.b.types[r.nuser + i]!).name = a.name ∧
      r.slotKey (r.nuser + i) = some a.key := by
  have hi : i < r.tr.aux.length := (List.getElem?_eq_some_iff.mp ha).1
  have hd : r.nuser + i < r.b.ntypes := by have := C.syn.len; omega
  refine ⟨hd, ?_, ?_⟩
  · have h := congrArg (·[i]?) C.syn.names
    simp only [List.getElem?_map, List.getElem?_drop, ha, Option.map_some] at h
    rw [List.getElem?_eq_getElem (show r.nuser + i < r.b.types.length from hd), Option.map_some,
      Option.some.injEq] at h
    rw [← getElem_eq_getElem! hd]; exact h
  · unfold RBlock.slotKey
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ha]; rfl

/-- An auxiliary type of the container is a slot: its key is closed, `appN`-headed, over the environment's
constants, and reads as the container's carrier there. -/
theorem aux_key {a : Aux} (ha : a ∈ r.tr.aux) :
    a.key.ClosedN r.b.nparams ∧ ConstsIn (Dom env) a.key ∧ (∃ c us as, a.key = appN (.const c us) as) ∧
      ∀ ls ρ, ls.length = r.b.uvars → Ext MJ ls r.b.params [] ρ →
        interp M ls a.key ρ.reverse = ρ.foldl app (M₁ MJ r.b (carrierFn MJ r.b) a.name ls) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨hd, hn, hk⟩ := C.aux_slot (List.getElem?_eq_getElem hi)
  obtain ⟨k, hk', hcl, hc, hh, hv⟩ := C.slots _ hd
  obtain rfl : r.tr.aux[i].key = k := Option.some.inj (hk.symm.trans hk')
  exact ⟨hcl, hc, hh, fun ls ρ hl hρ => by rw [hv ls ρ hl hρ, hn]⟩

theorem ctor_not_name {c : Name}
    (hc : c ∈ (r.b.types.drop r.nuser).flatMap (·.ctors.map (·.name))) : c ∉ r.b.names := by
  have hnd := C.setting.hwf.syn.nodup
  have hc' : c ∈ r.b.ctors.map (·.name) := by
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hct
    exact List.mem_map.mpr ⟨c', List.mem_flatMap.mpr ⟨t, List.mem_of_mem_drop ht, hc'⟩, rfl⟩
  exact fun hn => (List.nodup_append.mp hnd).2.2 _ hn _ hc' rfl

theorem ns_iff (c : Name) :
    c ∈ auxNames r.tr r.b r.nuser ↔
      ((r.tr.aux.find? (·.name == c)).isSome ∨ (r.tr.auxOfCtor? c).isSome) := by
  unfold auxNames
  rw [List.mem_append, C.syn.ctor, List.find?_isSome]
  simp only [List.mem_map, beq_iff_eq]

theorem find_none_of_not_name {c : Name} (hc : c ∉ r.b.names) : r.tr.aux.find? (·.name == c) = none := by
  rw [List.find?_eq_none]
  intro a ha hn
  simp only [beq_iff_eq] at hn
  exact hc (by rw [C.names_split, ← hn]; exact List.mem_append_right _ (List.mem_map_of_mem ha))

theorem auxCtor_not_aux {c : Name} {a : Aux} (h : r.tr.auxOfCtor? c = some a) :
    r.tr.aux.find? (·.name == c) = none :=
  C.find_none_of_not_name (C.ctor_not_name ((C.syn.ctor c).mp (by simp [h])))

theorem auxCtor_none_of_name {c : Name} (hc : c ∈ r.b.names) : r.tr.auxOfCtor? c = none := by
  cases h : r.tr.auxOfCtor? c with
  | none => rfl
  | some _ => exact absurd hc (C.ctor_not_name ((C.syn.ctor c).mp (by simp [h])))

theorem auxCtor_none_of_dom₁ {c : Name} (hc : Dom envJ₁ c) : r.tr.auxOfCtor? c = none := by
  cases h : r.tr.auxOfCtor? c with
  | none => rfl
  | some _ =>
    have hm := (C.syn.ctor c).mp (by simp [h])
    exact absurd (C.syn.fresh c hm) (C.setting.dom_of_dom₁ hc (C.ctor_not_name hm))

omit [SetTheory V] C in
theorem user_slot {c : Name} (hc : c ∈ r.userNames) :
    ∃ σ, σ < r.nuser ∧ σ < r.b.ntypes ∧ (r.b.types[σ]!).name = c := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  obtain ⟨σ, hσ, rfl⟩ := List.getElem_of_mem ht
  simp only [List.length_take] at hσ
  have hσt : σ < r.b.types.length := by omega
  exact ⟨σ, by omega, hσt, by rw [List.getElem_take, getElem_eq_getElem! hσt]⟩

theorem user_find_none {c : Name} (hc : c ∈ r.userNames) : r.tr.aux.find? (·.name == c) = none := by
  rw [List.find?_eq_none]
  intro a ha hn
  simp only [beq_iff_eq] at hn
  have hnd := C.setting.nodup
  rw [C.names_split] at hnd
  exact (List.nodup_append.mp hnd).2.2 _ hc _ (List.mem_map_of_mem ha) hn.symm

theorem user_name {c : Name} (hc : c ∈ r.userNames) : c ∈ r.b.names := by
  rw [C.names_split]; exact List.mem_append_left _ hc

/-- The container's restoration hypotheses with every predicate trivial: `scoped_restoreBody` then gives the
closedness of a restored field. -/
theorem scopeHyp :
    ScopeHyp r.tr [] (auxNames r.tr r.b r.nuser)
      (auxNames r.tr r.b r.nuser ++ (List.range (r.b.ntypes - r.nuser)).map fun i => r.b.recName (r.nuser + i))
      r.b.nparams (fun _ => True) (fun _ => True) where
  ns_iff := C.ns_iff
  ms_ns := fun _ h => List.mem_append_left _ h
  ms_rec := fun _ h => absurd h (by simp)
  rec_ns := fun _ h => absurd h (by simp)
  key := fun a ha => ⟨(C.aux_key ha).1, (C.aux_key ha).2.1.mono fun _ _ => trivial⟩
  key_head := fun a ha => by
    obtain ⟨-, -, ⟨c, us, as, he⟩, -⟩ := C.aux_key ha
    exact ⟨c, us, as, by rw [he, headArgs_appN_const]⟩
  ctor := fun _ _ _ _ _ _ _ => trivial
  fin := fun _ h => absurd h (by simp)
  other := fun _ _ _ _ => trivial

end CanonR

section Override
variable {M M' MJ : CInterp V} {env envJ envJ₁ : VEnv} {r : RBlock} {lsJ : List Nat} {psJ : List V}

open Classical in
/-- The container's side, on `canonOverride`'s pattern: the container's model at its auxiliary type names, the
restored constructor at its auxiliary constructors (`ctorTarget`, read at the one key-argument tuple `psJ`), `M'`
elsewhere. -/
noncomputable def contOverride (M' MJ : CInterp V) (r : RBlock) (lsJ : List Nat) (psJ : List V) :
    CInterp V := fun c lvls =>
  if (r.tr.aux.find? (·.name == c)).isSome then M₁ MJ r.b (carrierFn MJ r.b) c lvls
  else if (r.tr.auxOfCtor? c).isSome then
    Soulgem.lamTel MJ lsJ r.b.params (fun _ => ctorTarget M' lsJ r.tr psJ c) []
  else M' c lvls

theorem contOverride_aux {c : Name} (h : (r.tr.aux.find? (·.name == c)).isSome) :
    contOverride M' MJ r lsJ psJ c = M₁ MJ r.b (carrierFn MJ r.b) c := by
  funext lvls; simp [contOverride, h]

theorem contOverride_other {c : Name} (h1 : r.tr.aux.find? (·.name == c) = none)
    (h2 : r.tr.auxOfCtor? c = none) : contOverride M' MJ r lsJ psJ c = M' c := by
  funext lvls; simp [contOverride, h1, h2]

/-- The container's restoration in `contOverride`: `other` by definition, `aux` by `CanonR.slots` at
`psJ`, `ctor` by construction (`apps_lamTel`). `hM'`: `M'` is `M` on the environment's names. -/
theorem CanonR.restoreHyp (C : CanonR M env r MJ envJ envJ₁) (hl : lsJ.length = r.b.uvars)
    (hpsJ : Ext MJ lsJ r.b.params [] psJ) (hM' : ∀ c, Dom env c → M' c = M c) :
    RestoreHyp (contOverride M' MJ r lsJ psJ) M' lsJ r.tr [] (auxNames r.tr r.b r.nuser)
      (auxNames r.tr r.b r.nuser ++ (List.range (r.b.ntypes - r.nuser)).map fun i => r.b.recName (r.nuser + i))
      (ownLevels r.b.uvars) r.b.nparams (· = psJ) where
  ns_iff := C.ns_iff
  ms_ns := fun _ h => List.mem_append_left _ h
  ms_rec := fun _ h => absurd h (by simp)
  rec_ns := fun _ h => absurd h (by simp)
  key_head := C.scopeHyp.key_head
  other := fun c hc => by
    rw [rename_of_not_key fun _ h => absurd h (by simp)]
    have h := (not_congr (C.ns_iff c)).mp hc
    simp only [not_or, Option.not_isSome_iff_eq_none] at h
    exact contOverride_other h.1 h.2
  closed := fun a ha => (C.aux_key ha).1
  aux := fun a ha xs _ hxs => by
    subst hxs
    have hf : (r.tr.aux.find? (·.name == a.name)).isSome :=
      List.find?_isSome.mpr ⟨a, ha, by simp⟩
    rw [contOverride_aux hf, ownLevels_eval hl,
      interp_congr ((C.aux_key ha).2.1.mono fun c hc => hM' c hc)]
    exact ((C.aux_key ha).2.2.2 lsJ xs hl hpsJ).symm
  ctor := fun c a hc Ic Ils Ds hkey xs _ hxs => by
    subst hxs
    have hsome : (r.tr.auxOfCtor? c).isSome := by simp [hc]
    simp only [contOverride, C.auxCtor_not_aux hc, hsome, Option.isSome_none, Bool.false_eq_true,
      ite_false, ite_true]
    rw [apps_lamTel hpsJ]
    simp only [ctorTarget, hc, hkey]

/-- Two models that agree off the watched names `ns`, and on each watched name applied to the parameter tuple `ps`,
interpret alike every term whose watched names occur only uniformly (`uniformOcc`), under any binders whose
outermost `n` hold `ps`. -/
theorem interp_uniform {X Y : CInterp V} {ls : List Nat} {ns : List Name} {us : List VLevel} {n : Nat}
    {P : Name → Prop} {ps : List V} (hps : ps.length = n)
    (hc : ∀ c, c ∉ ns → P c → X c = Y c)
    (ho : ∀ c ∈ ns, P c →
      ps.foldl app (X c (us.map (VLevel.eval ls))) = ps.foldl app (Y c (us.map (VLevel.eval ls)))) :
    ∀ (e : VExpr) (d : Nat) (zs : List V), uniformOcc ns us n e d = true → ConstsIn P e →
      zs.length + n = d → interp X ls e (zs ++ ps.reverse) = interp Y ls e (zs ++ ps.reverse)
  | .bvar _, _, _, _, _, _ | .sort _, _, _, _, _, _ => rfl
  | .const c us', d, zs, hu, hP, hd => by
    simp only [uniformOcc, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hu
    simp only [interp]
    by_cases hm : c ∈ ns
    · rcases hu with hu | ⟨rfl, rfl⟩
      · have := List.contains_iff_mem.mpr hm
        rw [hu] at this; cases this
      · have := ho c hm hP
        rwa [List.length_eq_zero_iff.mp hps] at this
    · rw [hc c hm hP]
  | .app f a, d, zs, hu, hP, hd => by
    have hrec : uniformOcc ns us n f d = true → uniformOcc ns us n a d = true →
        interp X ls (.app f a) (zs ++ ps.reverse) = interp Y ls (.app f a) (zs ++ ps.reverse) :=
      fun h1 h2 => by
        simp only [interp]
        rw [interp_uniform hps hc ho f d zs h1 hP.1 hd, interp_uniform hps hc ho a d zs h2 hP.2 hd]
    simp only [uniformOcc] at hu
    split at hu
    · rename_i c us' args hh
      split at hu
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu hcond
        obtain ⟨rfl, rfl⟩ := hu
        have he : VExpr.app f a = appN (.const c us') (vars d 0 n) := by
          have := appN_headArgs (.app f a); rw [hh] at this; exact this.symm
        have hP' : ConstsIn P (appN (.const c us') (vars d 0 n)) := he ▸ hP
        have hPc : P c := ((constsIn_appN _ _).mp hP').1
        have hv : ∀ Z : CInterp V, (vars d 0 n).map (interp Z ls · (zs ++ ps.reverse)) = ps := fun Z => by
          have := interp_vars Z ls (xs := ps ++ zs.reverse) (d := d) (L := 0) (n := n)
            (by simp; omega) (by omega)
          rw [List.reverse_append, List.reverse_reverse] at this
          rw [this, List.drop_zero, List.take_left' hps]
        rw [he, interp_appN, interp_appN, hv, hv]
        exact ho c (List.contains_iff_mem.mp hcond.1) hPc
      · simp only [Bool.and_eq_true] at hu; exact hrec hu.1 hu.2
    · simp only [Bool.and_eq_true] at hu; exact hrec hu.1 hu.2
  | .lam A b, d, zs, hu, hP, hd => by
    simp only [uniformOcc, Bool.and_eq_true] at hu
    simp only [interp]
    rw [interp_uniform hps hc ho A d zs hu.1 hP.1 hd]
    congr 1; funext x
    exact interp_uniform hps hc ho b (d + 1) (x :: zs) hu.2 hP.2 (by simp; omega)
  | .forallE A b, d, zs, hu, hP, hd => by
    simp only [uniformOcc, Bool.and_eq_true] at hu
    simp only [interp]
    rw [interp_uniform hps hc ho A d zs hu.1 hP.1 hd]
    congr 1; funext x
    exact interp_uniform hps hc ho b (d + 1) (x :: zs) hu.2 hP.2 (by simp; omega)

/-- `contOverride` reads a term of the container's (constants in `Dom envJ₁`, user names uniform) as the
container's own model does: auxiliary type names by definition, `Dom envJ` names by `CanonR.agree` and `hM'`, the
container's user names at `psJ` by `CanonR.slots`. -/
theorem contOverride_uniform (C : CanonR M env r MJ envJ envJ₁) (hl : lsJ.length = r.b.uvars)
    (hpsJ : Ext MJ lsJ r.b.params [] psJ) (hM' : ∀ c, Dom env c → M' c = M c) {e : VExpr} {d : Nat}
    (hP : ConstsIn (Dom envJ₁) e)
    (huni : uniformOcc r.userNames (ownLevels r.b.uvars) r.b.nparams e d = true)
    (zs : List V) (hzs : zs.length + r.b.nparams = d) :
    interp (contOverride M' MJ r lsJ psJ) lsJ e (zs ++ psJ.reverse) =
      interp (M₁ MJ r.b (carrierFn MJ r.b)) lsJ e (zs ++ psJ.reverse) := by
  have SJ := C.setting
  have hpl : psJ.length = r.b.nparams := by rw [Ext.length_eq _ _ hpsJ]; rfl
  refine interp_uniform hpl (fun c hu hc => ?_) (fun c hu hc => ?_) e d zs huni hP hzs
  · by_cases hn : c ∈ r.b.names
    · refine contOverride_aux ?_
      rw [C.names_split] at hn
      rcases List.mem_append.mp hn with h | h
      · exact absurd h hu
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
        exact List.find?_isSome.mpr ⟨a, ha, by simp⟩
    · have hD := SJ.dom_of_dom₁ hc hn
      rw [contOverride_other (C.find_none_of_not_name hn) (C.auxCtor_none_of_dom₁ hc),
        hM' c (Dom.mono C.le hD), C.agree c hD, M₁_other hn]
  · rw [ownLevels_eval hl, contOverride_other (C.user_find_none hu)
      (C.auxCtor_none_of_name (C.user_name hu))]
    obtain ⟨σ, hσu, hσ, rfl⟩ := CanonR.user_slot hu
    obtain ⟨k, hk, -, hkc, -, hv⟩ := C.slots σ hσ
    have hke : k = appN (.const (r.b.types[σ]!).name (ownLevels r.b.uvars))
        (vars r.b.nparams 0 r.b.nparams) := by
      unfold RBlock.slotKey at hk
      rw [ite_eq_left hσu, List.getElem?_eq_getElem (show σ < r.b.types.length from hσ), Option.map_some,
        Option.some.injEq] at hk
      rw [← hk, getElem_eq_getElem! (show σ < r.b.types.length from hσ)]
    have hD : Dom env (r.b.types[σ]!).name := by
      rw [hke] at hkc; exact ((constsIn_appN _ _).mp hkc).1
    have e1 := hv lsJ psJ hl hpsJ
    rw [hke, interp_appN] at e1
    have hvars := interp_vars M lsJ (xs := psJ) (d := r.b.nparams) (L := 0) (n := r.b.nparams) hpl
      (by omega)
    rw [hvars, List.drop_zero, List.take_of_length_le (by omega)] at e1
    simp only [interp, ownLevels_eval hl] at e1
    rw [hM' _ hD, e1]

end Override

/-- `fdom` reads the tuple only at the slot its certificate names. -/
theorem fdom_congr_cert {M : CInterp V} {ls : List Nat} {X X' : Nat → V} {f : SField}
    (h : ∀ xs s idx, f.cert = .recursive xs s idx → X s = X' s) (ρ : List V) :
    fdom M ls X f ρ = fdom M ls X' f ρ := by
  unfold fdom
  split
  · rfl
  · rename_i xs s idx hc
    rw [h xs s idx hc]

section RRField
variable {M : CInterp V} {env env₁ : VEnv} {b : SBlock} {MJ : CInterp V} {envJ envJ₁ : VEnv}
  {rec : List RBlock} {n : Nat} {tr : Translated} {a : Aux} {J : Name} {lv : List VLevel}
  {Ds : List VExpr} {r : RBlock} {m d : Nat} {ns ms : List Name} {us : List VLevel}

/-- `field_restored` for RRU: our field, restored, is the container field's restoration at the key; the container's
restoration and its uniform occurrences take it to the container's own model. -/
theorem field_restoredRR (C : CanonR M env r MJ envJ envJ₁)
    (hs : Slot rec n tr b nuser fams a J lv Ds r m d) (hm : m < r.b.ntypes) {q : Nat}
    (hq : q < (b.types[d]!).ctors.length) {k : Nat}
    (hkJ : k < ((r.b.types[m]!).ctors[q]!).fields.length)
    (hfc : (tr.restoreBody [] n (((b.types[d]!).ctors[q]!).fields[k]!).ty (n + k)).EqL
      (atKey lv Ds k (r.tr.restoreBody [] r.b.nparams (((r.b.types[m]!).ctors[q]!).fields[k]!).ty
        (r.b.nparams + k))))
    (hrsJ : RestoreSafe r.tr r.b r.nuser = true)
    (huni : uniformOcc r.userNames (ownLevels r.b.uvars) r.b.nparams
      (((r.b.types[m]!).ctors[q]!).fields[k]!).ty (r.b.nparams + k) = true)
    {M₂ M' : CInterp V} {ls : List Nat} {ps : List V}
    (H : RestoreHyp M₂ M' ls tr [] ns ms us n (· = ps))
    (hsafe : restoreSafe ns ms us n (((b.types[d]!).ctors[q]!).fields[k]!).ty (n + k) = true)
    (hM₂ : ConstsIn (fun c => M₂ c = M' c) (((b.types[d]!).ctors[q]!).fields[k]!).ty)
    (hM' : ∀ c, Dom env c → M' c = M c)
    (hpl : ps.length = n) (hlJ : (lv.map (VLevel.eval ls)).length = r.b.uvars)
    (hpsJ : Ext MJ (lv.map (VLevel.eval ls)) r.b.params [] (keyArgs M' ls Ds ps.reverse).reverse)
    (ys : List V) (hys : ys.length = k) :
    interp M' ls (((b.types[d]!).ctors[q]!).fields[k]!).ty (ys.reverse ++ ps.reverse) =
      interp (M₁ MJ r.b (carrierFn MJ r.b)) (lv.map (VLevel.eval ls))
        (((r.b.types[m]!).ctors[q]!).fields[k]!).ty (ys.reverse ++ keyArgs M' ls Ds ps.reverse) := by
  have SJ := C.setting
  have hqJ : q < (r.b.types[m]!).ctors.length := hs.nctors ▸ hq
  have hmemJ := getElem!_mem' hqJ
  have hsc := SJ.field_scoped (P := Dom envJ₁) (fun _ h => h) hm hmemJ hkJ
  have hsafeJ := field_restoreSafe SJ hrsJ hm hmemJ hkJ
  have hsR := C.scopeHyp.scoped_restoreBody (us := ownLevels r.b.uvars) _ (Nat.le_add_right _ _)
    hsafeJ ⟨hsc.1, hsc.2.mono fun _ _ => trivial⟩
  have hclR : (r.tr.restoreBody [] r.b.nparams (((r.b.types[m]!).ctors[q]!).fields[k]!).ty
      (r.b.nparams + k)).ClosedN (k + Ds.length) := by
    have := hsR.1
    rwa [hs.nDs, Nat.add_comm k]
  rw [← interp_congr hM₂]
  rw [← H.interp_restoreBody _ (d := n + k) (Nat.le_add_right n k) (by simp [hys, hpl]; omega)
    (by simp [hpl]) hsafe]
  rw [interp_EqL _ _ hfc]
  rw [atKey, interp_key M' M' ls lv Ds hclR (hsR.2.mono fun _ _ => rfl) ys.reverse (by simp [hys])
    ps.reverse]
  have hkr : keyArgs M' ls Ds ps.reverse = (keyArgs M' ls Ds ps.reverse).reverse.reverse := by simp
  have hpJl : (keyArgs M' ls Ds ps.reverse).reverse.length = r.b.nparams := by
    rw [List.length_reverse, keyArgs_length, hs.nDs]
  rw [hkr, (C.restoreHyp hlJ hpsJ hM').interp_restoreBody _ (d := r.b.nparams + k)
    (Nat.le_add_right _ _)
    (by simp only [List.length_append, List.length_reverse, hys, keyArgs_length, hs.nDs]; omega)
    (by simp only [List.reverse_append, List.reverse_reverse]; exact List.take_left' hpJl) hsafeJ]
  exact contOverride_uniform C hlJ hpsJ hM' hsc.2 huni ys.reverse (by simp [hys]; omega)

/-- RRU's field case: `fdom_plain_corr` with our side read at `XB` throughout, so no `hagX` and no `hagr`. The
caller moves `X` to `XB` by `fdom_congr_cert` and the fit by `fdom_mono`. -/
theorem fdom_plainRR_corr (S : Setting M env env₁ b) (C : CanonR M env r MJ envJ envJ₁)
    (hs : Slot rec n tr b nuser fams a J lv Ds r m d)
    (hn : n = b.nparams) (hm : m < r.b.ntypes) {q : Nat} (hq : q < (b.types[d]!).ctors.length)
    {k : Nat} (hk : k < ((b.types[d]!).ctors[q]!).fields.length)
    (hkJ : k < ((r.b.types[m]!).ctors[q]!).fields.length)
    (hfc : (tr.restoreBody [] n (((b.types[d]!).ctors[q]!).fields[k]!).ty (n + k)).EqL
      (atKey lv Ds k (r.tr.restoreBody [] r.b.nparams (((r.b.types[m]!).ctors[q]!).fields[k]!).ty
        (r.b.nparams + k))))
    (hrsJ : RestoreSafe r.tr r.b r.nuser = true)
    (huni : uniformOcc r.userNames (ownLevels r.b.uvars) r.b.nparams
      (((r.b.types[m]!).ctors[q]!).fields[k]!).ty (r.b.nparams + k) = true)
    {XB Y : Nat → V} {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars)
    (hps : Ext M ls b.params [] ps)
    (hXB : InTupleSpace (lev ls b) b.ntypes (Is M ls b ps.reverse) XB)
    {w : VExpr} (hw : (((r.b.types[m]!).ctors[q]!).fields[k]!).cert = .plain w)
    {M₂ : CInterp V} (H : RestoreHyp M₂ (M₁ M b (patch M b ls ps.reverse XB)) ls tr [] ns ms
        us n (· = ps))
    (hsafe : restoreSafe ns ms us n (((b.types[d]!).ctors[q]!).fields[k]!).ty (n + k) = true)
    (hM₂ : ConstsIn (fun c => M₂ c = M₁ M b (patch M b ls ps.reverse XB) c)
      (((b.types[d]!).ctors[q]!).fields[k]!).ty)
    (hlJ : (lv.map (VLevel.eval ls)).length = r.b.uvars)
    (hpsJ : Ext MJ (lv.map (VLevel.eval ls)) r.b.params []
      (keyArgs (M₁ M b (patch M b ls ps.reverse XB)) ls Ds ps.reverse).reverse)
    (ys : List V) (hys : ys.length = k)
    (hfit : FFit M ls XB ((((b.types[d]!).ctors[q]!).fields).take k) ps.reverse ys)
    (hfitJ : FFit MJ (lv.map (VLevel.eval ls))
      (carrier MJ (lv.map (VLevel.eval ls)) r.b (keyArgs (M₁ M b (patch M b ls ps.reverse XB)) ls Ds
          ps.reverse))
      ((((r.b.types[m]!).ctors[q]!).fields).take k)
      (keyArgs (M₁ M b (patch M b ls ps.reverse XB)) ls Ds ps.reverse) ys) :
    fdom M ls XB (((b.types[d]!).ctors[q]!).fields[k]!) (ys.reverse ++ ps.reverse) =
      fdom MJ (lv.map (VLevel.eval ls)) Y (((r.b.types[m]!).ctors[q]!).fields[k]!)
        (ys.reverse ++ keyArgs (M₁ M b (patch M b ls ps.reverse XB)) ls Ds ps.reverse) := by
  have SJ := C.setting
  have hqJ : q < (r.b.types[m]!).ctors.length := hs.nctors ▸ hq
  have hpl : ps.length = b.nparams := by rw [Ext.length_eq _ _ hps]; rfl
  have hCX := patch_tupleFn (M := M) (b := b) (ls₀ := ls) (ρ₀ := ps.reverse) hXB
  have hsat : Sat (M₁ M b (patch M b ls ps.reverse XB)) ls
      (Setting.fctx b ((b.types[d]!).ctors[q]!) k) (ps ++ ys).reverse := by
    have := (S.ffit_iff_sat hCX hl hs.hd (getElem!_mem' hq) hps k (Nat.le_of_lt hk) ys hys).mp
      (by rw [patch_at]; exact hfit)
    simpa using this
  have e1 := S.interp_field hCX hl hs.hd (getElem!_mem' hq) hk (zs := ps ++ ys)
    (by simp [hpl, hys]) hsat (by simpa [hpl] using hps)
  simp only [List.reverse_append, List.take_left' hpl, patch_at] at e1
  rw [← e1]
  rw [field_restoredRR C hs hm hq hkJ hfc hrsJ huni H hsafe hM₂
    (fun c hc => M₁_other (S.not_name hc)) (hn ▸ hpl) hlJ hpsJ ys hys]
  have hsatJ : Sat (M₁ MJ r.b (carrierFn MJ r.b)) (lv.map (VLevel.eval ls))
      (Setting.fctx r.b ((r.b.types[m]!).ctors[q]!) k)
      ((keyArgs (M₁ M b (patch M b ls ps.reverse XB)) ls Ds ps.reverse).reverse ++ ys).reverse := by
    have := (SJ.ffit_iff_sat (carrier_tupleFn (M := MJ) (b := r.b)) hlJ hm (getElem!_mem' hqJ) hpsJ
      k (Nat.le_of_lt hkJ) ys hys).mp (by simpa using hfitJ)
    simpa using this
  have hpsJl : (keyArgs (M₁ M b (patch M b ls ps.reverse XB)) ls Ds ps.reverse).reverse.length =
      r.b.nparams := by rw [List.length_reverse, keyArgs_length, hs.nDs]
  have e2 := SJ.interp_field (carrier_tupleFn (M := MJ) (b := r.b)) hlJ hm (getElem!_mem' hqJ) hkJ
    (zs := (keyArgs (M₁ M b (patch M b ls ps.reverse XB)) ls Ds ps.reverse).reverse ++ ys)
    (by simp [hpsJl, hys]) hsatJ (by simpa [List.take_left' hpsJl] using hpsJ)
  simp only [List.reverse_append, List.reverse_reverse] at e2
  rw [e2]
  simp only [fdom, hw]

end RRField

end Soulgem.Nested
