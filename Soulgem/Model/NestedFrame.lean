import Soulgem.Model.NestedCtor
import Soulgem.Model.NestedKeys

/-! # Nested blocks: the frame of one nested declaration -/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel

universe u
variable {V : Type u} [SetTheory V]

theorem constsIn_of_mentions_imp {P : Name → Prop} : ∀ {e : VExpr},
    (∀ c, mentions [c] e = true → P c) → ConstsIn P e
  | .bvar _, _ | .sort _, _ => trivial
  | .const c _, h => h c (by simp [mentions])
  | .app _ _, h | .lam _ _, h | .forallE _ _, h =>
    ⟨constsIn_of_mentions_imp fun c hc => h c (by simp [mentions, hc]),
     constsIn_of_mentions_imp fun c hc => h c (by simp [mentions, hc])⟩

/-- The restored environment is one batch over `env`: the user types, then the chosen constructors. -/
theorem addRestored_eq (tr : Translated) (b : SBlock) (nuser : Nat) (cs : List SCtor) (env : VEnv) :
    addRestored tr b nuser cs env = addFold env
      ((b.types.take nuser).map (fun t => (t.name, ({ uvars := b.uvars, type := t.type } : VConstant))) ++
        cs.map fun c => (c.name, ({ uvars := b.uvars, type := tr.restore [] b.nparams c.type } : VConstant))) := by
  simp only [addRestored, addFold, List.foldlM_append, List.foldlM_map]

structure NWF (M : CInterp V) (env env₁ envT : VEnv) (b : SBlock) (rec : List RBlock)
    (tr : Translated) (nuser : Nat) (fams : List Fam) (MJf : RBlock → CInterp V)
    (envJf envJ₁f : RBlock → VEnv) : Prop where
  S : Setting M env env₁ b
  cert : b.Certifies b.uvars b.nparams tr.types
  hT : b.add env = some envT
  famsOK : FamsOK tr b nuser rec env envT fams
  base : ∀ c ∈ b.ctors.map (·.name), M c = M₂ M b c
  safe : RestoreSafe tr b nuser = true
  fresh : AuxFresh b nuser env
  members : AuxMembers tr b nuser = true
  canon : ∀ r ∈ rec, CanonR M env r (MJf r) (envJf r) (envJ₁f r)

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

theorem envT_split : ∃ e₂ e₃, addFold env₁ (ctorConsts b) = some e₂ ∧
    addFold e₂ (recConsts b) = some e₃ ∧ envT = iotaFold b e₃ := by
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, he⟩ := add_spec N.hT
  obtain rfl : e₁ = env₁ := Option.some.inj (h1.symm.trans N.S.hwt)
  exact ⟨e₂, e₃, h2, h3, he⟩

theorem drop_names : (b.types.drop nuser).map (·.name) = tr.aux.map (·.name) := by
  have := N.members; unfold AuxMembers at this; simpa using this

theorem names_split : b.names = (b.types.take nuser).map (·.name) ++ tr.aux.map (·.name) := by
  rw [← N.drop_names, ← List.map_append, List.take_append_drop]; rfl

theorem member_name {i : Nat} {a : Aux} (ha : tr.aux[i]? = some a) (hd : nuser + i < b.ntypes) :
    (b.types[nuser + i]!).name = a.name := by
  have h := congrArg (·[i]?) N.drop_names
  simp only [List.getElem?_map, List.getElem?_drop, ha, Option.map_some] at h
  rw [List.getElem?_eq_getElem (show nuser + i < b.types.length from hd), Option.map_some,
    Option.some.injEq] at h
  rw [← getElem_eq_getElem! hd]; exact h

theorem aux_slot_name {s : Nat} (hs : s < b.ntypes) (hsu : ¬s < nuser) :
    (b.types[s]!).name ∈ tr.aux.map (·.name) := by
  have hs' : s < b.types.length := hs
  rw [← N.drop_names, ← getElem_eq_getElem! hs']
  exact List.mem_map_of_mem (List.mem_iff_getElem.mpr ⟨s - nuser, by simp; omega,
    by rw [List.getElem_drop]; congr 1; omega⟩)

end NWF

theorem _root_.Soulgem.Spec.SBlock.ctors_split (b : SBlock) (n : Nat) :
    b.ctors = (b.types.take n).flatMap (·.ctors) ++ (b.types.drop n).flatMap (·.ctors) := by
  rw [← List.flatMap_append, List.take_append_drop]; rfl

theorem nodup_flatMap_pos {α β : Type _} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {i j} (hi : i < l.length) (hj : j < l.length) {x},
      x ∈ f l[i] → x ∈ f l[j] → i = j
  | [], _, _, _, hi, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | a :: l, h, i, j, hi, hj, x, hx, hx' => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨-, h2, h3⟩ := h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exact (h3 x hx x (List.mem_flatMap.mpr ⟨_, List.getElem_mem (by simpa using hj), hx'⟩)
          rfl).elim
    | succ i =>
      cases j with
      | zero =>
        exact (h3 x hx' x (List.mem_flatMap.mpr ⟨_, List.getElem_mem (by simpa using hi), hx⟩)
          rfl).elim
      | succ j =>
        exact congrArg (· + 1) (nodup_flatMap_pos h2 (by simpa using hi) (by simpa using hj) hx hx')

/-- Member `g` of our block, an auxiliary type, stands for slot `js.2` of family `js.1`: its key is the slot's. -/
def SlotOf (rec : List RBlock) (tr : Translated) (nuser : Nat) (fams : List Fam) (g : Nat)
    (js : Nat × Nat) : Prop :=
  ∃ _ : js.1 < fams.length, nuser ≤ g ∧ ∃ r, rec[fams[js.1].ri]? = some r ∧ js.2 < r.b.ntypes ∧
    KeyRel tr fams[js.1].lv fams[js.1].Ds r (g - nuser) js.2

open Classical in
/-- The least family with a slot that member `g` stands for: `allKeys` at a slot of family `j` then reads only the
families up to `j`, the order in which `FamsOK` types arguments. -/
noncomputable def slotFam (rec : List RBlock) (tr : Translated) (nuser : Nat) (fams : List Fam) (g : Nat) :
    Option Nat :=
  (List.range fams.length).find? fun j => decide (∃ s, SlotOf rec tr nuser fams g (j, s))

open Classical in
noncomputable def slotVal (M : CInterp V) (b : SBlock) (rec : List RBlock) (tr : Translated)
    (nuser : Nat) (fams : List Fam) (MJf : RBlock → CInterp V) (ls : List Nat) (ps : List V)
    (g : Nat) : Option V :=
  match slotFam rec tr nuser fams g with
  | none => none
  | some j => if h : ∃ s, SlotOf rec tr nuser fams g (j, s)
    then (rec[fams[j]!.ri]?).map fun r => carrier (MJf r)
      (fams[j]!.lv.map (VLevel.eval ls)) r.b
      (keyArgs (M₁ M b (carrierFn M b)) ls fams[j]!.Ds ps.reverse) h.choose
    else none

noncomputable def allKeys (M : CInterp V) (b : SBlock) (rec : List RBlock) (tr : Translated)
    (nuser : Nat) (fams : List Fam) (MJf : RBlock → CInterp V) (ls : List Nat) (ps : List V)
    (g : Nat) : V :=
  (slotVal M b rec tr nuser fams MJf ls ps g).getD (carrier M ls b ps.reverse g)

/-- The arguments `Ds` lie in the parameter types of the container `r` at every valuation of our parameters. -/
def SlotExt (M : CInterp V) (b : SBlock) (MJf : RBlock → CInterp V) (lv : List VLevel) (Ds : List VExpr)
    (r : RBlock) : Prop :=
  ∀ {ls : List Nat} {ps : List V}, ls.length = b.uvars → Ext M ls b.params [] ps →
    Ext (MJf r) (lv.map (VLevel.eval ls)) r.b.params []
      (Ds.map (interp (M₁ M b (carrierFn M b)) ls · ps.reverse))

/-- `SlotExt` for every family below `K`. -/
def ExtUpTo (M : CInterp V) (b : SBlock) (rec : List RBlock) (fams : List Fam) (MJf : RBlock → CInterp V)
    (K : Nat) : Prop :=
  ∀ j, j < K → ∀ (hj : j < fams.length) {r : RBlock}, rec[fams[j].ri]? = some r →
    SlotExt M b MJf fams[j].lv fams[j].Ds r

theorem ExtUpTo.mono {M : CInterp V} {b : SBlock} {rec : List RBlock} {fams : List Fam}
    {MJf : RBlock → CInterp V} {K K' : Nat} (h : ExtUpTo M b rec fams MJf K') (hK : K ≤ K') :
    ExtUpTo M b rec fams MJf K := fun j hj => h j (Nat.lt_of_lt_of_le hj hK)

open Classical in
/-- `allKeys` at the auxiliary types the first `K` families stand for, the carrier elsewhere: the bound the frames of
the families below `K` are built against. -/
noncomputable def zTuple (M : CInterp V) (b : SBlock) (rec : List RBlock) (tr : Translated) (nuser : Nat)
    (fams : List Fam) (MJf : RBlock → CInterp V) (ls : List Nat) (ps : List V) (K : Nat) : Nat → V := fun s =>
  if nuser ≤ s ∧ Covered tr rec (fams.take K) (s - nuser) then allKeys M b rec tr nuser fams MJf ls ps s
  else carrier M ls b ps.reverse s

open Classical in
/-- `canonOverride`, except that an auxiliary type no family below `K` stands for reads as its key. -/
noncomputable def keyOv (M : CInterp V) (b : SBlock) (C : List Nat → List V → Nat → V) (ls : List Nat)
    (tr : Translated) (ps : List V) (rec : List RBlock) (fams : List Fam) (K : Nat) : CInterp V :=
  fun c lvls =>
    match tr.aux.find? (·.name == c) with
    | some a =>
      if ∃ g, tr.aux[g]? = some a ∧ ¬ Covered tr rec (fams.take K) g then
        Soulgem.lamTel M ls b.params (fun ρ => interp (M₁ M b C) ls a.key ρ) []
      else canonOverride M b C ls tr ps c lvls
    | none => canonOverride M b C ls tr ps c lvls

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

theorem slot_unique {d g : Nat} (hd : d < b.ntypes) (hg : g < b.ntypes)
    (h : (b.types[d]!).name = (b.types[g]!).name) : d = g := by
  have hnd := N.S.nodup
  have hd' : d < b.names.length := by rw [names_length]; exact hd
  have hg' : g < b.names.length := by rw [names_length]; exact hg
  have e1 : b.names[d] = (b.types[d]!).name := by
    simp only [SBlock.names, List.getElem_map]
    exact congrArg (·.name) (getElem_eq_getElem! hd)
  have e2 : b.names[g] = (b.types[g]!).name := by
    simp only [SBlock.names, List.getElem_map]
    exact congrArg (·.name) (getElem_eq_getElem! hg)
  exact (List.Nodup.getElem_inj (hi := hd') (hj := hg') hnd).mp (by rw [e1, e2, h])

theorem slot_ge {g : Nat} (hg : g < b.ntypes) {a : Aux} (ha : a ∈ tr.aux)
    (hn : (b.types[g]!).name = a.name) : nuser ≤ g := by
  by_cases h : nuser ≤ g
  · exact h
  · exfalso
    have hnd := N.S.nodup; rw [N.names_split] at hnd
    have hd := (List.nodup_append.mp hnd).2.2
    have h1 : (b.types[g]!).name ∈ (b.types.take nuser).map (·.name) := by
      have hg' : g < b.types.length := hg
      rw [← getElem_eq_getElem! hg']
      exact List.mem_map_of_mem (List.mem_iff_getElem.mpr ⟨g, by simp; omega, by simp⟩)
    exact hd _ h1 _ (List.mem_map_of_mem ha) hn

omit [SetTheory V] N in
theorem keyRel_lt {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {g σ : Nat}
    (h : KeyRel tr lv Ds r g σ) : g < tr.aux.length := by
  obtain ⟨_, -, ha, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp ha).1

omit N in
theorem slotFam_some {g j : Nat} (h : slotFam rec tr nuser fams g = some j) :
    (∃ s, SlotOf rec tr nuser fams g (j, s)) ∧ ∀ j' < j, ¬ ∃ s, SlotOf rec tr nuser fams g (j', s) := by
  unfold slotFam at h
  obtain ⟨hp, i, hi, hij, hmin⟩ := List.find?_eq_some_iff_getElem.mp h
  rw [List.getElem_range] at hij
  subst hij
  refine ⟨by simpa using hp, fun j' hj' hex => ?_⟩
  have := hmin j' hj'
  simp [hex] at this

omit N in
theorem slotFam_le {g j s : Nat} (h : SlotOf rec tr nuser fams g (j, s)) :
    ∃ j₀, slotFam rec tr nuser fams g = some j₀ ∧ j₀ ≤ j := by
  cases hf : slotFam rec tr nuser fams g with
  | none =>
    exfalso
    unfold slotFam at hf
    have := List.find?_eq_none.mp hf j (List.mem_range.mpr h.1)
    simp only [decide_eq_true_eq] at this
    exact this ⟨s, h⟩
  | some j₀ => exact ⟨j₀, rfl, Nat.le_of_not_lt fun hlt => (slotFam_some hf).2 j hlt ⟨s, h⟩⟩

omit N in
theorem allKeys_none {g : Nat} (h : auxAt tr nuser g = none) (ls : List Nat) (ps : List V) :
    allKeys M b rec tr nuser fams MJf ls ps g = carrier M ls b ps.reverse g := by
  have hno : slotFam rec tr nuser fams g = none := by
    cases hf : slotFam rec tr nuser fams g with
    | none => rfl
    | some j =>
      exfalso
      obtain ⟨⟨s, hj, hge, r, -, -, hk⟩, -⟩ := slotFam_some hf
      have hi := keyRel_lt hk
      unfold auxAt at h
      rw [ite_eq_right (by omega), List.getElem?_eq_getElem hi] at h
      cases h
  unfold allKeys slotVal
  rw [hno]; rfl

omit N in
theorem covered_take_mono {g j K : Nat} (h : Covered tr rec (fams.take j) g) (hjK : j ≤ K) :
    Covered tr rec (fams.take K) g := by
  obtain ⟨j', hj', r, hr, σ, hσ, hk⟩ := h
  have hj'K : j' < (fams.take K).length := by rw [List.length_take] at hj' ⊢; omega
  refine ⟨j', hj'K, r, ?_, σ, hσ, ?_⟩
  · simp only [List.getElem_take] at hr ⊢; exact hr
  · simp only [List.getElem_take] at hk ⊢; exact hk

omit N in
theorem covered_of_fam {g j K σ : Nat} (hj : j < fams.length) (hjK : j < K) {r : RBlock}
    (hr : rec[fams[j].ri]? = some r) (hσ : σ < r.b.ntypes) (hk : KeyRel tr fams[j].lv fams[j].Ds r g σ) :
    Covered tr rec (fams.take K) g := by
  refine ⟨j, by rw [List.length_take]; omega, r, ?_, σ, hσ, ?_⟩
  · simp only [List.getElem_take]; exact hr
  · simp only [List.getElem_take]; exact hk

theorem keyArgs_users {Ds : List VExpr} (hDs : ∀ D ∈ Ds, mentions (tr.aux.map (·.name)) D = false)
    {C₁ C₂ : List Nat → List V → Nat → V}
    (hC : ∀ s < b.ntypes, s < nuser → ∀ ls ρ, C₁ ls ρ s = C₂ ls ρ s) (ls : List Nat) (ρ : List V) :
    keyArgs (M₁ M b C₁) ls Ds ρ = keyArgs (M₁ M b C₂) ls Ds ρ := by
  unfold keyArgs
  congr 1
  refine List.map_congr_left fun D hD => interp_congr ?_ ρ
  refine (constsIn_of_mentions (hDs D hD)).mono fun c hc => M₁_agree fun s hs hn ls' ρ' => ?_
  by_cases hsu : s < nuser
  · exact hC s hs hsu ls' ρ'
  · exact absurd (hn ▸ N.aux_slot_name hs hsu) hc

theorem slotSpec {j : Nat} (hj : j < fams.length) {r : RBlock} (hr : rec[fams[j].ri]? = some r)
    {σ g : Nat} (hσ : σ < r.b.ntypes) (hk : KeyRel tr fams[j].lv fams[j].Ds r g σ) :
    ∃ a, tr.aux[g]? = some a ∧
      Slot rec b.nparams tr b nuser fams a (r.b.types[σ]!).name fams[j].lv fams[j].Ds r σ
        (nuser + g) := by
  obtain ⟨r', hr', ⟨hD, -, -, hdf, hslot⟩, -⟩ := N.famsOK.1 j hj
  rw [hr, Option.some.injEq] at hr'; subst hr'
  obtain ⟨a, t, tJ, ha, ht, htJ, hind, hnc, hcc⟩ := (hslot σ hσ).2 g hk
  have hk' := hk
  obtain ⟨a', key, ha', hkey, hka⟩ := hk'
  rw [ha, Option.some.injEq] at ha'; subst ha'
  have hrm : r ∈ rec := List.mem_of_getElem? hr
  have htJ' : r.b.types[σ]! = tJ := by
    rw [← getElem_eq_getElem! (show σ < r.b.types.length from hσ)]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans htJ)
  have hdl : nuser + g < b.ntypes := (List.getElem?_eq_some_iff.mp ht).1
  have ht' : b.types[nuser + g]! = t := by
    rw [← getElem_eq_getElem! hdl]
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans ht)
  refine ⟨a, ha, ⟨j, hj, rfl, rfl, hr, Nat.le_add_right _ _, by
    rw [Nat.add_sub_cancel_left]; exact hk, by
    rw [Nat.add_sub_cancel_left]; exact ha⟩, hrm, hσ, rfl, ⟨key, hkey, hka⟩,
    hdf, hdl,
    N.member_name ha hdl, hD, by rw [ht', htJ']; exact hind,
    by rw [ht', htJ']; exact hnc, ?_, ?_⟩
  all_goals
    intro q hq
    rw [ht'] at hq
    have hqJ : q < tJ.ctors.length := hnc ▸ hq
    have hc := hcc q hq hqJ
    simp only [RBlock.info]
    rw [htJ', getElem!_map' _ hqJ, ht', ← getElem_eq_getElem! hq, ← getElem_eq_getElem! hqJ]
  · exact hc.1
  · exact hc.2.1

theorem slot_of_index {i : Nat} (hi : i < tr.aux.length) :
    ∃ J lv Ds r m, Slot rec b.nparams tr b nuser fams tr.aux[i] J lv Ds r m (nuser + i) := by
  obtain ⟨j, hj, r, hr, σ, hσ, hk⟩ := N.famsOK.2 i hi
  obtain ⟨a, ha', hs⟩ := N.slotSpec hj hr hσ hk
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at ha'
  subst ha'
  exact ⟨_, _, _, r, σ, hs⟩

theorem aux_mem_spec {a : Aux} (ha : a ∈ tr.aux) : ∃ J lv Ds r m d,
    Slot rec b.nparams tr b nuser fams a J lv Ds r m d := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨J, lv, Ds, r, m, hs⟩ := N.slot_of_index hi
  exact ⟨J, lv, Ds, r, m, _, hs⟩

theorem aux : AllSpec rec b.nparams tr b nuser fams := fun _ ha => N.aux_mem_spec ha

theorem auxSpec_at {g : Nat} {a : Aux} (h : auxAt tr nuser g = some a) :
    a ∈ tr.aux ∧ ∃ J lv Ds r m, Slot rec b.nparams tr b nuser fams a J lv Ds r m g := by
  unfold auxAt at h
  split at h; · cases h
  rename_i hge
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨J, lv, Ds, r, m, hs⟩ := N.slot_of_index hi
  rw [Nat.add_sub_cancel' (Nat.le_of_not_lt hge)] at hs
  exact ⟨List.getElem_mem hi, J, lv, Ds, r, m, hs⟩

theorem argsTyped {a : Aux} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m d : Nat}
    (hf : FamLink rec tr nuser fams a lv Ds r m d) :
    ∃ earlier, ArgsTyped (ArgTyped tr b nuser env envT earlier) (r.b.params.map (·.instL lv)) Ds := by
  obtain ⟨j, hj, rfl, rfl, hr, -⟩ := hf
  obtain ⟨r', hr', -, hargs⟩ := N.famsOK.1 j hj
  rw [hr, Option.some.injEq] at hr'; subst hr'
  exact ⟨_, hargs⟩

theorem modelT : IsModel (M₃ M b) envT ∧ Good envT := N.S.model_add N.hT

theorem envT_agree : ∀ c, Dom env c → M₃ M b c = M c := fun c hc => by
  obtain ⟨e₂, e₃, h2, h3, he⟩ := N.envT_split
  rw [BlockModel.Setting.hag₃₁ h2 h3 c (Dom.mono N.S.le₁ hc)]
  exact N.S.agree hc

/-- `arg_dom` for an argument typed in the translated block. -/
theorem arg_dom_T {D A : VExpr} (hT : envT.HasType b.uvars b.params.reverse D A) :
    ConstsIn (fun c => c ∉ keyHidden tr b nuser → Dom env₁ c ∨ c ∈ b.ctors.map (·.name)) D := by
  obtain ⟨e₂, e₃, h2, h3, he⟩ := N.envT_split
  have hdomT : ∀ c, Dom env c → Dom envT c := fun c h => by
    rw [he]; exact dom_iotaFold.mpr (Dom.mono (VEnv.LE.trans N.S.le₁
      (VEnv.LE.trans (addFold_spec h2).2.2.1 (addFold_spec h3).2.2.1)) h)
  have hcT : ConstsIn (Dom envT) D :=
    (IsDefEq.constsIn N.modelT.2.2 hT
      fun B hB => (N.S.params_consts' B (List.mem_reverse.mp hB)).mono hdomT).1
  refine hcT.mono fun c hc hnh => ?_
  rw [he, dom_iotaFold] at hc
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc
  rcases (addFold_spec h3).2.2.2.1 c ci hci with ⟨x, hx, hxc, -⟩ | h₂
  · exfalso; apply hnh
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hx
    simp only [keyHidden, auxNames, List.mem_append, List.mem_map]
    exact Or.inr ⟨d', hd', hxc⟩
  rcases (addFold_spec h2).2.2.2.1 c ci h₂ with ⟨x, hx, hxc, -⟩ | h₁
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
    exact Or.inr (hxc ▸ List.mem_map.mpr ⟨c', hc', rfl⟩)
  · exact Or.inl (by unfold Dom; rw [h₁]; simp)

omit [SetTheory V] N in
theorem ctor_of_user {c : Name} (h : c ∈ ((b.types.take nuser).flatMap (·.ctors)).map (·.name)) :
    c ∈ b.ctors.map (·.name) := by
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
  refine List.mem_map.mpr ⟨c', ?_, rfl⟩
  rw [b.ctors_split nuser]; exact List.mem_append_left _ hc'

/-- An argument names, outside the hidden names, only constants of `env₁` and constructors of the block, whichever
environment types it. -/
theorem arg_dom {earlier : Nat → Prop} {D A : VExpr}
    (h : ArgTyped tr b nuser env envT earlier D A) :
    ConstsIn (fun c => c ∉ keyHidden tr b nuser → Dom env₁ c ∨ c ∈ b.ctors.map (·.name)) D := by
  rcases h with hT | ⟨cs, envR, hcs, hR, -, -, hdom⟩
  · exact N.arg_dom_T hT
  · rw [addRestored_eq] at hR
    refine constsIn_of_mentions_imp fun c hc _ => ?_
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hdom c hc)
    rcases (addFold_spec hR).2.2.2.1 c ci hci with ⟨x, hx, rfl, -⟩ | h₀
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take ht)
        refine Or.inl ?_
        have h := N.S.type_dom (j := k) hk
        rw [← getElem_eq_getElem! hk] at h
        exact h
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
        exact Or.inr (NWF.ctor_of_user (List.mem_map_of_mem (hcs c' hc').1))
    · exact Or.inl (Dom.mono N.S.le₁ (by unfold Dom; rw [h₀]; simp))

/-- An argument is closed over the parameters, whichever environment types it. -/
theorem arg_closed {earlier : Nat → Prop} {D A : VExpr}
    (h : ArgTyped tr b nuser env envT earlier D A) : D.ClosedN b.nparams := by
  rcases h with hT | ⟨-, -, -, -, -, hc, -⟩
  · have := (hT.closedN' N.modelT.2.1 N.S.params_ctx_closed).1
    rwa [List.length_reverse] at this
  · exact hc

theorem key_dom {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock}
    {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) :
    ∀ D ∈ Ds, ConstsIn (fun c => (Dom env₁ c ∨ c ∈ b.ctors.map (·.name)) ∧
      c ∉ keyHidden tr b nuser) D := by
  obtain ⟨_, hkt⟩ := N.argsTyped hs.link
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hD
  exact ((N.arg_dom (hkt.2 i hi (by simpa [hkt.1] using hi))).and
    (constsIn_of_mentions (hs.hidden _ hD))).mono fun c ⟨hc, hnh⟩ => ⟨hc hnh, hnh⟩

theorem key_closed' {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock}
    {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) : a.key.ClosedN b.nparams := by
  obtain ⟨_, hkt⟩ := N.argsTyped hs.link
  refine key_closed (N.canon r hs.mem) hs fun D hD => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hD
  exact N.arg_closed (hkt.2 i hi (by simpa [hkt.1] using hi))

omit [SetTheory V] N in
theorem user_of_key {c : Name} (hc : c ∈ b.ctors.map (·.name)) (hnh : c ∉ keyHidden tr b nuser) :
    c ∈ ((b.types.take nuser).flatMap (·.ctors)).map (·.name) := by
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  rw [b.ctors_split nuser] at hc'
  rcases List.mem_append.mp hc' with hu | ha
  · exact List.mem_map.mpr ⟨c', hu, rfl⟩
  · exfalso; apply hnh
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp ha
    simp only [keyHidden, auxNames, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inl (Or.inr ⟨t, ht, c', hct, rfl⟩)

theorem key_agree {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock}
    {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d)
    {X : List Nat → List V → Nat → V}
    (hX : ∀ s < b.ntypes, s < nuser → ∀ ls ρ, X ls ρ s = carrier M ls b ρ s) :
    ∀ D ∈ Ds, ConstsIn (fun c => M₁ M b X c = M₃ M b c) D := by
  obtain ⟨e₂, e₃, h2, h3, he⟩ := N.envT_split
  refine fun D hD => (N.key_dom hs D hD).mono fun c ⟨hc, hnh⟩ => ?_
  rcases hc with hdom₁ | hcm
  · rw [BlockModel.Setting.hag₃₁ h2 h3 c hdom₁]
    refine M₁_agree fun s hs' hsn ls ρ => ?_
    by_cases hsu : s < nuser
    · exact hX s hs' hsu ls ρ
    · exfalso; apply hnh
      simp only [keyHidden, auxNames, List.mem_append]
      exact Or.inl (Or.inl (hsn ▸ N.aux_slot_name hs' hsu))
  · have hnn : c ∉ b.names := fun hn =>
      (List.nodup_append.mp N.S.hwf.syn.nodup).2.2 _ hn _ hcm rfl
    rw [M₁_other hnn, BlockModel.Setting.hag₃ h3 c (BlockModel.Setting.ctor_dom h2 hcm)]
    exact N.base c hcm

/-- `SlotExt` read through any tuple that is the carrier at the user types. -/
theorem keyExt_at_of {lv : List VLevel} {Ds : List VExpr} {r : RBlock} (hE : SlotExt M b MJf lv Ds r)
    {a : Aux} {J : Name} {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d)
    {ls : List Nat} {ps : List V}
    (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps) {X : List Nat → List V → Nat → V}
    (hX : ∀ s < b.ntypes, s < nuser → ∀ ls ρ, X ls ρ s = carrier M ls b ρ s) :
    Ext (MJf r) (lv.map (VLevel.eval ls)) r.b.params []
      (Ds.map (interp (M₁ M b X) ls · ps.reverse)) := by
  have e := congrArg List.reverse (N.keyArgs_users (C₂ := carrierFn M b) hs.dsfree hX ls ps.reverse)
  simp only [keyArgs, List.reverse_reverse] at e
  rw [e]; exact hE hl hps

theorem link_fam {a : Aux} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m d : Nat}
    (hf : FamLink rec tr nuser fams a lv Ds r m d) :
    lv.length = r.b.uvars ∧ b.level ≈ r.b.level.inst lv := by
  obtain ⟨j, hj, rfl, rfl, hr, -⟩ := hf
  obtain ⟨r', hr', ⟨-, hlv, hlev, -, -⟩, -⟩ := N.famsOK.1 j hj
  rw [hr, Option.some.injEq] at hr'; subst hr'
  exact ⟨hlv, hlev⟩

theorem link_ctorCorr {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock}
    {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) {j : Nat}
    (hj : j < fams.length) (hlv : fams[j].lv = lv) (hDs : fams[j].Ds = Ds)
    (hr : rec[fams[j].ri]? = some r) (hk : KeyRel tr lv Ds r (d - nuser) m) :
    ∀ q < (b.types[d]!).ctors.length, Spec.CtorCorr tr b nuser { ri := fams[j].ri, lv, Ds }
      (Covered tr rec (fams.take j)) r a (r.b.types[m]!) ((b.types[d]!).ctors[q]!)
      ((r.b.types[m]!).ctors[q]!) := by
  intro q hq
  obtain ⟨r', hr', ⟨-, -, -, -, hslot⟩, -⟩ := N.famsOK.1 j hj
  rw [hr, Option.some.injEq] at hr'; subst hr'
  subst hlv hDs
  obtain ⟨a', t, tJ, ha', ht, htJ, -, hnc, hcc⟩ := (hslot m hs.m_lt).2 _ hk
  obtain ⟨-, -, -, -, -, hge, -, haux⟩ := hs.link
  rw [haux, Option.some.injEq] at ha'
  subst ha'
  rw [Nat.add_sub_cancel' hge] at ht
  have et : b.types[d]! = t := by
    rw [← getElem_eq_getElem! hs.hd]; exact Option.some.inj ((List.getElem?_eq_getElem
        _).symm.trans ht)
  have hmr : m < r.b.ntypes := (List.getElem?_eq_some_iff.mp htJ).1
  have etJ : r.b.types[m]! = tJ := by
    rw [← getElem_eq_getElem! hmr]; exact Option.some.inj ((List.getElem?_eq_getElem
        _).symm.trans htJ)
  rw [et] at hq ⊢
  rw [etJ, ← getElem_eq_getElem! hq, ← getElem_eq_getElem! (hnc ▸ hq)]
  exact hcc q hq (hnc ▸ hq)

theorem lev_aux {a : Aux} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m d : Nat}
    (hf : FamLink rec tr nuser fams a lv Ds r m d) (ls : List Nat) :
    lev ls b = lev (lv.map (VLevel.eval ls)) r.b := by
  unfold lev
  rw [congrFun (N.link_fam hf).2 ls, VLevel.eval_inst]

end NWF

theorem Slot.auxAt_eq {rec : List RBlock} {n : Nat} {tr : Translated} {b : SBlock} {nuser : Nat}
    {fams : List Fam} {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock}
    {m d : Nat} (hs : Slot rec n tr b nuser fams a J lv Ds r m d) : auxAt tr nuser d = some a := by
  obtain ⟨-, -, -, -, -, hge, -, haux⟩ := hs.link
  unfold auxAt; rw [ite_eq_right (by omega)]; exact haux

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

omit [SetTheory V] N in
theorem m_lt {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m d : Nat}
    (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) : m < r.b.ntypes := hs.m_lt

omit N in
theorem patch_user (ls : List Nat) (ps : List V) :
    ∀ s < b.ntypes, s < nuser → ∀ ls' ρ',
      patch M b ls ps.reverse (allKeys M b rec tr nuser fams MJf ls ps) ls' ρ' s =
          carrier M ls' b ρ' s :=
  fun s _ hsu ls' ρ' => by
    by_cases h' : ls' = ls ∧ ρ' = ps.reverse
    · obtain ⟨rfl, rfl⟩ := h'
      rw [patch_at, NWF.allKeys_none (by unfold auxAt; rw [ite_eq_left hsu])]
    · simp [patch, h']

theorem keyArgs_patch {Ds : List VExpr} (hDs : ∀ D ∈ Ds, mentions (tr.aux.map (·.name)) D = false)
    (ls : List Nat) (ps : List V) (ρ : List V) :
    keyArgs (M₁ M b (patch M b ls ps.reverse (allKeys M b rec tr nuser fams MJf ls ps))) ls Ds ρ =
      keyArgs (M₁ M b (carrierFn M b)) ls Ds ρ :=
  N.keyArgs_users hDs (NWF.patch_user (rec := rec) (tr := tr) (fams := fams) (MJf := MJf) ls ps) ls ρ

omit N in
theorem patch_user_of {ls : List Nat} {ps : List V} {XB : Nat → V}
    (hXu : ∀ s, s < nuser → XB s = carrier M ls b ps.reverse s) :
    ∀ s < b.ntypes, s < nuser → ∀ ls' ρ', patch M b ls ps.reverse XB ls' ρ' s = carrier M ls' b ρ' s :=
  fun s _ hsu ls' ρ' => by
    by_cases h' : ls' = ls ∧ ρ' = ps.reverse
    · obtain ⟨rfl, rfl⟩ := h'
      rw [patch_at, hXu s hsu]
    · simp [patch, h']

theorem keyArgs_patch_of {Ds : List VExpr} (hDs : ∀ D ∈ Ds, mentions (tr.aux.map (·.name)) D = false)
    {ls : List Nat} {ps : List V} {XB : Nat → V}
    (hXu : ∀ s, s < nuser → XB s = carrier M ls b ps.reverse s) (ρ : List V) :
    keyArgs (M₁ M b (patch M b ls ps.reverse XB)) ls Ds ρ = keyArgs (M₁ M b (carrierFn M b)) ls Ds ρ :=
  N.keyArgs_users hDs (patch_user_of (M := M) (b := b) hXu) ls ρ

end NWF

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

theorem cert_length : tr.types.length = b.types.length := by
  have := congrArg List.length N.cert.2.2; simpa using this.symm

theorem cert_get (i : Nat) (hi : i < b.types.length) :
    (tr.types[i]'(N.cert_length ▸ hi)).name = (b.types[i]).name ∧
      (tr.types[i]'(N.cert_length ▸ hi)).ctors = (b.types[i]).ctors.map fun c =>
          (c.name, c.type) := by
  have h := congrArg (·[i]?) N.cert.2.2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (N.cert_length ▸ hi), Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.2.symm⟩

theorem ctor_not_name {c : Name} (hc : c ∈ (b.types.drop nuser).flatMap (·.ctors.map (·.name))) :
    c ∉ b.names := by
  have hnd := N.S.hwf.syn.nodup
  have hc' : c ∈ b.ctors.map (·.name) := by
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hct
    exact List.mem_map.mpr ⟨c', List.mem_flatMap.mpr ⟨t, List.mem_of_mem_drop ht, hc'⟩, rfl⟩
  exact fun hn => (List.nodup_append.mp hnd).2.2 _ hn _ hc' rfl

theorem auxCtor_iff (c : Name) :
    (tr.auxOfCtor? c).isSome ↔ c ∈ (b.types.drop nuser).flatMap (·.ctors.map (·.name)) := by
  unfold Translated.auxOfCtor?
  rw [List.find?_isSome]
  constructor
  · rintro ⟨a, ha, hp⟩
    cases ht : tr.types.find? (·.name == a.name) with
    | none => simp [ht] at hp
    | some t =>
      simp only [ht, Option.any_some, List.any_eq_true, beq_iff_eq] at hp
      obtain ⟨p, hp, rfl⟩ := hp
      obtain ⟨htn, i, hi, rfl, _⟩ := List.find?_eq_some_iff_getElem.mp ht
      simp only [beq_iff_eq] at htn
      have hib : i < b.types.length := N.cert_length ▸ hi
      obtain ⟨hname, hctors⟩ := N.cert_get i hib
      have hge : nuser ≤ i := N.slot_ge hib ha (by
        rw [← getElem_eq_getElem! hib, ← hname, htn])
      rw [hctors] at hp
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hp
      refine List.mem_flatMap.mpr ⟨b.types[i], ?_, List.mem_map_of_mem hc'⟩
      exact List.mem_iff_getElem.mpr ⟨i - nuser, by simp; omega, by
        rw [List.getElem_drop]; congr 1; omega⟩
  · intro h
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hj' : nuser + j < b.types.length := by simp at hj; omega
    have et : (b.types.drop nuser)[j] = b.types[nuser + j] := List.getElem_drop ..
    have hmem : (b.types[nuser + j]).name ∈ tr.aux.map (·.name) := by
      rw [← N.drop_names, ← et]; exact List.mem_map_of_mem (List.getElem_mem _)
    obtain ⟨a, ha, han⟩ := List.mem_map.mp hmem
    refine ⟨a, ha, ?_⟩
    have hi : nuser + j < tr.types.length := N.cert_length ▸ hj'
    have hfind : tr.types.find? (·.name == a.name) = some (tr.types[nuser + j]'hi) := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨?_, nuser + j, hi, rfl, fun k hk => ?_⟩
      · simp [(N.cert_get _ hj').1, han]
      · have hkb : k < b.types.length := by omega
        have hne : (b.types[k]).name ≠ (b.types[nuser + j]).name := fun e => by
          have := N.slot_unique (d := k) (g := nuser + j) hkb hj' (by
            rw [← getElem_eq_getElem! hkb,
              ← getElem_eq_getElem! hj', e])
          omega
        simp only [(N.cert_get k hkb).1, han, Bool.not_eq_true', beq_eq_false_iff_ne]
        intro e; apply hne; first | exact e | exact e.trans han.symm | exact e.trans han
    rw [hfind]
    simp only [Option.any_some, List.any_eq_true, beq_iff_eq, (N.cert_get _ hj').2]
    rw [et] at hct
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hct
    exact ⟨_, List.mem_map_of_mem hc', rfl⟩

end NWF

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

theorem ns_iff (c : Name) :
    c ∈ auxNs tr b nuser ↔ ((tr.aux.find? (·.name == c)).isSome ∨ (tr.auxOfCtor? c).isSome) := by
  unfold auxNs auxNames
  rw [List.mem_append, N.auxCtor_iff, List.find?_isSome]
  simp only [List.mem_map, beq_iff_eq]

theorem key_fresh {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m d : Nat}
    (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) :
    ConstsIn (fun c => c ∉ tr.aux.map (·.name)) a.key := by
  obtain ⟨k, -, he, -, hkc, -⟩ := hs.read (N.canon r hs.mem)
  refine EqL.constsIn he (constsIn_subst (constsIn_argSubst fun D hD =>
    constsIn_of_mentions (hs.dsfree D hD)) (constsIn_instL.mpr (hkc.mono fun c hc hm => ?_)))
  exact N.S.not_name hc (by rw [N.names_split]; exact List.mem_append_right _ hm)

theorem aux_length : tr.aux.length = b.ntypes - nuser := by
  have := congrArg List.length N.drop_names
  simp only [List.length_map, List.length_drop] at this
  exact this.symm

theorem find_type {g : Nat} (hg : g < b.types.length) :
    tr.types.find? (·.name == (b.types[g]).name) = some (tr.types[g]'(N.cert_length ▸ hg)) := by
  refine List.find?_eq_some_iff_getElem.mpr ⟨by simp [(N.cert_get g hg).1], g, N.cert_length ▸ hg,
    rfl, fun k hk => ?_⟩
  have hkb : k < b.types.length := by omega
  have hne : (b.types[k]).name ≠ (b.types[g]).name := fun e => by
    have := N.slot_unique (d := k) (g := g) hkb hg (by
      rw [← getElem_eq_getElem! hkb, ← getElem_eq_getElem! hg, e])
    omega
  simpa [(N.cert_get k hkb).1] using hne

theorem auxCtor_not_aux {c : Name} {a : Aux} (h : tr.auxOfCtor? c = some a) :
    tr.aux.find? (·.name == c) = none := by
  have hc := (N.auxCtor_iff c).mp (by simp [h])
  rw [List.find?_eq_none]
  intro a' ha' hn
  simp only [beq_iff_eq] at hn
  apply N.ctor_not_name hc
  rw [N.names_split, ← hn]
  exact List.mem_append_right _ (List.mem_map_of_mem ha')

theorem auxCtor_none_of_dom {c : Name} (hc : Dom env₁ c) : tr.auxOfCtor? c = none := by
  cases h : tr.auxOfCtor? c with
  | none => rfl
  | some a =>
    exfalso
    have hm := (N.auxCtor_iff c).mp (by simp [h])
    have hd := N.S.dom_of_dom₁ hc (N.ctor_not_name hm)
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hm
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hct
    have hf := List.all_eq_true.mp N.fresh.1 t ht
    have := List.all_eq_true.mp hf c' hc'
    simp only [Option.isNone_iff_eq_none] at this
    exact hd this

end NWF

theorem getElem!_of_some {l : List Nat} {i g : Nat} (h : l[i]? = some g) : l[i]! = g := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [← getElem_eq_getElem! hi, he]

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

/-! ### One auxiliary type, several slots

`FamsOK` lets one auxiliary type stand for several slots (the kernel's one auxiliary type per instantiated key). A
slot's record carrier at the parameters `ps` reads as the auxiliary type's key (`slot_view`, from `aux_keys` with the
auxiliary type set to that carrier), so two slots of one auxiliary type give one family (`slot_agree`). -/

/-- The record carrier a slot reads lies in the family space of the auxiliary type's indices. -/
theorem slot_mem {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m d : Nat}
    (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) (ls : List Nat) (ps : List V) :
    carrier (MJf r) (lv.map (VLevel.eval ls)) r.b
        (keyArgs (M₁ M b (carrierFn M b)) ls Ds ps.reverse) m ∈ˢ
      famSpace (lev ls b) (Is M ls b ps.reverse d) := by
  rw [N.lev_aux hs.link ls, aux_Is N.S (N.canon r hs.mem) hs (NWF.m_lt hs) (carrierFn M b) ls ps.reverse]
  exact carrier_mem m (NWF.m_lt hs)

/-- At the parameters `ps`, the auxiliary type of a slot set to the slot's record carrier is the interpretation of its
key. -/
theorem slot_view {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps)
    {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m d : Nat}
    (hE : SlotExt M b MJf lv Ds r) (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) :
    lamTel M ls (b.types[d]!).indices (fun ρ => app (carrier (MJf r) (lv.map (VLevel.eval ls)) r.b
        (keyArgs (M₁ M b (carrierFn M b)) ls Ds ps.reverse) m) (mkTower (ρ.take (nidx b d)).reverse))
      ps.reverse = interp (M₁ M b (carrierFn M b)) ls a.key ps.reverse := by
  obtain ⟨_, _, _, _, _, hdu, _, _⟩ := hs.link
  have hu : ∀ s < b.ntypes, s < nuser → ∀ ls' ρ',
      patch M b ls ps.reverse (fun x => if x = d then carrier (MJf r) (lv.map (VLevel.eval ls)) r.b
        (keyArgs (M₁ M b (carrierFn M b)) ls Ds ps.reverse) m else carrier M ls b ps.reverse x) ls' ρ' s =
        carrier M ls' b ρ' s := fun s _ hsu ls' ρ' => by
    by_cases h' : ls' = ls ∧ ρ' = ps.reverse
    · obtain ⟨rfl, rfl⟩ := h'
      have hne : s ≠ d := by omega
      simp only [patch_at, hne, ↓reduceIte]
    · simp [patch, h']
  have hkey := aux_keys N.S (N.canon r hs.mem) hs (NWF.m_lt hs) N.S.nodup (N.link_fam hs.link).1 hps
    (N.keyExt_at_of hE hs hl hps hu)
    (by simp only [patch_at, ↓reduceIte]
        rw [N.keyArgs_users (C₂ := carrierFn M b) hs.dsfree hu])
  have ed : b.types[d]! = b.types[d]'hs.hd := by rw [← getElem_eq_getElem! hs.hd]
  have hname : a.name = (b.types[d]'hs.hd).name := by rw [← ed, hs.name]
  rw [hname, M₁_type N.S.nodup hs.hd] at hkey
  unfold former at hkey
  rw [apps_lamTel hps, List.append_nil] at hkey
  simp only [patch_at, ↓reduceIte] at hkey
  refine hkey.trans ?_
  refine interp_congr ((N.key_fresh hs).mono fun c hc => M₁_agree fun s hs' hn ls' ρ' => ?_) _
  by_cases hsu : s < nuser
  · exact hu s hs' hsu ls' ρ'
  · exact absurd (hn ▸ N.aux_slot_name hs' hsu) hc

/-- Two slots of one auxiliary type read one record carrier at the parameters `ps`. -/
theorem slot_agree {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps)
    {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m : Nat}
    {a' : Aux} {J' : Name} {lv' : List VLevel} {Ds' : List VExpr} {r' : RBlock} {m' d : Nat}
    (hE : SlotExt M b MJf lv Ds r) (hE' : SlotExt M b MJf lv' Ds' r')
    (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d)
    (hs' : Slot rec b.nparams tr b nuser fams a' J' lv' Ds' r' m' d) :
    carrier (MJf r) (lv.map (VLevel.eval ls)) r.b
        (keyArgs (M₁ M b (carrierFn M b)) ls Ds ps.reverse) m =
      carrier (MJf r') (lv'.map (VLevel.eval ls)) r'.b
        (keyArgs (M₁ M b (carrierFn M b)) ls Ds' ps.reverse) m' := by
  have haa : a' = a := Option.some.inj (hs'.auxAt_eq.symm.trans hs.auxAt_eq)
  subst haa
  have e := (N.slot_view hl hps hE hs).trans (N.slot_view hl hps hE' hs').symm
  refine famSpace_ext (N.slot_mem hs ls ps) (N.slot_mem hs' ls ps) fun t ht => ?_
  obtain ⟨ys, hys, rfl⟩ := (mem_extSet M ls).mp ht
  have e' := congrArg (ys.foldl app) e
  rw [apps_lamTel hys, apps_lamTel hys] at e'
  have hyl : ys.reverse.length = nidx b d := by
    rw [List.length_reverse, Ext.length_eq _ _ hys]; rfl
  simpa only [List.take_left' hyl, List.reverse_reverse] using e'

/-- `allKeys` at an auxiliary type key-related to a slot of family `j` is that slot's record carrier, given the
arguments of the families up to `j` (the least family it stands for may be earlier). -/
theorem allKeys_slotK {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps)
    {j : Nat} (hX : ExtUpTo M b rec fams MJf (j + 1))
    (hj : j < fams.length) {r : RBlock} (hr : rec[fams[j].ri]? = some r) {s g : Nat}
    (hs : s < r.b.ntypes) (hk : KeyRel tr fams[j].lv fams[j].Ds r g s) :
    allKeys M b rec tr nuser fams MJf ls ps (nuser + g) = carrier (MJf r)
      (fams[j].lv.map (VLevel.eval ls)) r.b
      (keyArgs (M₁ M b (carrierFn M b)) ls fams[j].Ds ps.reverse) s := by
  have hso : SlotOf rec tr nuser fams (nuser + g) (j, s) :=
    ⟨hj, Nat.le_add_right _ _, r, hr, hs, by rw [Nat.add_sub_cancel_left]; exact hk⟩
  obtain ⟨j₀, hf, hj₀⟩ := slotFam_le hso
  have hex := (slotFam_some hf).1
  unfold allKeys slotVal
  rw [hf]
  dsimp only
  rw [dite_eq_left hex]
  have hsp := hex.choose_spec
  generalize hex.choose = s₀ at hsp ⊢
  obtain ⟨hj0, -, r0, hr0, hs0l, hk0⟩ := hsp
  rw [Nat.add_sub_cancel_left] at hk0
  rw [← getElem_eq_getElem! hj0, hr0]
  obtain ⟨_, -, hs0⟩ := N.slotSpec hj0 hr0 hs0l hk0
  obtain ⟨_, -, hs1⟩ := N.slotSpec hj hr hs hk
  exact N.slot_agree hl hps (hX j₀ (by omega) hj0 hr0) (hX j (by omega) hj hr) hs0 hs1

/-- `allKeys` lies in the tuple space at every valuation: the slot it reads has the auxiliary type's index family. -/
theorem allKeys_mem (ls : List Nat) (ps : List V) :
    InTupleSpace (lev ls b) b.ntypes (Is M ls b ps.reverse) (allKeys M b rec tr nuser fams MJf
        ls ps) := by
  intro g hg
  unfold allKeys slotVal
  cases hf : slotFam rec tr nuser fams g with
  | none => exact carrier_mem g hg
  | some j =>
    dsimp only
    by_cases hex : ∃ s, SlotOf rec tr nuser fams g (j, s)
    · rw [dite_eq_left hex]
      have hsp := hex.choose_spec
      generalize hex.choose = s₀ at hsp ⊢
      obtain ⟨hj, hge, r, hr, hsl, hk⟩ := hsp
      rw [← getElem_eq_getElem! hj, hr]
      obtain ⟨_, -, hs1⟩ := N.slotSpec hj hr hsl hk
      rw [Nat.add_sub_cancel' hge] at hs1
      exact N.slot_mem hs1 ls ps
    · rw [dite_eq_right hex]; exact carrier_mem g hg

end NWF

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

theorem aux_idx_inj {g g' : Nat} {a a' : Aux} (ha : tr.aux[g]? = some a) (ha' : tr.aux[g']? = some a')
    (hn : a.name = a'.name) : g = g' := by
  have hnd := N.S.nodup; rw [N.names_split] at hnd
  have hd := (List.nodup_append.mp hnd).2.1
  obtain ⟨hg, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hg', rfl⟩ := List.getElem?_eq_some_iff.mp ha'
  exact (List.Nodup.getElem_inj (hi := by simpa using hg) (hj := by simpa using hg') hd).mp
    (by simpa using hn)

theorem aux_find {g : Nat} {a : Aux} (ha : tr.aux[g]? = some a) : tr.aux.find? (·.name == a.name) = some a := by
  cases hf : tr.aux.find? (·.name == a.name) with
  | none => exact absurd (List.find?_eq_none.mp hf a (List.mem_of_getElem? ha)) (by simp)
  | some a' =>
    have hn : a'.name = a.name := by simpa using List.find?_some hf
    obtain ⟨g', hg', rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
    have hi := N.aux_idx_inj (List.getElem?_eq_getElem hg') ha hn
    subst hi
    rw [List.getElem?_eq_getElem hg'] at ha
    exact congrArg some (Option.some.inj ha)

omit N in
theorem zTuple_cov {ls : List Nat} {ps : List V} {K s : Nat} (hge : nuser ≤ s)
    (hc : Covered tr rec (fams.take K) (s - nuser)) :
    zTuple M b rec tr nuser fams MJf ls ps K s = allKeys M b rec tr nuser fams MJf ls ps s := by
  unfold zTuple; rw [ite_eq_left ⟨hge, hc⟩]

omit N in
theorem zTuple_of_not {ls : List Nat} {ps : List V} {K s : Nat}
    (h : ¬ (nuser ≤ s ∧ Covered tr rec (fams.take K) (s - nuser))) :
    zTuple M b rec tr nuser fams MJf ls ps K s = carrier M ls b ps.reverse s := by
  unfold zTuple; rw [ite_eq_right h]

omit N in
theorem zTuple_user {ls : List Nat} {ps : List V} {K : Nat} :
    ∀ s, s < nuser → zTuple M b rec tr nuser fams MJf ls ps K s = carrier M ls b ps.reverse s :=
  fun _ hs => zTuple_of_not fun h => absurd h.1 (by omega)

omit N in
theorem patch_zTuple_user (ls : List Nat) (ps : List V) (K : Nat) :
    ∀ s < b.ntypes, s < nuser → ∀ ls' ρ',
      patch M b ls ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K) ls' ρ' s = carrier M ls' b ρ' s :=
  patch_user_of fun s hs => zTuple_user s hs

theorem keyArgs_patchZ {Ds : List VExpr} (hDs : ∀ D ∈ Ds, mentions (tr.aux.map (·.name)) D = false)
    (ls : List Nat) (ps : List V) (K : Nat) (ρ : List V) :
    keyArgs (M₁ M b (patch M b ls ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K))) ls Ds ρ =
      keyArgs (M₁ M b (carrierFn M b)) ls Ds ρ :=
  N.keyArgs_patch_of hDs (fun s hs => zTuple_user s hs) ρ

omit N in
/-- `zTuple` is `allKeys` wherever no auxiliary type sits or an earlier family covers it. -/
theorem zTuple_allKeys {ls : List Nat} {ps : List V} {j K s : Nat} (hjK : j ≤ K)
    (h : auxAt tr nuser s = none ∨ (nuser ≤ s ∧ Covered tr rec (fams.take j) (s - nuser))) :
    zTuple M b rec tr nuser fams MJf ls ps K s = allKeys M b rec tr nuser fams MJf ls ps s := by
  rcases h with hn | ⟨hge, hc⟩
  · rw [NWF.allKeys_none hn]
    refine zTuple_of_not fun ⟨hge, j', _, _, _, _, _, hk⟩ => ?_
    have hi := keyRel_lt hk
    unfold auxAt at hn
    rw [ite_eq_right (by omega), List.getElem?_eq_getElem hi] at hn
    cases hn
  · exact zTuple_cov hge (covered_take_mono hc hjK)

theorem zTuple_mem (ls : List Nat) (ps : List V) (K : Nat) :
    InTupleSpace (lev ls b) b.ntypes (Is M ls b ps.reverse) (zTuple M b rec tr nuser fams MJf ls ps K) := by
  intro g hg
  unfold zTuple
  split
  · exact N.allKeys_mem ls ps g hg
  · exact carrier_mem g hg

theorem zTuple_full (ls : List Nat) (ps : List V) :
    zTuple M b rec tr nuser fams MJf ls ps fams.length = allKeys M b rec tr nuser fams MJf ls ps := by
  funext s
  by_cases h : nuser ≤ s ∧ Covered tr rec (fams.take fams.length) (s - nuser)
  · exact zTuple_cov h.1 h.2
  · rw [zTuple_of_not h]
    cases hax : auxAt tr nuser s with
    | none => rw [NWF.allKeys_none hax]
    | some a =>
      exfalso
      unfold auxAt at hax
      split at hax; · cases hax
      rename_i hge
      have hi := (List.getElem?_eq_some_iff.mp hax).1
      rw [List.take_of_length_le (Nat.le_refl _)] at h
      exact h ⟨by omega, N.famsOK.2 _ hi⟩

omit N in
theorem keyOv_of_none {C : List Nat → List V → Nat → V} {ls : List Nat} {ps : List V} {K : Nat} {c : Name}
    (h : tr.aux.find? (·.name == c) = none) :
    keyOv M b C ls tr ps rec fams K c = canonOverride M b C ls tr ps c := by
  funext lvls; unfold keyOv; rw [h]

omit N in
theorem keyOv_of_cov {C : List Nat → List V → Nat → V} {ls : List Nat} {ps : List V} {K : Nat} {c : Name}
    (h : ∀ g a, tr.aux[g]? = some a → a.name = c → Covered tr rec (fams.take K) g) :
    keyOv M b C ls tr ps rec fams K c = canonOverride M b C ls tr ps c := by
  funext lvls; unfold keyOv
  split
  · rename_i a hf
    have hn : a.name = c := by simpa using List.find?_some hf
    rw [ite_eq_right fun ⟨g, ha, hnc⟩ => hnc (h g a ha hn)]
  · rfl

theorem keyOv_full {C : List Nat → List V → Nat → V} (ls : List Nat) (ps : List V) :
    keyOv M b C ls tr ps rec fams fams.length = canonOverride M b C ls tr ps := by
  funext c
  refine keyOv_of_cov fun g a ha _ => ?_
  rw [List.take_of_length_le (Nat.le_refl _)]
  exact N.famsOK.2 g (List.getElem?_eq_some_iff.mp ha).1

/-- The restore hypotheses for the frames of the families below `K`: an auxiliary type those families cover reads
`allKeys`, its record carrier, which needs only their arguments; the others read their keys. -/
theorem restoreHypK {K : Nat} (hX : ExtUpTo M b rec fams MJf K) {ls : List Nat} {ps : List V}
    (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps) :
    RestoreHyp (keyOv M b (patch M b ls ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K)) ls tr ps rec
        fams K)
      (M₁ M b (patch M b ls ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K))) ls tr []
      (auxNs tr b nuser) (auxMs tr b nuser) (ownLevels b.uvars) b.nparams (· = ps) := by
  refine restoreHyp_of hl hps N.ns_iff (fun c h => List.mem_append_left _ h)
    (fun c a h => N.auxCtor_not_aux h) (fun a ha => ?_) (fun a ha => ?_) (fun c hn => ?_) (fun a ha => ?_)
  · obtain ⟨J, lv, Ds, r, m, d, hs⟩ := N.aux_mem_spec ha
    obtain ⟨k, -, he, -, -, ⟨c, us, as, rfl⟩, -⟩ := hs.read (N.canon r hs.mem)
    rw [atKey_appN_const] at he
    obtain ⟨us', as', he', -, -⟩ := EqL.appN_const he
    exact ⟨c, us', as', by rw [he', headArgs_appN_const]⟩
  · obtain ⟨J, lv, Ds, r, m, d, hs⟩ := N.aux_mem_spec ha
    exact N.key_closed' hs
  · rw [keyOv_of_none hn]
  · obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem ha
    have hag := List.getElem?_eq_getElem hg
    unfold keyOv
    rw [N.aux_find hag]
    dsimp only
    split
    · rw [apps_lamTel hps, List.append_nil]
    · rename_i hnc
      have hcov : Covered tr rec (fams.take K) g :=
        Classical.byContradiction fun h => hnc ⟨g, hag, h⟩
      have hnone : tr.auxOfCtor? tr.aux[g].name = none := by
        cases h : tr.auxOfCtor? tr.aux[g].name with
        | none => rfl
        | some _ => exact absurd (N.aux_find hag) (by rw [N.auxCtor_not_aux h]; simp)
      rw [canonOverride_of_none hnone]
      obtain ⟨j', hj', r, hr, σ, hσ, hk⟩ := hcov
      have hj'K : j' < K := by rw [List.length_take] at hj'; omega
      have hj'l : j' < fams.length := by rw [List.length_take] at hj'; omega
      simp only [List.getElem_take] at hr hk
      obtain ⟨a₀, ha₀, hs⟩ := N.slotSpec hj'l hr hσ hk
      rw [hag, Option.some.injEq] at ha₀; subst ha₀
      refine aux_keys N.S (N.canon r (List.mem_of_getElem? hr)) hs (NWF.m_lt hs) N.S.nodup
        (N.link_fam hs.link).1 hps (N.keyExt_at_of (hX j' hj'K hj'l hr) hs hl hps
          (patch_zTuple_user (rec := rec) (tr := tr) (fams := fams) (MJf := MJf) ls ps K)) ?_
      have hcg : Covered tr rec (fams.take K) (nuser + g - nuser) := by
        rw [Nat.add_sub_cancel_left]; exact covered_of_fam hj'l hj'K hr hσ hk
      rw [patch_at, zTuple_cov (Nat.le_add_right _ _) hcg,
        N.allKeys_slotK hl hps (hX.mono (by omega)) hj'l hr hσ hk, N.keyArgs_patch_of hs.dsfree zTuple_user]

/-- The frame of a slot of family `j`, against `zTuple K` for any `K > j` whose families have their arguments. -/
theorem frameK {K : Nat} (hX : ExtUpTo M b rec fams MJf K) {a : Aux} (_ha : a ∈ tr.aux) {J : Name}
    {lv : List VLevel} {Ds : List VExpr}
    {r : RBlock} {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d)
    {j : Nat} (hj : j < fams.length) (hjK : j < K) (hlv : fams[j].lv = lv) (hDs : fams[j].Ds = Ds)
    (hr : rec[fams[j].ri]? = some r) (hk : KeyRel tr lv Ds r (d - nuser) m)
    {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps) :
    AuxFrame M env env₁ b (MJf r) (envJf r) (envJ₁f r) rec b.nparams tr a J lv Ds r m d nuser fams
      fams[j].ri (Covered tr rec (fams.take j)) ls ps
      (zTuple M b rec tr nuser fams MJf ls ps K)
      (keyOv M b (patch M b ls ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K)) ls tr ps rec fams K)
      (auxNs tr b nuser) (auxMs tr b nuser) (ownLevels b.uvars) := by
  have hrm : r ∈ rec := List.mem_of_getElem? hr
  have cJ := N.canon r hrm
  have hm := NWF.m_lt hs
  have hf := hs.link
  have hcc := N.link_ctorCorr hs hj hlv hDs hr hk
  refine ⟨N.S, cJ, N.aux, hs, rfl, hm, hcc, hl, hps,
    N.zTuple_mem ls ps K, N.restoreHypK hX hl hps, fun q hq k hk => ?_, fun q hq k hk w hw => ?_,
    by simp [(N.link_fam hf).1], ?_⟩
  · exact field_restoreSafe N.S N.safe hs.hd (getElem!_mem' hq) hk
  · -- a plain container field mentions only auxiliary types of the families up to `j`
    have hkJ : k < ((r.b.types[m]!).ctors[q]!).fields.length := by
      have := (ctorCorr_spec (hcc q hq)).1; omega
    have hfc := (ctorCorr_spec (hcc q hq)).2.2 k hk
    unfold Spec.FieldCorr at hfc
    rw [hw] at hfc
    have hmen : ∀ g a', tr.aux[g]? = some a' → mentions [a'.name] (((b.types[d]!).ctors[q]!).fields[k]!).ty →
        Covered tr rec (fams.take K) g := fun g a' ha' hmn => by
      rcases hfc with ⟨-, -, h⟩ | ⟨-, -, -, -, h⟩
      · exact covered_take_mono (h g a' ha' hmn) (by omega)
      · rcases h g a' ha' hmn with h | ⟨σ, hσ, hk'⟩
        · exact covered_take_mono h (by omega)
        · subst hlv hDs; exact covered_of_fam hj hjK hr hσ hk'
    refine ((N.S.field_scoped (P := Dom env₁) (fun _ h => h) hs.hd (getElem!_mem' hq) hk).2.and
      (constsIn_of_mentions_imp (P := fun c => ∀ g a', tr.aux[g]? = some a' → a'.name = c →
        Covered tr rec (fams.take K) g) fun c hc g a' ha' hn => hmen g a' ha' (hn ▸ hc))).mono
      fun c ⟨hd, hcov⟩ => ?_
    rw [keyOv_of_cov hcov, canonOverride_of_none (N.auxCtor_none_of_dom hd)]
  · subst hlv hDs
    have := N.keyExt_at_of (hX j hjK hj hr) hs hl hps
      (patch_zTuple_user (rec := rec) (tr := tr) (fams := fams) (MJf := MJf) ls ps K)
    simpa [keyArgs] using this

end NWF

end Soulgem.Nested
