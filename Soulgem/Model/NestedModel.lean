module

public import Soulgem.Model.NestedTel
public import Soulgem.Model.NestedShift
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Meta.Defs
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # The model of a nested block -/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel

universe u
variable {V : Type u} [SetTheory V]

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF kp M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
  (hRN : RecNames b nuser = true)
  {e₁ e₂ e₃ : VEnv}
  (h1 : addFold env (nTypeConsts b nuser) = some e₁) (h2 : addFold e₁
      (nCtorConsts tr b nuser) = some e₂)
  (h3 : addFold e₂ (nRecConsts kp tr b nuser) = some e₃)
include N

include hRN h1 h2 h3 in
theorem trans_add : ∃ e₂T e₃T, addFold env₁ (ctorConsts b) = some e₂T ∧
    addFold e₂T (recConsts kp b) = some e₃T ∧ b.add kp env = some (iotaFold kp b e₃T) := by
  have hle₁ := (addFold_spec h1).2.2.1
  obtain ⟨e₂T, h2T⟩ := trans_ctors N.S hle₁ h2 N.fresh
  obtain ⟨e₃T, h3T⟩ := trans_recs (kp := kp) N.S hle₁ h2 h3 N.fresh hRN h2T
  refine ⟨e₂T, e₃T, h2T, h3T, ?_⟩
  unfold SBlock.add
  have h2' : b.ctors.foldlM (fun e c => e.addConst c.name { uvars := b.uvars, type := c.type }) env₁
      =
      some e₂T := by simpa [addFold, ctorConsts, List.foldlM_map] using h2T
  have h3' : (List.range b.ntypes).foldlM
      (fun e d => e.addConst (b.recName d) { uvars := b.recUvars kp, type := b.recType kp d }) e₂T =
      some e₃T := by simpa [addFold, recConsts, List.foldlM_map] using h3T
  simp only [bind, Option.bind, N.S.hwt, h2', h3', pure]
  rfl

omit [SetTheory V] N in
theorem dom_trans {e₂T e₃T : VEnv} (h2T : addFold env₁ (ctorConsts b) = some e₂T)
    (h3T : addFold e₂T (recConsts kp b) = some e₃T) {c : Name} (hc : Dom (iotaFold kp b e₃T) c) :
    Dom env₁ c ∨ c ∈ b.ctors.map (·.name) ∨ c ∈ (List.range b.ntypes).map b.recName := by
  unfold Dom at hc; rw [constants_iotaFold] at hc
  obtain ⟨_, _, _, hcs3, _⟩ := addFold_spec h3T
  obtain ⟨_, _, _, hcs2, _⟩ := addFold_spec h2T
  cases e3 : e₃T.constants c with
  | none => exact absurd e3 hc
  | some ci =>
    rcases hcs3 c ci e3 with ⟨x, hx, rfl, -⟩ | e2
    · right; right; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; exact List.mem_map.mpr ⟨d, hd, rfl⟩
    · rcases hcs2 c ci e2 with ⟨y, hy, hy1, -⟩ | e1
      all_goals first
        | (right; left; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hy; rw [← hy1]
           exact List.mem_map_of_mem hc')
        | (left; unfold Dom; rw [e1]; nofun)

omit N in
theorem fin_not_trans (N : NWF kp M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
    (hRN : RecNames b nuser = true)
    (hfin : ∀ x ∈ (auxRecTable b nuser).map (·.2), env.constants x = none)
    {e₂T e₃T : VEnv} (h2T : addFold env₁ (ctorConsts b) = some e₂T)
    (h3T : addFold e₂T (recConsts kp b) = some e₃T) {c : Name} (hc : Dom (iotaFold kp b e₃T) c) :
    c ∉ (auxRecTable b nuser).map (·.2) := fun hf => by
  have RN := RecNames.spec hRN
  rcases NWF.dom_trans h2T h3T hc with h | h | h
  · exact h (N.fin_none hRN hfin hf)
  · exact RN.fin_ctors c hf h
  · exact RN.fin_recs c hf h

theorem aux_ctor_target_dom {c : Name} {a : Aux} (hca : tr.auxOfCtor? c = some a) {Ic : Name}
    {Ils : List VLevel} {Ds' : List VExpr} (hk : headArgs a.key = (.const Ic Ils, Ds')) :
    Dom env (c.replacePrefix a.name Ic) := by
  obtain ⟨J, lv, Ds, r, m, d, q, hs, hq, hcn⟩ := N.auxCtor_pos hca
  have cJ := N.canon r hs.mem
  obtain ⟨k, hk0, he, -, -, ⟨c0, us0, as0, rfl⟩, -⟩ := hs.read cJ
  rw [atKey_appN_const] at he
  obtain ⟨us', as', hkey, -, -⟩ := EqL.appN_const he
  rw [hkey, headArgs_appN_const] at hk
  simp only [Prod.mk.injEq, VExpr.const.injEq] at hk
  obtain ⟨⟨rfl, -⟩, -⟩ := hk
  have hqJ : q < (r.b.types[m]!).ctors.length := hs.nctors ▸ hq
  have hinfo : ((r.info m).ctors[q]!).1 = ((r.b.types[m]!).ctors[q]!).name := by
    show (((r.b.types[m]!).ctors.map fun c => (c.name, r.tr.restore [] r.b.nparams
        c.type))[q]!).1 = _
    rw [← getElem_eq_getElem! (by rw [List.length_map]; exact hqJ), List.getElem_map,
      ← getElem_eq_getElem! hqJ]
  have hcJ : (ctorsOf r.b m)[q]? = some ((r.b.types[m]!).ctors[q]!) := by
    simp only [ctorsOf]; rw [List.getElem?_eq_getElem hqJ, getElem_eq_getElem! hqJ]
  have h1 := hs.ctor_restore q hq
  rw [← hcn]; rw [hs.ctor_name q hq] at h1 ⊢
  rw [replacePrefix_swap J a.name c0 _ h1, hinfo, ← hs.nameJ]
  exact (cJ.slotCtors m hs.m_lt q _ hcJ _ hk0 c0 us0 as0 (headArgs_appN_const _ _ _)).1

include h1 in
theorem dom₁_e₁
    {c : Name} (hc : Dom env₁ c) (hna : c ∉ tr.aux.map (·.name)) : Dom e₁ c := by
  have hwt := N.S.hwt
  rw [withTypes_eq] at hwt
  obtain ⟨_, _, _, hcs, _⟩ := addFold_spec hwt
  obtain ⟨_, _, hle, _, _, hex⟩ := addFold_spec h1
  unfold Dom at hc
  cases e : env₁.constants c with
  | none => exact absurd e hc
  | some ci =>
    rcases hcs c ci e with ⟨x, hx, hxc, -⟩ | e0
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have hn : c ∈ b.names := hxc ▸ List.mem_map_of_mem ht
      rw [N.names_split] at hn
      rcases List.mem_append.mp hn with hn | hn
      · obtain ⟨t', ht', he⟩ := List.mem_map.mp hn
        obtain ⟨ci', hci'⟩ := hex (t'.name, { uvars := b.uvars, type := t'.type })
          (List.mem_map.mpr ⟨t', ht', rfl⟩)
        unfold Dom; rw [← he, hci']; nofun
      · exact absurd hn hna
    · exact Dom.mono hle (by unfold Dom; rw [e0]; nofun)

include h1 h2 in
theorem scopeHyp_ctor :
    ScopeHyp tr [] (auxNs tr b nuser) (auxMs tr b nuser) b.nparams (Dom env₁) (Dom e₂) where
  ns_iff := N.ns_iff
  ms_ns := fun _ h => List.mem_append_left _ h
  ms_rec := fun _ hp => absurd hp List.not_mem_nil
  rec_ns := fun _ hp => absurd hp List.not_mem_nil
  key := fun a ha => by
    obtain ⟨J, lv, Ds, r, m, d, hs⟩ := N.aux_mem_spec ha
    refine ⟨N.key_closed' hs,
      ((N.key_consts ha hs).and (N.key_fresh hs)).mono fun c ⟨hc, hna⟩ => ?_⟩
    rcases hc with hc | hc
    · exact Dom.mono (addFold_spec h2).2.2.1 (N.dom₁_e₁ h1 hc hna)
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact addFold_dom h2 (List.mem_map.mpr ⟨c', hc', rfl⟩)
  key_head := fun a ha => by
    obtain ⟨J, lv, Ds, r, m, d, hs⟩ := N.aux_mem_spec ha
    obtain ⟨k, -, he, -, -, ⟨c, us, as, rfl⟩, -⟩ := hs.read (N.canon r hs.mem)
    rw [atKey_appN_const] at he
    obtain ⟨us', as', he', -, -⟩ := EqL.appN_const he
    exact ⟨c, us', as', by rw [he', headArgs_appN_const]⟩
  ctor := fun _ _ hca _ _ _ hk => Dom.mono (VEnv.LE.trans (addFold_spec h1).2.2.1
    (addFold_spec h2).2.2.1) (N.aux_ctor_target_dom hca hk)
  fin := fun _ hp => absurd hp List.not_mem_nil
  other := fun _ hc hns _ => Dom.mono (addFold_spec h2).2.2.1
    (N.dom₁_e₁ h1 hc fun h => hns (List.mem_append_left _ h))

omit [SetTheory V] N in
include h3 in
theorem fin_dom {p : Name × Name} (hp : p ∈ auxRecTable b nuser) : Dom e₃ p.2 := by
  obtain ⟨_, _, _, _, _, hex⟩ := addFold_spec h3
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi' : i < b.ntypes - nuser := by rw [auxRecTable_length] at hi; exact hi
  have hd : nuser + i < b.ntypes := by omega
  have hdl : nuser + i < (nestedRecs kp tr b nuser).length := by
    rw [nestedRecs_length]; exact hd
  have hname := nestedRecs_name (kp := kp) tr b nuser hd
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, ← getElem_eq_getElem! hi] at hname
  obtain ⟨ci, hci⟩ := hex (_, _) (List.mem_map.mpr ⟨_, List.getElem_mem hdl, rfl⟩)
  unfold Dom; simp only at hci; rw [← hname, hci]; nofun

include hRN h1 h2 h3 in
theorem scopeHyp_rec
    {e₂T e₃T : VEnv} (h2T : addFold env₁ (ctorConsts b) = some e₂T)
    (h3T : addFold e₂T (recConsts kp b) = some e₃T) :
    ScopeHyp (shiftTr tr (b.blockLevels kp)) (auxRecTable b nuser) (auxNs tr b nuser) (auxMs tr b nuser)
      b.nparams (Dom (iotaFold kp b e₃T)) (Dom e₃) := by
  have hle₁₃ : e₁ ≤ e₃ := VEnv.LE.trans (addFold_spec h2).2.2.1 (addFold_spec h3).2.2.1
  have hle₂₃ : e₂ ≤ e₃ := (addFold_spec h3).2.2.1
  have SC := N.scopeHyp_ctor h1 h2
  exact {
  ns_iff := fun c => by
    rw [shiftTr_find, shiftTr_auxOfCtor, Option.isSome_map]; exact N.ns_iff c
  ms_ns := fun _ h => List.mem_append_left _ h
  ms_rec := fun p hp => by
    obtain ⟨i, hi, he⟩ := mem_auxRecTable hp
    unfold auxMs; rw [he]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  rec_ns := fun _ hp => N.auxRec_not_ns hRN hp
  key := fun a' ha' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    have h := SC.key a ha
    exact ⟨h.1.instL, constsIn_instL.mpr (h.2.mono fun _ hc => Dom.mono hle₂₃ hc)⟩
  key_head := fun a' ha' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨Ic, Ils, Ds, hh⟩ := SC.key_head a ha
    exact ⟨Ic, Ils.map (·.inst (b.blockLevels kp)), Ds.map (·.instL (b.blockLevels kp)), by
      simp only [headArgs_instL, hh, VExpr.instL]⟩
  ctor := fun c a' hca Ic Ils' Ds' hk => by
    rw [shiftTr_auxOfCtor] at hca
    cases hca0 : tr.auxOfCtor? c with
    | none => rw [hca0] at hca; cases hca
    | some a =>
      rw [hca0] at hca
      simp only [Option.map_some, Option.some.injEq] at hca
      subst hca
      obtain ⟨Ic₀, Ils, Ds, hh⟩ := SC.key_head a (List.mem_of_find?_eq_some hca0)
      have hk'' := hk
      simp only [headArgs_instL, hh, VExpr.instL, Prod.mk.injEq, VExpr.const.injEq] at hk''
      obtain ⟨⟨rfl, -⟩, -⟩ := hk''
      exact Dom.mono (VEnv.LE.trans (addFold_spec h1).2.2.1 hle₁₃) (N.aux_ctor_target_dom hca0 hh)
  fin := fun p hp => NWF.fin_dom h3 hp
  other := fun c hc hns hrec => by
    rcases NWF.dom_trans h2T h3T hc with h | h | h
    · exact Dom.mono hle₁₃ (N.dom₁_e₁ h1 h fun h' => hns (List.mem_append_left _ h'))
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp h
      have hsplit : b.ctors = (b.types.take nuser).flatMap (·.ctors) ++
          (b.types.drop nuser).flatMap (·.ctors) := by
        rw [← List.flatMap_append, List.take_append_drop]; rfl
      rw [hsplit] at hc'
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact Dom.mono hle₂₃ (addFold_dom h2 (List.mem_map.mpr ⟨c', hc', rfl⟩))
      · refine absurd (List.mem_append_right _ ?_) hns
        obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc'
        exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hct⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      have hd := List.mem_range.mp hd
      by_cases hdu : d < nuser
      · have hdl : d < (nestedRecs kp tr b nuser).length := by rw [nestedRecs_length (kp := kp)]; exact hd
        have hname := nestedRecs_name (kp := kp) tr b nuser hd
        rw [ite_eq_left hdu] at hname
        rw [← hname]; exact addFold_dom h3 (List.mem_map.mpr ⟨_, List.getElem_mem hdl, rfl⟩)
      · have hi : d - nuser < (auxRecTable b nuser).length := by rw [auxRecTable_length]; omega
        refine absurd ?_ (hrec _ (List.getElem_mem hi))
        simp only [auxRecTable, List.getElem_map, List.getElem_range]
        congr 1; omega }

end NWF
end Soulgem.Nested
