module

public import Sgcheck.U.GluedEtaBwd
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Backward ι for a block whose level may be zero -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer

section Criterion
open Soulgem.Spec

theorem large_m3 {b : SBlock} {d q : Nat} (hd : d < b.ntypes) (hq : q < (b.types[d]!).ctors.length)
    (hl : b.large = true) (hnz : b.level.isNeverZero = false) :
    (b.types[d]!).ctors.length = 1 ∧ ∀ a < (iCtor b d q).fields.length,
      ((iCtor b d q).fields[a]!).sort.isAlwaysZero = true ∨
        ∃ j : Nat, (iCtor b d q).idx[j]? =
          some (Spec.var (b.nparams + (iCtor b d q).fields.length) (b.nparams + a)) := by
  unfold SBlock.large at hl
  rw [hnz, Bool.false_or] at hl
  have hd' : d < b.types.length := hd
  rcases ht : b.types with _ | ⟨t, _ | ⟨t2, ts⟩⟩
  · rw [ht] at hd'; simp at hd'
  · have hd0 : d = 0 := by rw [ht] at hd'; simpa using hd'
    subst hd0
    rw [ht] at hl
    dsimp only at hl
    have hT0 : b.types[0]! = t := by rw [ht]; rfl
    rw [hT0] at hq
    rw [show ([t] : List SType)[0]! = t from rfl]
    rcases hc : t.ctors with _ | ⟨c, _ | ⟨c2, cs⟩⟩
    · rw [hc] at hq; simp at hq
    · rw [hc] at hl
      dsimp only at hl
      refine ⟨by simp, fun a ha => ?_⟩
      have hq0 : q = 0 := by rw [hc] at hq; simpa using hq
      subst hq0
      have hic : iCtor b 0 0 = c := by simp [iCtor, hT0, hc]
      rw [hic] at ha ⊢
      have := (List.all_eq_true.1 hl) a (List.mem_range.2 ha)
      rcases Bool.or_eq_true_iff.1 this with h | h
      · exact .inl h
      · right
        have hm := @List.mem_of_elem_eq_true VExpr (@instBEqOfDecidableEq VExpr instDecidableEqVExpr_soulgem) inferInstance _ _ h
        rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
          rw [List.mem_range] at hi
          exfalso
          simp only [Spec.var] at he
          have := congrArg (fun e => match e with | .bvar n => n | _ => 0) he
          simp at this
          omega
        · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hm
          exact ⟨j, by rw [List.getElem?_eq_getElem hj, hjv]⟩
    · rw [hc] at hl; exact absurd hl (by simp)
  · rw [ht] at hl; exact absurd hl (by simp)

theorem largeEta_one {b : SBlock} {d : Nat} (hd : d < b.ntypes) (h : b.largeEta = true) :
    (b.types[d]!).ctors.length = 1 ∧ b.level.isAlwaysZero = false := by
  unfold SBlock.largeEta at h
  have hd' : d < b.types.length := hd
  rcases ht : b.types with _ | ⟨t, _ | ⟨t2, ts⟩⟩
  · rw [ht] at hd'; simp at hd'
  · have hd0 : d = 0 := by rw [ht] at hd'; simpa using hd'
    subst hd0
    rw [ht] at h
    dsimp only at h
    rcases hc : t.ctors with _ | ⟨c, _ | ⟨c2, cs⟩⟩
    · rw [hc] at h; exact absurd h (by simp)
    · rw [hc] at h
      dsimp only at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨by simp [hc], h.1.2⟩
    · rw [hc] at h; exact absurd h (by simp)
  · rw [ht] at h; exact absurd h (by simp)

theorem inst_zero_of_levelLE {a l : VLevel} (h : LevelLE a l) {L : List VLevel} (hz : l.inst L ≈ .zero) :
    a.inst L ≈ .zero := by
  refine VLevel.equiv_def.2 fun ns => ?_
  have h1 : l.eval (L.map (VLevel.eval ns)) = 0 := by
    have := VLevel.equiv_def.1 hz ns; rw [VLevel.eval_inst] at this; exact this
  rw [VLevel.eval_inst]
  have h2 := h (L.map (VLevel.eval ns))
  show _ = 0
  omega

end Criterion

section IotaM3Bwd
open Soulgem.Spec
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

theorem iota_bwd_m3 {kp : Soulgem.Spec.KProfile} (hP : P.Mono) {b : SBlock} {d q : Nat} (hd : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length) (hnz : b.level.isNeverZero = false)
    (hR : ∀ O ls, P O (b.recName d) ls = recRow kp K b d O ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcR : E.constants (b.recName d) = some ⟨b.recUvars kp, b.recType kp d⟩)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length)
    (hTT : TelTyped E (b.recUvars kp) [] (iotaTel kp b d q) (iotaLb kp b d q) (iotaRes kp b d q))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.recUvars kp)
    (hone : (b.types[d]!).ctors.length = 1)
    (hflds : ∀ a < (iCtor b d q).fields.length,
      (if kp.largeEta then ((iCtor b d q).fields[a]!).sort.inst ((b.blockLevels kp).map (VLevel.inst ls)) ≈ .zero
        else ((iCtor b d q).fields[a]!).sort.isAlwaysZero = true) ∨
        ∃ j : Nat, (iCtor b d q).idx[j]? =
          some (Spec.var (b.nparams + (iCtor b d q).fields.length) (b.nparams + a)))
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) ((iotaTel kp b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hy : Raw K (rowO K P) ((iotaRhs kp b d q).instL ls) σ' ρ' y)
    (hreal : RealAt K (Obs K (rowO K P) ((iotaRes kp b d q).instL ls) σ' ρ')
      (((iotaLb kp b d q).instL ls).subst σ') (((iotaRes kp b d q).instL ls).subst σ') y) :
    Raw K (rowO K P) ((iotaLb kp b d q).instL ls) σ' ρ' y := by
  have hnp := nparams_le_pre b
  have hesl : es.length = b.pre + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq htel, List.length_map, iotaTel_length]
  have hil : (iIdx kp b d q).length = (b.types[d]!).indices.length := by rw [iIdx_length, hidx]
  have hAl : (iotaArgs kp b d q ls).length = (b.types[d]!).indices.length + 1 := by
    simp [iotaArgs, hil]
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have e1 : ∀ L (h : L < es.length), (Spec.var es.length L).subst σ' = (es[L]'h).2.1 := fun L h => by
    rw [hσ]; exact var_entσ h _
  have e2 : ∀ L (h : L < es.length), Raw K (rowO K P) (Spec.var es.length L) σ' ρ' = (· ∈ (es[L]'h).2.2) :=
    fun L h => by rw [hρ]; exact var_entρ h _
  have harg : ∀ a j, (iIdx kp b d q)[j]? = some (Spec.var (b.pre + (iCtor b d q).fields.length) (b.pre + a)) →
      ∃ h : j < (iotaArgs kp b d q ls).length, (iotaArgs kp b d q ls)[j] = Spec.var es.length (b.pre + a) := by
    intro a j hj'
    obtain ⟨hj, hjg⟩ := List.getElem?_eq_some_iff.1 hj'
    refine ⟨by simp [iotaArgs]; omega, ?_⟩
    simp only [iotaArgs]
    rw [List.getElem_append_left (by simpa using hj), List.getElem_map, hjg]
    rw [hesl]; rfl
  let D : Nat → List Tok := fun i => (List.range (iCtor b d q).fields.length).flatMap fun a =>
    if i ≤ (iIdx kp b d q).length ∧ (iIdx kp b d q)[(iIdx kp b d q).length - i]? =
        some (Spec.var (b.pre + (iCtor b d q).fields.length) (b.pre + a)) then (es[b.pre + a]!).2.2 else []
  have hD : ∀ i, ∀ c ∈ D i, ∃ h : i < (iotaArgs kp b d q ls).length,
      Raw K (rowO K P) ((iotaArgs kp b d q ls)[(iotaArgs kp b d q ls).length - 1 - i]'(by omega)) σ' ρ' c := by
    intro i c hc
    obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
    rw [List.mem_range] at ha
    by_cases hcond : i ≤ (iIdx kp b d q).length ∧ (iIdx kp b d q)[(iIdx kp b d q).length - i]? =
        some (Spec.var (b.pre + (iCtor b d q).fields.length) (b.pre + a))
    · rw [ite_eq_left hcond] at hc
      obtain ⟨hile, hcond⟩ := hcond
      obtain ⟨hjl, hjg⟩ := List.getElem?_eq_some_iff.1 hcond
      have hi : i < (iotaArgs kp b d q ls).length := by omega
      refine ⟨hi, ?_⟩
      obtain ⟨hjA, hjv⟩ := harg a _ hcond
      have key : ∀ k (hk : k < (iotaArgs kp b d q ls).length), k = (iIdx kp b d q).length - i →
          (iotaArgs kp b d q ls)[k] = Spec.var es.length (b.pre + a) := by
        intro k hk hk'; subst hk'; exact hjv
      rw [key _ _ (by simp [iotaArgs]), e2 _ (by omega)]
      rw [getElem!_pos es _ (by omega)] at hc
      exact hc
    · rw [ite_eq_right hcond] at hc; simp at hc
  obtain ⟨esR, hlenR, hts, hFR, -, hty, -, hclose⟩ := iota_bwd_core henv hΓ₀ hP hd hR hE hI hv hcR hidx hTT hls hlen
    htel hreal D hD
  refine hclose (.inr (.inl ?_))
  have hne : esR ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
  have hlast : esR = esR.dropLast ++ [esR.getLast hne] := (List.dropLast_concat_getLast hne).symm
  have hdl : esR.dropLast.length = (b.types[d]!).indices.length := by simp [hlenR, hAl]
  refine ⟨es.take b.pre, esR.dropLast, esR.getLast hne, q, es.drop b.pre, y, σ', ρ', ?_, ?_, hdl, hq, ?_, ?_, hy⟩
  · rw [List.append_assoc, ← hlast]
  · simp; omega
  · rw [List.take_append_drop]; exact htel
  · refine ⟨hnz, hone, fun a ha => ?_⟩
    rcases hflds a ha with hz | ⟨j, hjv⟩
    · exact .inl hz
    right
    have hj' := iIdx_var (kp := kp) ha hjv
    obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.1 hj'
    have hjD : j < esR.dropLast.length := by omega
    have hjR : j < esR.length := by omega
    obtain ⟨hjA, hjt⟩ := harg a j hj'
    have hpa : b.pre + a < es.length := by omega
    have hEj : esR.dropLast[j]! = esR[j]'hjR := by
      rw [getElem!_pos esR.dropLast j hjD, List.getElem_dropLast]
    have hFa : (es.drop b.pre)[a]! = es[b.pre + a]'hpa := by
      rw [getElem!_pos (es.drop b.pre) a (by simp; omega), List.getElem_drop]
    refine ⟨j, hjD, hjv, ?_⟩
    rw [hEj, hFa]
    refine ⟨?_, ?_, ?_⟩
    ·
      have ht := List.getElem_of_eq hts (show j < (entArgs esR).length by simpa [entArgs] using hjR)
      simp only [entArgs, List.getElem_map] at ht
      rw [ht, hjt, e1 _ hpa]
    ·
      have hTl : ((iotaTel kp b d q).map (VExpr.instL ls)).length = es.length := by
        rw [← TelRaw.length_eq htel]
      have hlk := lookup_rev_eq ((iotaTel kp b d q).map (VExpr.instL ls)) [] (b.pre + a) (by omega)
      have hvar : (iotaArgs kp b d q ls)[j] = .bvar (((iotaTel kp b d q).map (VExpr.instL ls)).length - 1 - (b.pre + a)) := by
        rw [hjt, hTl]; rfl
      have hT : E.HasType K.U ((iotaTel kp b d q).map (VExpr.instL ls)).reverse ((iotaArgs kp b d q ls)[j])
          (liftN (((iotaTel kp b d q).map (VExpr.instL ls)).length - (b.pre + a))
            (((iotaTel kp b d q).map (VExpr.instL ls))[b.pre + a]'(by omega))) := by
        rw [hvar]; rw [List.append_nil] at hlk; exact IsDefEq.bvar hlk
      have h1 := hty j hjR hjA _ hT
      have h2 : (liftN (((iotaTel kp b d q).map (VExpr.instL ls)).length - (b.pre + a))
          (((iotaTel kp b d q).map (VExpr.instL ls))[b.pre + a]'(by omega))).subst σ' = (es[b.pre + a]'hpa).1 := by
        rw [subst_liftN_skip, TelRaw.entry_type htel (b.pre + a) hpa (by omega)]
        congr 1
        funext i
        rw [entσ_take, hσ, hTl]
      rw [h2] at h1
      exact h1
    ·
      intro t ht
      have hmem : t ∈ D ((iIdx kp b d q).length - j) := by
        refine List.mem_flatMap.2 ⟨a, List.mem_range.2 ha, ?_⟩
        rw [ite_eq_left ⟨by omega, by rw [Nat.sub_sub_self (by omega)]; exact hj'⟩, getElem!_pos es (b.pre + a) hpa]
        exact ht
      have hd1 := hFR _ t hmem
      have := var_entρ (es := esR) (L := j) hjR (entρ ρnil (es.take b.pre))
      rw [show (iIdx kp b d q).length - j = esR.length - 1 - j by omega, this] at hd1
      exact hd1

end IotaM3Bwd

section IotaSound
open Soulgem.Spec Soulgem.Nested Soulgem.BlockModel
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

theorem iota_sound {kp : Soulgem.Spec.KProfile} (hP : P.Mono) {b : SBlock} {d q : Nat} (hd : d < b.ntypes)
    (hq : q < (b.types[d]!).ctors.length)
    (hcase : b.level.isNeverZero = true ∨
      ((b.large = true ∨ (kp.largeEta = true ∧ b.largeEta = true)) ∧ b.level.isNeverZero = false))
    (hEtaC : K.etaT (b.types[d]!).name → ∃ c, b.etaCtor? kp = some c) (hEta : b.EtaAt kp K)
    (hT : ∀ O ls, P O (b.types[d]!).name ls = typeRow K b d O ls)
    (hC : ∀ O ls, P O (iCtor b d q).name ls = ctorRow b d (iCtor b d q) ls)
    (hR : ∀ O ls, P O (b.recName d) ls = recRow kp K b d O ls)
    {E : VEnv} (hb : BlockAt kp b E) (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hEK : E ≤ K.env) (hwf : (b.iota kp d q).WF E) (hdf : K.env.defeqs (b.iota kp d q)) :
    DefeqSound K (rowO K P) (b.iota kp d q) := by
  obtain ⟨env₀, envT, env₂, env₃, hwb, hwt, h2, h3, h3E⟩ := hb
  have hwt' := hwt
  rw [withTypes_eq] at hwt'
  have h23E : env₂ ≤ E := (addFold_spec h3).2.2.1.trans h3E
  have hTE : envT ≤ E := (addFold_spec h2).2.2.1.trans h23E
  have htm : b.types[d]! ∈ b.types := by
    rw [getElem!_pos b.types d hd]; exact List.getElem_mem hd
  have hcm : iCtor b d q ∈ b.ctors := List.mem_flatMap.2 ⟨_, htm, iCtor_mem hq⟩
  have hcT : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩ :=
    (hTE.trans hEK).constants (addFold_get hwt' (List.mem_map_of_mem htm))
  have hcC : K.env.constants (iCtor b d q).name = some ⟨b.uvars, (iCtor b d q).type⟩ :=
    (h23E.trans hEK).constants (addFold_get h2 (List.mem_map_of_mem hcm))
  have hcR : E.constants (b.recName d) = some ⟨b.recUvars kp, b.recType kp d⟩ :=
    h3E.constants (addFold_get h3 (List.mem_map_of_mem (List.mem_range.2 hd)))
  have hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length :=
    (hwb.syn.ctors d hd _ (iCtor_mem hq)).idx_len
  have hnd : ((b.types[d]!).ctors.map (·.name)).Nodup := by
    refine List.Nodup.sublist (List.Sublist.map _ ?_) (List.nodup_append.1 hwb.syn.nodup).2.1
    rw [SBlock.ctors, List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem htm)
  have heq := iota_eq (kp := kp) b d q
  rw [heq] at hwf
  have hL : TelTyped E (b.recUvars kp) [] (iotaTel kp b d q) (iotaLb kp b d q) (iotaRes kp b d q) :=
    telTyped_of_hasType hI hE trivial hwf.1
  have hRt : TelTyped E (b.recUvars kp) [] (iotaTel kp b d q) (iotaRhs kp b d q) (iotaRes kp b d q) :=
    telTyped_of_hasType hI hE trivial hwf.2
  have hu : (b.iota kp d q).uvars = b.recUvars kp := by rw [heq]
  intro E' hE' hv' hle' hwf' ls' hls' hlen'
  refine defeqSound_tel (O := rowO K P) (tel := iotaTel kp b d q) (lb := iotaLb kp b d q) (rb := iotaRhs kp b d q)
    (res := iotaRes kp b d q) henv hΓ₀ (by rw [heq]; exact ⟨rfl, rfl, rfl⟩) hdf (by rw [hu]; exact TelTyped.mono hEK hL)
    ?_ ?_ hE' hv' hle' hwf' hls' hlen'
  · intro ls hls hlen es σ' ρ' y htel hy
    exact iota_fwd henv hΓ₀ hP hnd hq (by rw [iIdx_length, hidx]) hC hR hEta hE hv (ctorFacts hwb hwt hTE hd hq) hRt hls (hlen.trans hu) htel hy
  · intro ls hls hlen es σ' ρ' y htel hy hreal
    refine Down.self ?_
    have hnzB : ¬b.level.inst (blockLs kp b ls) ≈ .zero → Raw K (rowO K P) ((iotaLb kp b d q).instL ls) σ' ρ' y :=
      fun hz => by
        by_cases hη : K.etaT (b.types[d]!).name
        · exact iota_bwd_eta henv hΓ₀ hP hd hq hT hC hR hcT hcC hE hI hv hcR
            (ctorFacts hwb hwt hTE hd hq) hidx hL hη (hEtaC hη) hEta hls hz (hlen.trans hu) htel hy hreal
        · exact iota_bwd henv hΓ₀ hP hd hq hT hC hR hcT hcC hE hI hv hcR
            (ctorFacts hwb hwt hTE hd hq) hidx hL hls hz (hlen.trans hu) htel (fun h => (hη h).elim)
            (fun h => (hη h).elim) hy hreal
    rcases hcase with hnz | ⟨hl, hnz⟩
    · exact hnzB (inst_ne_zero hnz _)
    rcases hl with h436 | heta
    · obtain ⟨hone, hflds⟩ := large_m3 hd hq h436 hnz
      exact iota_bwd_m3 henv hΓ₀ hP hd hq hnz hR hE hI hv hcR hidx hL hls (hlen.trans hu) hone
        (fun a ha => (hflds a ha).imp_left fun h => by
          split
          · exact inst_zero_of_isAlwaysZero h _
          · exact h) htel hy hreal
    obtain ⟨hkp, heta⟩ := heta
    by_cases hz : b.level.inst (blockLs kp b ls) ≈ .zero
    · obtain ⟨hone, haz⟩ := largeEta_one hd heta
      obtain ⟨env₁, -, hco⟩ := hwb.ctors
      refine iota_bwd_m3 henv hΓ₀ hP hd hq hnz hR hE hI hv hcR hidx hL hls (hlen.trans hu) hone
        (fun a ha => .inl ?_) htel hy hreal
      rw [if_pos hkp]
      rcases ((hco d hd _ (iCtor_mem hq)).fields a ha).2.2.1 with h0 | hle
      · rw [haz] at h0; cases h0
      · exact inst_zero_of_levelLE hle hz
    · exact hnzB hz

end IotaSound

end Glued
end VEnv
end Lean4Lean
