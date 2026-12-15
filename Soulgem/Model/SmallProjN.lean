import Soulgem.Model.SmallProj
import Soulgem.Model.RestoreSafe
import Soulgem.Model.NestedRRU

/-! # Hidden projections of a nested record (G2)

A nested record's hidden projections are stated over its translated block and restored (`RBlock.restoreP`). The
value model `canonX M' MJ r` reads the translated block as the block's own model does (`hall`), so section 2-3 of
Model/SmallProj.lean apply to it unchanged; `restore_read` carries their conclusions to the restored statements in
the final model `M'`, which agrees with `canonX M' MJ r` off the auxiliary names. -/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel

universe u
variable {V : Type u} [SetTheory V]

/-- A nested record's restoration survives a later model that agrees on `env`, where the keys and the restored
constructors live: `canonX` changes only off the auxiliary names. -/
theorem NestCanon.mono {M M' : CInterp V} {env env' : VEnv} {r : RBlock} {MJ : CInterp V}
    (Nc : NestCanon M env r MJ) (hkey : ∀ a ∈ r.tr.aux, ConstsIn (Dom env) a.key) (hle : env ≤ env')
    (hag : ∀ c, Dom env c → M' c = M c) : NestCanon M' env' r MJ where
  safe := Nc.safe
  userTy := fun d hd => ⟨Dom.mono hle (Nc.userTy d hd).1, (hag _ (Nc.userTy d hd).1).trans (Nc.userTy d hd).2⟩
  userCtor := fun d hd q c hc => ⟨Dom.mono hle (Nc.userCtor d hd q c hc).1,
    (hag _ (Nc.userCtor d hd q c hc).1).trans (Nc.userCtor d hd q c hc).2⟩
  ctorDom := fun c a h Ic Ils Ds hh => Dom.mono hle (Nc.ctorDom c a h Ic Ils Ds hh)
  keyClean := Nc.keyClean
  ctorClean := Nc.ctorClean
  restore := fun ls hl => by
    have H := Nc.restore ls hl
    have hX : ∀ c, Dom env c → canonX M' MJ r c = canonX M MJ r c := fun c hc => by
      unfold canonX; split
      · rfl
      · exact hag c hc
    have hN : ∀ c ∈ auxNames r.tr r.b r.nuser, canonX M' MJ r c = canonX M MJ r c := fun c hc => by
      unfold canonX; rw [if_pos hc, if_pos hc]
    exact
    { ns_iff := H.ns_iff, ms_ns := H.ms_ns, ms_rec := H.ms_rec, rec_ns := H.rec_ns, key_head := H.key_head,
      other := fun _ _ => rfl, closed := H.closed,
      aux := fun a ha xs hxl hQ => by
        rw [hN a.name ((H.ns_iff _).mpr (Or.inl (List.find?_isSome.mpr ⟨a, ha, by simp⟩))),
          H.aux a ha xs hxl hQ]
        exact (interp_congr ((hkey a ha).mono fun c hc => hX c hc) _).symm
      ctor := fun c a hc Ic Ils Ds hh xs hxl hQ => by
        rw [hN c ((H.ns_iff _).mpr (Or.inr (by simp [hc]))), H.ctor c a hc Ic Ils Ds hh xs hxl hQ]
        have ha : a ∈ r.tr.aux := List.mem_of_find?_eq_some hc
        have hk := hkey a ha
        rw [← appN_headArgs a.key, hh] at hk
        have hD := ((constsIn_appN _ _).mp hk).2
        have hcon : ConstsIn (Dom env) (appN (.const (c.replacePrefix a.name Ic) Ils) Ds) :=
          (constsIn_appN _ _).mpr ⟨Nc.ctorDom c a hc Ic Ils Ds hh, hD⟩
        exact (interp_congr (hcon.mono fun c hc => hX c hc) _).symm }

namespace CanonR
variable {M MJ : CInterp V} {env envJ envJ₁ : VEnv} {r : RBlock} (C : CanonR M env r MJ envJ envJ₁)
  {e₂ e₃ : VEnv} (h2 : addFold envJ₁ (ctorConsts r.b) = some e₂) (h3 : addFold e₂ (recConsts r.b) = some e₃)
include C

/-- A restored name is a block name or absent from the block's `env₁`. -/
theorem ms_cases {x : Name} (h2 : addFold envJ₁ (ctorConsts r.b) = some e₂)
    (h3 : addFold e₂ (recConsts r.b) = some e₃) (hx : x ∈ r.restoredNames) :
    x ∈ r.b.names ∨ ¬ Dom envJ₁ x := by
  unfold RBlock.restoredNames auxNames at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · left
      rw [← C.syn.names] at hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨t, List.mem_of_mem_drop ht, rfl⟩
    · right
      obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hct
      exact BlockModel.Setting.ctor_fresh h2
        (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, List.mem_of_mem_drop ht, hc⟩, rfl⟩)
  · right
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact fun hd => BlockModel.Setting.rec_fresh h3 (recName_mem (by simp at hi; omega))
      (Dom.mono (addFold_spec h2).2.2.1 hd)

theorem ms_not_dom {x : Name} (h2 : addFold envJ₁ (ctorConsts r.b) = some e₂)
    (h3 : addFold e₂ (recConsts r.b) = some e₃) (hx : x ∈ r.restoredNames) : ¬ Dom envJ x := by
  rcases C.ms_cases h2 h3 hx with h | h
  · exact fun hd => C.setting.not_name hd h
  · exact fun hd => h (Dom.mono C.setting.le₁ hd)

/-- Who is declared by the translated block's constructor fold. -/
theorem dom_e₂_cases {x : Name} (h2 : addFold envJ₁ (ctorConsts r.b) = some e₂) (hx : Dom e₂ x) :
    x ∈ auxNames r.tr r.b r.nuser ∨ Dom envJ x ∨ (∃ d < r.nuser, (r.b.types[d]!).name = x) ∨
      ∃ d < r.nuser, ∃ (q : Nat) (c : SCtor), (ctorsOf r.b d)[q]? = some c ∧ c.name = x := by
  have hlen := C.syn.len
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hx
  rcases (addFold_spec h2).2.2.2.1 x ci hci with ⟨y, hy, hyx, -⟩ | hci
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    simp only at hyx
    subst hyx
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hct
    by_cases hdu : d < r.nuser
    · refine .inr (.inr (.inr ⟨d, hdu, q, _, ?_, rfl⟩))
      unfold ctorsOf
      rw [getElem!_types hd]
      exact List.getElem?_eq_getElem hq
    · left
      unfold auxNames
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r.b.types[d], ?_,
        List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩⟩)
      rw [List.mem_iff_getElem]
      exact ⟨d - r.nuser, by simp; omega, by rw [List.getElem_drop]; congr 1; omega⟩
  have hwt := C.setting.hwt
  rw [withTypes_eq] at hwt
  rcases (addFold_spec hwt).2.2.2.1 x ci hci with ⟨y, hy, hyx, -⟩ | hci
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    simp only at hyx
    subst hyx
    obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem ht
    by_cases hdu : d < r.nuser
    · exact .inr (.inr (.inl ⟨d, hdu, by rw [getElem!_types hd]⟩))
    · left
      unfold auxNames
      refine List.mem_append_left _ ?_
      rw [← C.syn.names, List.mem_map]
      exact ⟨r.b.types[d], List.mem_iff_getElem.mpr ⟨d - r.nuser, by simp; omega,
        by rw [List.getElem_drop]; congr 1; omega⟩, rfl⟩
  · exact .inr (.inl (by unfold Dom; rw [hci]; nofun))

/-- `canonX` over a model agreeing with `M` on `env` reads the translated block as the block's own model. -/
theorem canonX_e₂ (h2 : addFold envJ₁ (ctorConsts r.b) = some e₂)
    (h3 : addFold e₂ (recConsts r.b) = some e₃) (Nc : NestCanon M env r MJ) {M' : CInterp V}
    (hag : ∀ x, Dom env x → M' x = M x) : ∀ x, Dom e₂ x → canonX M' MJ r x = M₃ MJ r.b x := by
  intro x hx
  unfold canonX
  split
  · rfl
  rename_i hna
  rcases C.dom_e₂_cases h2 hx with h | h | ⟨d, hd, rfl⟩ | ⟨d, hd, q, c, hq, rfl⟩
  · exact absurd h hna
  · rw [hag x (Dom.mono C.le h), C.agree x h]
    exact ((BlockModel.Setting.hag₃₁ (M := MJ) h2 h3 x (Dom.mono C.setting.le₁ h)).trans
      (C.setting.agree h)).symm
  · exact (hag _ (Nc.userTy d hd).1).trans (Nc.userTy d hd).2
  · exact (hag _ (Nc.userCtor d hd q c hq).1).trans (Nc.userCtor d hd q c hq).2

end CanonR

end Soulgem.Nested

namespace Soulgem.SmallProj
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel Nested

universe u
variable {V : Type u} [SetTheory V]

/-- Reading a restored statement in `M` as the unrestored one in `canonX M MJ r`: a statement over the record's
parameters, restore-safe, whose constants name no auxiliary recursor (`hrk`) and lie in `env` off the auxiliary names
(`hPe`). -/
theorem restoreP_read {M MJ : CInterp V} {env envJ envJ₁ : VEnv} {r : RBlock}
    (S : Setting MJ envJ envJ₁ r.b) (hsyn : RSyn r envJ) (Nc : NestCanon M env r MJ)
    (hkey : ∀ a ∈ r.tr.aux, ConstsIn (Dom env) a.key) (hJ : ∀ x, Dom envJ x → canonX M MJ r x = MJ x)
    {P : Name → Prop} (hPe : ∀ x, P x → x ∉ auxNames r.tr r.b r.nuser → Dom env x)
    (hrk : ∀ {E : VExpr} {k : Nat}, Scoped P k E → mentions ((auxRecTable r.b r.nuser).map (·.1)) E = false)
    (lam : Bool) (E : VExpr) (ls : List Nat) (hl : ls.length = r.b.uvars)
    (hE : ∃ Rest X, E = if lam then Spec.lamTel (r.b.params ++ Rest) X
      else Spec.forallTel (r.b.params ++ Rest) X)
    (hs : restoreSafeTop (auxNs r.tr r.b r.nuser) (auxMs r.tr r.b r.nuser) (ownLevels r.b.uvars) r.b.nparams E =
      true)
    (hsc : Scoped P 0 E) :
    Scoped (fun x => Dom env x ∧ x ∉ auxNames r.tr r.b r.nuser) 0 (r.restoreP E) ∧
      ∀ ρ, interp M ls (r.restoreP E) ρ = interp (canonX M MJ r) ls E ρ := by
  have hoff : ∀ x, x ∉ auxNames r.tr r.b r.nuser → canonX M MJ r x = M x := fun x hx => by
    unfold canonX; rw [if_neg hx]
  obtain ⟨Rest, X, hE⟩ := hE
  by_cases ha : r.tr.aux = []
  · have hnil : auxNames r.tr r.b r.nuser = [] := by
      have hlen := hsyn.len
      rw [ha] at hlen
      have hd : r.b.types.drop r.nuser = [] := List.drop_eq_nil_of_le (by
        have : r.b.ntypes = r.b.types.length := rfl
        simp at hlen; omega)
      simp [auxNames, ha, hd]
    have hres : r.restoreP E = E := by simp [RBlock.restoreP, ha]
    rw [hres]
    refine ⟨⟨hsc.1, hsc.2.mono fun x hx => ⟨hPe x hx (by simp [hnil]), by simp [hnil]⟩⟩, fun ρ => ?_⟩
    exact interp_congr (hsc.2.mono fun x _ => (hoff x (by simp [hnil])).symm) ρ
  have hres : r.restoreP E = r.tr.restore [] r.b.nparams E := by
    simp only [RBlock.restoreP, List.isEmpty_iff, ha, if_false]
    exact restore_noRec (hrk hsc)
  rw [hres]
  have H := Nc.restore ls hl
  have SH : ScopeHyp r.tr [] (auxNs r.tr r.b r.nuser) (auxMs r.tr r.b r.nuser) r.b.nparams P
      (fun x => Dom env x ∧ x ∉ auxNames r.tr r.b r.nuser) :=
    { ns_iff := H.ns_iff, ms_ns := H.ms_ns, ms_rec := by simp, rec_ns := by simp,
      key := fun a ha => ⟨H.closed a ha, ((hkey a ha).and (constsIn_of_mentions
        (Nc.keyClean a ha))).mono fun x ⟨h1, h2⟩ => ⟨h1, h2⟩⟩,
      key_head := H.key_head,
      ctor := fun c a hca Ic Ils Ds hh => ⟨Nc.ctorDom c a hca Ic Ils Ds hh, Nc.ctorClean c a hca Ic Ils Ds hh⟩,
      fin := by simp,
      other := fun x hx hns _ => ⟨hPe x hx hns, hns⟩ }
  have hQ : ∀ ys, Ext (canonX M MJ r) ls r.b.params [] ys → Ext MJ ls r.b.params [] ys := fun ys h =>
    (Ext.congrM (P := Dom envJ) hJ S.params_consts').mp h
  have hE' : E = if lam then Spec.lamTel r.b.params (if lam then Spec.lamTel Rest X else Spec.forallTel Rest X)
      else Spec.forallTel r.b.params (if lam then Spec.lamTel Rest X else Spec.forallTel Rest X) := by
    cases lam
    · simpa [BlockModel.forallTel_append] using hE
    · simpa [lamTel_append] using hE
  rw [hE'] at hs hsc ⊢
  obtain ⟨hsc', hv⟩ := restore_read H SH (fun _ _ => rfl) lam r.b.params _ rfl hs hsc hQ
  refine ⟨hsc', fun ρ => ?_⟩
  rw [← hv ρ]
  exact interp_congr (hsc'.2.mono fun x hx => (hoff x hx.2).symm) ρ

/-- Obligation N for `Admits.smallProj`: the hidden projections of a nested record's small user member. -/
theorem smallProj_model_nested {M MJ : CInterp V} {env env' envJ envJ₁ : VEnv} {r : RBlock}
    (hM : IsModel M env) (hG : Good env) (C : CanonR M env r MJ envJ envJ₁) (htr : r.tr.types ≠ [])
    {j : Nat} (hjn : j < r.nuser) (hnz : r.b.level.isAlwaysZero = false) {c : SCtor} (hcs : ctorsOf r.b j = [c])
    {nm : Nat → Name} (hrn : ∀ i < c.fields.length, nm i ∉ r.restoredNames)
    (hadd : r.addPiProj nm j c env = some env') :
    ∃ M', IsModel M' env' ∧ Good env' ∧ env ≤ env' ∧ (∀ x, Dom env x → M' x = M x) ∧
      ∀ x, Dom env' x → ¬ Dom env x → ∃ i < c.fields.length, x = nm i := by
  have S := C.setting
  have Nc := C.nest htr
  obtain ⟨e₂, e₃, h2, h3⟩ := C.nestAdd htr
  have hcq : (ctorsOf r.b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < r.b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (r.b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hle1 : ∀ x, Dom envJ₁ x → Dom e₂ x := fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx
  obtain ⟨e, he, rfl⟩ := addPiProj_spec hadd
  obtain ⟨hfr, -, hle, -, hnd, -⟩ := addFold_spec he
  have hnd' : ((List.range c.fields.length).map nm).Nodup := by
    simpa [RBlock.piConsts, List.map_map, Function.comp_def] using hnd
  have hfresh : ∀ i < c.fields.length, ¬ Dom env (nm i) := fun i hi h =>
    h (hfr _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have hdom : ∀ i < c.fields.length, Dom e (nm i) := fun i hi =>
    addFold_dom he (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hnmA : ∀ i < c.fields.length, nm i ∉ auxNames r.tr r.b r.nuser := fun i hi h =>
    hrn i hi (List.mem_append_left _ h)
  let M' := piModel M r.b nm j c.fields.length
  have hag : ∀ x, Dom env x → M' x = M x := fun x hx =>
    piModel_other fun i hi h => hfresh i hi (h ▸ hx)
  have Nc' : NestCanon M' e r MJ := Nc.mono (fun _ ha => (C.aux_key ha).2.1) hle hag
  let Mv := canonX M' MJ r
  have hoff : ∀ x, x ∉ auxNames r.tr r.b r.nuser → Mv x = M' x := fun x hx => by
    show canonX M' MJ r x = M' x
    unfold canonX; rw [if_neg hx]
  have hall : ∀ x, Dom e₂ x → Mv x = M₃ MJ r.b x := C.canonX_e₂ h2 h3 Nc hag
  -- The member telescope names `envJ` and the member's own type, where `M` and `Mv` agree.
  have hJ : ∀ x, Dom envJ x → M x = Mv x := fun x hx => by
    rw [hoff x fun h => C.ms_not_dom h2 h3 (List.mem_append_left _ h) hx, hag x (Dom.mono C.le hx)]
  have hTJ : M (r.b.types[j]!).name = Mv (r.b.types[j]!).name := by
    rw [(Nc.userTy j hjn).2, hall _ (hle1 _ (S.type_dom hj))]
  have htel : ∀ A ∈ r.b.memberTel j, ConstsIn (fun x => M x = Mv x) A := by
    intro A hA
    unfold SBlock.memberTel at hA
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hA
    rcases hA with (hA | ⟨a, ha, rfl⟩) | rfl
    · exact (S.params_consts' A hA).mono hJ
    · simp only [SBlock.place']
      exact (constsIn_place _ _ _ _).mpr
        ((S.indices_consts hj _ (getElem!_mem' (by simpa using ha))).mono hJ)
    · exact (constsIn_appN _ _).mpr ⟨hTJ, fun a ha =>
        (List.mem_append.mp ha).elim (fun h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial)
          (fun h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial)⟩
  have hpi : ∀ k < c.fields.length, ∀ ls, Mv (nm k) ls = piVal Mv ls r.b j k := fun k hk ls => by
    rw [hoff _ (hnmA k hk)]
    show piModel M r.b nm j c.fields.length (nm k) ls = _
    rw [piModel_nm hnd' hk]
    exact lamTel_congrM' (P := fun x => M x = Mv x) (fun _ h => h) htel
  -- Restore-safety and scoping of the projections' statements.
  have hns : ∀ x ∈ auxNs r.tr r.b r.nuser, x ∈ auxMs r.tr r.b r.nuser := fun x h => List.mem_append_left _ h
  have hpar : ∀ A ∈ r.b.params, mentions (auxMs r.tr r.b r.nuser) A = false := fun A hA =>
    mentions_eq_false_of_constsIn (fun _ hx hd => C.ms_not_dom h2 h3 hx hd) (S.params_consts' A hA)
  have hidx : ∀ A ∈ (r.b.types[j]!).indices, mentions (auxMs r.tr r.b r.nuser) A = false := fun A hA =>
    mentions_eq_false_of_constsIn (fun _ hx hd => C.ms_not_dom h2 h3 hx hd) (S.indices_consts hj A hA)
  have hcidx : ∀ t ∈ c.idx, mentions (auxMs r.tr r.b r.nuser) t = false := fun t ht => by
    obtain ⟨-, hci⟩ := S.ctor_idx hj hc'
    obtain ⟨-, hct, hnb⟩ := hci t ht
    refine mentions_eq_false_of_constsIn (P := fun x => Dom envJ₁ x ∧ x ∉ r.b.names)
      (fun x hx ⟨hd, hn⟩ => ?_) (hct.and (constsIn_of_mentions hnb))
    rcases C.ms_cases h2 h3 hx with h | h
    · exact hn h
    · exact h hd
  have hfld : ∀ k < c.fields.length, restoreSafe (auxNs r.tr r.b r.nuser) (auxMs r.tr r.b r.nuser)
      (ownLevels r.b.uvars) r.b.nparams (c.fields[k]!).ty (r.b.nparams + k) = true := fun k hk =>
    field_restoreSafe S Nc.safe hj hc' hk
  let P : Name → Prop := fun x => Dom e₂ x ∨ ∃ i < c.fields.length, nm i = x
  let P' : Name → Prop := fun x => Dom e x ∧ x ∉ auxNames r.tr r.b r.nuser
  have hPe : ∀ x, P x → x ∉ auxNames r.tr r.b r.nuser → Dom e x := by
    rintro x (hx | ⟨i, hi, rfl⟩) hna
    · rcases C.dom_e₂_cases h2 hx with h | h | ⟨d, hd, rfl⟩ | ⟨d, hd, q, c', hq, rfl⟩
      · exact absurd h hna
      · exact Dom.mono hle (Dom.mono C.le h)
      · exact Dom.mono hle (Nc.userTy d hd).1
      · exact Dom.mono hle (Nc.userCtor d hd q c' hq).1
    · exact hdom i hi
  have hrk : ∀ {E : VExpr} {k : Nat}, Scoped P k E →
      mentions ((auxRecTable r.b r.nuser).map (·.1)) E = false := by
    intro E k hE
    refine mentions_eq_false_of_constsIn (P := P) ?_ hE.2
    intro x hx hPx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, he'⟩ := mem_auxRecTable hp
    rw [he'] at hPx
    rcases hPx with hPx | ⟨i', hi', hnm⟩
    · exact BlockModel.Setting.rec_fresh h3 (recName_mem (by omega)) hPx
    · exact hrn i' hi' (by
        rw [hnm]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have read := restoreP_read S C.syn Nc' (fun a ha => (C.aux_key ha).2.1.mono fun _ h => Dom.mono hle h)
    (fun x hx => (hJ x hx).symm.trans (C.agree x hx)) hPe hrk
  have hms : ∀ k < c.fields.length, nm k ∉ auxMs r.tr r.b r.nuser := fun k hk => hrn k hk
  have hsc : ∀ i < c.fields.length, Scoped P 0 (r.b.projTyPM nm j c i) := fun i hi =>
    Setting.projTyPM_scoped S h2 h3 (P := P) (fun x hx => Or.inl hx) hcs hi fun k hk => Or.inr ⟨k, by omega, rfl⟩
  have hTy : ∀ i < c.fields.length, Scoped P' 0 (r.restoreP (r.b.projTyPM nm j c i)) ∧
      ∀ ls, ls.length = r.b.uvars → ∀ ρ,
        interp M' ls (r.restoreP (r.b.projTyPM nm j c i)) ρ = interp Mv ls (r.b.projTyPM nm j c i) ρ :=
    fun i hi => by
      have hshape : ∃ Rest X, r.b.projTyPM nm j c i = if false then Spec.lamTel (r.b.params ++ Rest) X
          else Spec.forallTel (r.b.params ++ Rest) X := by
        unfold SBlock.projTyPM SBlock.projTelM
        exact ⟨_, _, by simp only [List.append_assoc]; rfl⟩
      have hrs := projTyPM_restoreSafeTop hns hpar hidx (fun k hk => hms k (by omega)) (hfld i hi)
      refine ⟨(read false _ _ (List.length_replicate (n := r.b.uvars) (a := 0)) hshape hrs (hsc i hi)).1, fun ls hl =>
        (read false _ ls hl hshape hrs (hsc i hi)).2⟩
  have hIo : ∀ i < c.fields.length,
      (Scoped P' 0 (r.restoreP (r.b.projIotaPM nm c i).lhs) ∧
        ∀ ls, ls.length = r.b.uvars → ∀ ρ, interp M' ls (r.restoreP (r.b.projIotaPM nm c i).lhs) ρ =
          interp Mv ls (r.b.projIotaPM nm c i).lhs ρ) ∧
      (Scoped P' 0 (r.restoreP (r.b.projIotaPM nm c i).rhs) ∧
        ∀ ls, ls.length = r.b.uvars → ∀ ρ, interp M' ls (r.restoreP (r.b.projIotaPM nm c i).rhs) ρ =
          interp Mv ls (r.b.projIotaPM nm c i).rhs ρ) ∧
      (Scoped P' 0 (r.restoreP (r.b.projIotaPM nm c i).type) ∧
        ∀ ls, ls.length = r.b.uvars → ∀ ρ, interp M' ls (r.restoreP (r.b.projIotaPM nm c i).type) ρ =
          interp Mv ls (r.b.projIotaPM nm c i).type ρ) := fun i hi => by
    obtain ⟨sl, sr, st⟩ := Setting.projIotaPM_scoped S h2 h3 (P := P) (fun x hx => Or.inl hx) hcs hi
      (Or.inr ⟨i, hi, rfl⟩)
    obtain ⟨rl, rr, rt⟩ := projIotaPM_restoreSafeTop (nm := nm) hns hi hpar hcidx (hms i hi) hfld
    have go : ∀ (lam : Bool) (E : VExpr), (∃ Rest X, E = if lam then Spec.lamTel (r.b.params ++ Rest) X
        else Spec.forallTel (r.b.params ++ Rest) X) →
        restoreSafeTop (auxNs r.tr r.b r.nuser) (auxMs r.tr r.b r.nuser) (ownLevels r.b.uvars) r.b.nparams E =
          true → Scoped P 0 E → Scoped P' 0 (r.restoreP E) ∧
        ∀ ls, ls.length = r.b.uvars → ∀ ρ, interp M' ls (r.restoreP E) ρ = interp Mv ls E ρ :=
      fun lam E hE hs hc => ⟨(read lam E _ (List.length_replicate (n := r.b.uvars) (a := 0)) hE hs hc).1, fun ls hl => (read lam E ls hl hE hs hc).2⟩
    exact ⟨go true _ ⟨_, _, rfl⟩ rl sl, go true _ ⟨_, _, rfl⟩ rr sr, go false _ ⟨_, _, rfl⟩ rt st⟩
  have hPd : ∀ {E : VExpr}, Scoped P' 0 E → Scoped (Dom e) 0 E := fun h => ⟨h.1, h.2.mono fun _ h => h.1⟩
  have hM₁ : IsModel M' e := by
    refine IsModel.addFold hM hG he hag fun x hx ls hl ρ => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    show M' (nm i) ls ∈ˢ interp M' ls (r.restoreP (r.b.projTyPM nm j c i)) ρ
    rw [(hTy i hi').2 ls hl ρ, interp_closed _ _ (hsc i hi').1 ρ, ← hoff _ (hnmA i hi'), hpi i hi' ls]
    exact Setting.piVal_mem S h2 h3 hall hnz hcs hpi hl hi'
  have hG₁ : Good e := by
    refine Good.addFold hG he fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact hPd (hTy i (List.mem_range.mp hi)).1
  obtain ⟨hM₂, hG₂⟩ := foldl_addDefEq (M := M')
      (dfs := (List.range c.fields.length).map (r.piIota nm c)) hM₁ hG₁ fun df hdf => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hdf
    have hi' := List.mem_range.mp hi
    obtain ⟨⟨sl, el⟩, ⟨sr, er⟩, ⟨st, et⟩⟩ := hIo i hi'
    refine ⟨fun ls hl ρ => ?_, hPd sl, hPd sr, hPd st⟩
    show interp M' ls (r.restoreP (r.b.projIotaPM nm c i).lhs) ρ =
        interp M' ls (r.restoreP (r.b.projIotaPM nm c i).rhs) ρ ∧
      interp M' ls (r.restoreP (r.b.projIotaPM nm c i).lhs) ρ ∈ˢ
        interp M' ls (r.restoreP (r.b.projIotaPM nm c i).type) ρ
    rw [el ls hl ρ, er ls hl ρ, et ls hl ρ]
    exact Setting.piIota_law S h2 h3 hall hnz hcs hpi hl hi' ρ
  refine ⟨M', hM₂, hG₂, hle.trans (le_foldl_addDefEq _ _), hag, fun x hx hn => ?_⟩
  have hxe : Dom e x := by unfold Dom at hx ⊢; rwa [constants_foldl_addDefEq] at hx
  obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hxe
  rcases (addFold_spec he).2.2.2.1 x ci hci with ⟨y, hy, rfl, -⟩ | hold
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  · exact absurd (by unfold Dom; rw [hold]; nofun) hn

/-- Obligation N for `Admits.smallEta`: structure eta through a nested record's hidden projections. Their iota rules
hold restored in `M`, hence unrestored in `canonX M MJ r` (`restoreP_read`), where `smallEta_law` gives eta; the rule
names no auxiliary type, so `M` reads it as `canonX M MJ r` does. -/
theorem smallEta_model_nested {M MJ : CInterp V} {env envJ envJ₁ : VEnv} {r : RBlock}
    (hM : IsModel M env) (hG : Good env) (C : CanonR M env r MJ envJ envJ₁) (htr : r.tr.types ≠ [])
    {j : Nat} (hjn : j < r.nuser) {c : SCtor} (hcs : ctorsOf r.b j = [c])
    (hidx0 : (r.b.types[j]!).indices = []) {nm : Nat → Name}
    (hrn : ∀ i < c.fields.length, nm i ∉ r.restoredNames)
    (hk : ∀ i < c.fields.length,
      env.constants (nm i) = some ⟨r.b.uvars, r.restoreP (r.b.projTyPM nm j c i)⟩)
    (hδ : ∀ i < c.fields.length, env.defeqs (r.piIota nm c i)) :
    IsModel M (env.addDefEq (r.b.etaRulePM nm j c)) ∧ Good (env.addDefEq (r.b.etaRulePM nm j c)) := by
  have S := C.setting
  have Nc := C.nest htr
  obtain ⟨e₂, e₃, h2, h3⟩ := C.nestAdd htr
  have hcq : (ctorsOf r.b j)[0]? = some c := by rw [hcs]; rfl
  have hj : j < r.b.ntypes := lt_of_ctor hcq
  have hc' : c ∈ (r.b.types[j]!).ctors := List.mem_of_getElem? hcq
  have hle1 : ∀ x, Dom envJ₁ x → Dom e₂ x := fun x hx => Dom.mono (addFold_spec h2).2.2.1 hx
  have hdom : ∀ i < c.fields.length, Dom env (nm i) := fun i hi => by unfold Dom; rw [hk i hi]; nofun
  have hnmA : ∀ i < c.fields.length, nm i ∉ auxNames r.tr r.b r.nuser := fun i hi h =>
    hrn i hi (List.mem_append_left _ h)
  let Mv := canonX M MJ r
  have hoff : ∀ x, x ∉ auxNames r.tr r.b r.nuser → Mv x = M x := fun x hx => by
    show canonX M MJ r x = M x
    unfold canonX; rw [if_neg hx]
  have hall : ∀ x, Dom e₂ x → Mv x = M₃ MJ r.b x := C.canonX_e₂ h2 h3 Nc fun _ _ => rfl
  have hJ : ∀ x, Dom envJ x → M x = Mv x := fun x hx =>
    (hoff x fun h => C.ms_not_dom h2 h3 (List.mem_append_left _ h) hx).symm
  have hns : ∀ x ∈ auxNs r.tr r.b r.nuser, x ∈ auxMs r.tr r.b r.nuser := fun x h => List.mem_append_left _ h
  have hpar : ∀ A ∈ r.b.params, mentions (auxMs r.tr r.b r.nuser) A = false := fun A hA =>
    mentions_eq_false_of_constsIn (fun _ hx hd => C.ms_not_dom h2 h3 hx hd) (S.params_consts' A hA)
  have hcidx : ∀ t ∈ c.idx, mentions (auxMs r.tr r.b r.nuser) t = false := fun t ht => by
    obtain ⟨-, hci⟩ := S.ctor_idx hj hc'
    obtain ⟨-, hct, hnb⟩ := hci t ht
    refine mentions_eq_false_of_constsIn (P := fun x => Dom envJ₁ x ∧ x ∉ r.b.names)
      (fun x hx ⟨hd, hn⟩ => ?_) (hct.and (constsIn_of_mentions hnb))
    rcases C.ms_cases h2 h3 hx with h | h
    · exact hn h
    · exact h hd
  have hfld : ∀ k < c.fields.length, restoreSafe (auxNs r.tr r.b r.nuser) (auxMs r.tr r.b r.nuser)
      (ownLevels r.b.uvars) r.b.nparams (c.fields[k]!).ty (r.b.nparams + k) = true := fun k hk =>
    field_restoreSafe S Nc.safe hj hc' hk
  let P : Name → Prop := fun x => Dom e₂ x ∨ ∃ i < c.fields.length, nm i = x
  have hPe : ∀ x, P x → x ∉ auxNames r.tr r.b r.nuser → Dom env x := by
    rintro x (hx | ⟨i, hi, rfl⟩) hna
    · rcases C.dom_e₂_cases h2 hx with h | h | ⟨d, hd, rfl⟩ | ⟨d, hd, q, c', hq, rfl⟩
      · exact absurd h hna
      · exact Dom.mono C.le h
      · exact (Nc.userTy d hd).1
      · exact (Nc.userCtor d hd q c' hq).1
    · exact hdom i hi
  have hrk : ∀ {E : VExpr} {k : Nat}, Scoped P k E →
      mentions ((auxRecTable r.b r.nuser).map (·.1)) E = false := by
    intro E k hE
    refine mentions_eq_false_of_constsIn (P := P) ?_ hE.2
    intro x hx hPx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, he'⟩ := mem_auxRecTable hp
    rw [he'] at hPx
    rcases hPx with hPx | ⟨i', hi', hnm⟩
    · exact BlockModel.Setting.rec_fresh h3 (recName_mem (by omega)) hPx
    · exact hrn i' hi' (by
        rw [hnm]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have read := restoreP_read S C.syn Nc (fun a ha => (C.aux_key ha).2.1)
    (fun x hx => (hJ x hx).symm.trans (C.agree x hx)) hPe hrk
  have hlaw : ∀ ls, ls.length = r.b.uvars → ∀ i < c.fields.length,
      interp Mv ls (r.b.projIotaPM nm c i).lhs [] = interp Mv ls (r.b.projIotaPM nm c i).rhs [] := by
    intro ls hl i hi
    obtain ⟨sl, sr, -⟩ := Setting.projIotaPM_scoped S h2 h3 (P := P) (fun x hx => Or.inl hx) hcs hi
      (Or.inr ⟨i, hi, rfl⟩)
    obtain ⟨rl, rr, -⟩ := projIotaPM_restoreSafeTop (nm := nm) hns hi hpar hcidx (hrn i hi) hfld
    rw [← (read true (r.b.projIotaPM nm c i).lhs ls hl ⟨_, _, rfl⟩ rl sl).2 [],
      ← (read true (r.b.projIotaPM nm c i).rhs ls hl ⟨_, _, rfl⟩ rr sr).2 []]
    exact (hM.defeq (hδ i hi) ls hl []).1
  have hT : M (r.b.types[j]!).name = Mv (r.b.types[j]!).name :=
    (Nc.userTy j hjn).2.trans (hall _ (hle1 _ (S.type_dom hj))).symm
  have hC : M c.name = Mv c.name :=
    (Nc.userCtor j hjn 0 c hcq).2.trans (hall _ (BlockModel.Setting.ctor_dom h2 (mem_ctors_name hcq))).symm
  obtain ⟨sl, sr, st⟩ := Setting.etaRulePM_scopedG S h2 h3 (P := fun x => Dom env x ∧ M x = Mv x)
    (fun x hx => ⟨Dom.mono C.le hx, hJ x hx⟩) hcs ⟨(Nc.userTy j hjn).1, hT⟩
    ⟨(Nc.userCtor j hjn 0 c hcq).1, hC⟩ (nm := nm) fun i hi => ⟨hdom i hi, (hoff _ (hnmA i hi)).symm⟩
  have hPd : ∀ {E : VExpr}, Scoped (fun x => Dom env x ∧ M x = Mv x) 0 E → Scoped (Dom env) 0 E :=
    fun h => ⟨h.1, h.2.mono fun _ h => h.1⟩
  refine ⟨hM.addDefEq fun ls hl ρ => ?_, Good.addDefEq hG (hPd sl) (hPd sr) (hPd st)⟩
  have e : ∀ {E : VExpr}, Scoped (fun x => Dom env x ∧ M x = Mv x) 0 E → interp M ls E ρ = interp Mv ls E ρ :=
    fun h => interp_congr (h.2.mono fun _ h => h.2) ρ
  rw [e sl, e sr, e st]
  exact Setting.smallEta_law S h2 h3 hall hcs hidx0 hl (hlaw ls hl) ρ

end Soulgem.SmallProj
