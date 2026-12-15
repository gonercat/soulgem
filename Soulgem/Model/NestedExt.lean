import Soulgem.Model.NestedEq
import Soulgem.Model.NestedTel

/-! # Nested blocks: every family's arguments lie in its container's parameter types -/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel

universe u
variable {V : Type u} [SetTheory V]

open Classical in
/-- `M₃`, except that an auxiliary type `ready` does not hold reads as its key, and an auxiliary constructor as its
container's constructor, both over the parameters. A constructor type that names only `ready` auxiliary types reads
here as in `M₃`, and its restored type reads in `M₃` as it reads here (R1: the restored environment of `ArgTyped`). -/
noncomputable def readyOv (M : CInterp V) (b : SBlock) (tr : Translated) (ls : List Nat) (ready : Nat → Prop) :
    CInterp V := fun c lvls =>
  match tr.aux.find? (·.name == c) with
  | some a =>
    if ∃ g, tr.aux[g]? = some a ∧ ¬ ready g then
      Soulgem.lamTel M ls b.params (fun ρ => interp (M₃ M b) ls a.key ρ) []
    else M₃ M b c lvls
  | none =>
    match tr.auxOfCtor? c with
    | some a =>
      match headArgs a.key with
      | (.const Ic Ils, Ds) => Soulgem.lamTel M ls b.params
          (fun ρ => interp (M₃ M b) ls (appN (.const (c.replacePrefix a.name Ic) Ils) Ds) ρ) []
      | _ => M₃ M b c lvls
    | none => M₃ M b c lvls

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

theorem key_consts {a : Aux} (_ha : a ∈ tr.aux) {J : Name} {lv : List VLevel} {Ds : List VExpr}
    {r : RBlock} {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) :
    ConstsIn (fun c => Dom env₁ c ∨ c ∈ ((b.types.take nuser).flatMap (·.ctors)).map (·.name))
      a.key := by
  obtain ⟨k, -, he, -, hkc, -⟩ := hs.read (N.canon r hs.mem)
  refine EqL.constsIn he (constsIn_subst (constsIn_argSubst (fun D hD =>
    (N.key_dom hs D hD).mono fun _ h => h.1.imp_right fun hc => NWF.user_of_key hc h.2)) ?_)
  exact constsIn_instL.mpr (hkc.mono fun _ h => Or.inl (Dom.mono N.S.le₁ h))

theorem readyOv_other {ls : List Nat} {ready : Nat → Prop} {c : Name} (hc : c ∉ auxNs tr b nuser) :
    readyOv M b tr ls ready c = M₃ M b c := by
  have hf : tr.aux.find? (·.name == c) = none := by
    cases h : tr.aux.find? (·.name == c) with
    | none => rfl
    | some _ => exact absurd ((N.ns_iff c).mpr (Or.inl (by simp [h]))) hc
  have hk : tr.auxOfCtor? c = none := by
    cases h : tr.auxOfCtor? c with
    | none => rfl
    | some _ => exact absurd ((N.ns_iff c).mpr (Or.inr (by simp [h]))) hc
  funext lvls
  unfold readyOv
  rw [hf]; dsimp only; rw [hk]

theorem readyOv_ready {ls : List Nat} {ready : Nat → Prop} {g : Nat} {a : Aux} (ha : tr.aux[g]? = some a)
    (hr : ready g) : readyOv M b tr ls ready a.name = M₃ M b a.name := by
  have hn : ¬ ∃ g', tr.aux[g']? = some a ∧ ¬ ready g' := fun ⟨g', hg', hnr⟩ =>
    hnr (N.aux_idx_inj ha hg' rfl ▸ hr)
  funext lvls
  unfold readyOv
  rw [N.aux_find ha]; dsimp only; rw [ite_eq_right hn]

/-- `M₃` reads the constants of `env₁` and the user constructors as the carrier model does. -/
theorem m3_agree {c : Name}
    (hc : Dom env₁ c ∨ c ∈ ((b.types.take nuser).flatMap (·.ctors)).map (·.name)) :
    M₁ M b (carrierFn M b) c = M₃ M b c := by
  obtain ⟨e₂, e₃, h2, h3, -⟩ := N.envT_split
  rcases hc with hc | hc
  · exact (BlockModel.Setting.hag₃₁ h2 h3 c hc).symm
  · have hcm := NWF.ctor_of_user hc
    have hnn : c ∉ b.names := fun hn =>
      (List.nodup_append.mp N.S.hwf.syn.nodup).2.2 _ hn _ hcm rfl
    rw [M₁_other hnn, BlockModel.Setting.hag₃ h3 c (BlockModel.Setting.ctor_dom h2 hcm)]
    exact N.base c hcm

/-- Restoration against `M₃` for the auxiliary types the families below `j` stand for, at every valuation of the
parameters: those carry their keys by `fam_eq`, the rest read as their keys by `readyOv`. -/
theorem restoreHypR {j : Nat} (hX : ExtUpTo M b rec fams MJf j) {ls : List Nat} (hl : ls.length = b.uvars) :
    RestoreHyp (readyOv M b tr ls (Covered tr rec (fams.take j))) (M₃ M b) ls tr [] (auxNs tr b nuser)
      (auxMs tr b nuser) (ownLevels b.uvars) b.nparams (fun xs => Ext M ls b.params [] xs) where
  ns_iff := N.ns_iff
  ms_ns := fun _ h => List.mem_append_left _ h
  ms_rec := fun _ h => absurd h List.not_mem_nil
  rec_ns := fun _ h => absurd h List.not_mem_nil
  key_head := fun a ha => by
    obtain ⟨J, lv, Ds, r, m, d, hs⟩ := N.aux_mem_spec ha
    obtain ⟨k, -, he, -, -, ⟨c, us, as, rfl⟩, -⟩ := hs.read (N.canon r hs.mem)
    rw [atKey_appN_const] at he
    obtain ⟨us', as', he', -, -⟩ := EqL.appN_const he
    exact ⟨c, us', as', by rw [he', headArgs_appN_const]⟩
  other := fun c hc => by
    rw [rename_of_not_key fun _ h => absurd h List.not_mem_nil]; exact N.readyOv_other hc
  closed := fun a ha => by
    obtain ⟨J, lv, Ds, r, m, d, hs⟩ := N.aux_mem_spec ha
    exact N.key_closed' hs
  aux := fun a ha xs _ hxs => by
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem ha
    have hag := List.getElem?_eq_getElem hg
    by_cases hr : Covered tr rec (fams.take j) g
    · rw [N.readyOv_ready hag hr, ownLevels_eval hl]
      obtain ⟨j', hj', r, hr', σ, hσ, hk⟩ := hr
      have hj'j : j' < j := by rw [List.length_take] at hj'; omega
      have hj'l : j' < fams.length := by rw [List.length_take] at hj'; omega
      simp only [List.getElem_take] at hr' hk
      obtain ⟨a₀, ha₀, hs⟩ := N.slotSpec hj'l hr' hσ hk
      rw [hag, Option.some.injEq] at ha₀; subst ha₀
      have hX' : ExtUpTo M b rec fams MJf (j' + 1) := hX.mono (by omega)
      have hdom : Dom env₁ tr.aux[g].name := by
        have := N.S.type_dom hs.hd
        rwa [N.member_name hag hs.hd] at this
      have e := aux_keys N.S (N.canon r (List.mem_of_getElem? hr')) hs (NWF.m_lt hs) N.S.nodup
        (N.link_fam hs.link).1 (C := carrierFn M b) hxs
        (N.keyExt_at_of (hX j' hj'j hj'l hr') hs hl hxs fun _ _ _ _ _ => rfl)
        (by
          show carrier M ls b xs.reverse (nuser + g) = _
          rw [N.fam_eq hl hxs j' hX' hj'l hr' σ hσ g hk, N.allKeys_slotK hl hxs hX' hj'l hr' hσ hk])
      rw [← N.m3_agree (Or.inl hdom), e]
      exact interp_congr ((N.key_consts (List.getElem_mem hg) hs).mono fun c hc => N.m3_agree hc) _
    · unfold readyOv
      rw [N.aux_find hag]; dsimp only
      rw [ite_eq_left ⟨g, hag, hr⟩, apps_lamTel hxs, List.append_nil]
  ctor := fun c a hc Ic Ils Ds hkey xs _ hxs => by
    unfold readyOv
    rw [N.auxCtor_not_aux hc]; dsimp only
    rw [hc]; dsimp only; rw [hkey]; dsimp only
    rw [apps_lamTel hxs, List.append_nil]

/-- The restored environment of user constructors that the families below `j` make ready has `M₃` as a model. -/
theorem model_envR {j : Nat} (hX : ExtUpTo M b rec fams MJf j) {cs : List SCtor} {envR : VEnv}
    (hcs : ∀ c ∈ cs, c ∈ (b.types.take nuser).flatMap (·.ctors) ∧
      CtorReady tr (Covered tr rec (fams.take j)) c)
    (hR : addRestored tr b nuser cs env = some envR) : IsModel (M₃ M b) envR := by
  obtain ⟨e₂, e₃, h2, h3, he⟩ := N.envT_split
  rw [addRestored_eq] at hR
  refine IsModel.addFold N.S.hM N.S.hG hR N.envT_agree fun x hx ls hl ρ => ?_
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have hwt := N.S.hwt
    rw [withTypes_eq] at hwt
    exact (N.S.model₃₁ h2 h3).const
      (addFold_get hwt (List.mem_map.mpr ⟨t, List.mem_of_mem_take ht, rfl⟩)) ls hl ρ
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hcu, hready⟩ := hcs c hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcu
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take ht)
    have hcj : c ∈ (b.types[k]!).ctors := by rwa [← getElem_eq_getElem! hk]
    have hcb : c ∈ b.ctors := List.mem_flatMap.mpr ⟨_, List.getElem_mem hk, hct⟩
    obtain ⟨Ps, hPl, hty, hPd⟩ := N.S.ctor_shape k hk c hcj
    obtain ⟨q, hq, hcq⟩ := List.mem_iff_getElem.mp hcj
    have hcq' : (ctorsOf b k)[q]? = some c := by
      simp only [ctorsOf]; rw [List.getElem?_eq_getElem hq, hcq]
    have hcT : envT.constants c.name = some { uvars := b.uvars, type := c.type } := by
      rw [he, constants_iotaFold]
      exact (addFold_spec h3).2.2.1.constants (addFold_get h2 (List.mem_map.mpr ⟨c, hcb, rfl⟩))
    have hmem := N.modelT.1.const hcT ls hl
    have hs : restoreSafeTop (auxNs tr b nuser) (auxMs tr b nuser) (ownLevels b.uvars) b.nparams c.type
        = true := by
      have h := N.safe
      unfold RestoreSafe at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact h.1 _ (List.mem_of_mem_take ht) c hct
    have hsc := N.S.ctor_type_scoped hcq'
    have hagc : ConstsIn (fun x => readyOv M b tr ls (Covered tr rec (fams.take j)) x = M₃ M b x) c.type := by
      refine ((constsIn_of_mentions_imp (P := fun x => Dom env₁ x →
        readyOv M b tr ls (Covered tr rec (fams.take j)) x = M₃ M b x) fun x hm hdom => ?_).and
          hsc.2).mono fun x ⟨h, hd⟩ => h hd
      by_cases hns : x ∈ auxNs tr b nuser
      · rcases (N.ns_iff x).mp hns with hf | hf
        · obtain ⟨a, haf⟩ := Option.isSome_iff_exists.mp hf
          have hax : a.name = x := by simpa using List.find?_some haf
          obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some haf)
          subst hax
          exact N.readyOv_ready (List.getElem?_eq_getElem hg)
            (hready g _ (List.getElem?_eq_getElem hg) hm)
        · simp [N.auxCtor_none_of_dom hdom] at hf
      · exact N.readyOv_other hns
    show M₃ M b c.name ls ∈ˢ interp (M₃ M b) ls (tr.restore [] b.nparams c.type) ρ
    rw [hty] at hs hsc hmem hagc ⊢
    have hPs : ∀ A ∈ Ps, ConstsIn (fun x => readyOv M b tr ls (Covered tr rec (fams.take j)) x = M₃ M b x) A :=
      fun A hA => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
        exact ((scoped_tel_inv false (P := fun x => readyOv M b tr ls (Covered tr rec (fams.take j)) x =
          M₃ M b x) (k := 0) ⟨hsc.1, hagc⟩).1 i hi).2
    have hQ : ∀ ys, Ext (readyOv M b tr ls (Covered tr rec (fams.take j))) ls Ps [] ys →
        Ext M ls b.params [] ys := fun ys hys =>
      N.S.ctor_params_ext (M' := M₃ M b) (BlockModel.Setting.hag₃₁ h2 h3) hPl hPd ls
        ((Ext.congrM (fun _ h => h) hPs).mp hys)
    have SH : ScopeHyp tr [] (auxNs tr b nuser) (auxMs tr b nuser) b.nparams (fun _ => True)
        (fun _ => True) :=
      { ns_iff := N.ns_iff
        ms_ns := fun _ h => List.mem_append_left _ h
        ms_rec := fun _ h => absurd h List.not_mem_nil
        rec_ns := fun _ h => absurd h List.not_mem_nil
        key := fun a ha => by
          obtain ⟨J, lv, Ds, r, m, d, hs⟩ := N.aux_mem_spec ha
          exact ⟨N.key_closed' hs, constsIn_of_mentions_imp fun _ _ => trivial⟩
        key_head := (N.restoreHypR hX hl).key_head
        ctor := fun _ _ _ _ _ _ _ => trivial
        fin := fun _ _ => trivial
        other := fun _ _ _ _ => trivial }
    have hrs := SH.scoped_restore_tel false Ps _ hPl hs
      ⟨hsc.1, constsIn_of_mentions_imp fun _ _ => trivial⟩
    have E := RestoreHyp.interp_restore_tel (N.restoreHypR hX hl) false Ps _ hPl hs hQ
    simp only [Bool.false_eq_true, ↓reduceIte] at hrs E
    rw [interp_closed _ _ hrs.1 ρ]
    rw [E, interp_congr hagc []]
    exact hmem []

/-- A family's arguments, read in the carrier model, read as in `M₃`: they name constants of `env₁` and user
constructors only. -/
theorem famArgs_agree {j : Nat} (hj : j < fams.length) :
    ∀ D ∈ fams[j].Ds, ConstsIn (fun c => M₁ M b (carrierFn M b) c = M₃ M b c) D := by
  obtain ⟨r, -, ⟨-, -, -, hhid, -⟩, hargs⟩ := N.famsOK.1 j hj
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hD
  have hP : i < (r.b.params.map (·.instL fams[j].lv)).length := by rw [← hargs.1]; exact hi
  refine ((N.arg_dom (hargs.2 i hi hP)).and (constsIn_of_mentions (hhid _ hD))).mono
    fun c ⟨hc, hnh⟩ => ?_
  rcases hc hnh with hc | hc
  · exact N.m3_agree (Or.inl hc)
  · exact N.m3_agree (Or.inr (NWF.user_of_key hc hnh))

/-- Family `j`'s arguments lie in its container's parameter types once the families below it have theirs: each
argument is typed in `envT` or in a restored environment of constructors those families make ready, and `M₃` models
both. -/
theorem extFam {j : Nat} (hX : ExtUpTo M b rec fams MJf j) (hj : j < fams.length) {r : RBlock}
    (hr : rec[fams[j].ri]? = some r) : SlotExt M b MJf fams[j].lv fams[j].Ds r := by
  intro ls ps _ hps
  obtain ⟨r', hr', -, hargs⟩ := N.famsOK.1 j hj
  rw [hr, Option.some.injEq] at hr'; subst hr'
  have hkt : ArgsTyped (fun D A => ∃ E, IsModel (M₃ M b) E ∧ E.HasType b.uvars b.params.reverse D A)
      (r.b.params.map (·.instL fams[j].lv)) fams[j].Ds := by
    refine ⟨hargs.1, fun i h h' => ?_⟩
    rcases hargs.2 i h h' with hT | ⟨cs, envR, hcs, hR, hT, -, -⟩
    · exact ⟨envT, N.modelT.1, hT⟩
    · exact ⟨envR, N.model_envR hX hcs hR, hT⟩
  exact keyArgs_ext N.S (N.canon r (List.mem_of_getElem? hr)) N.envT_agree hkt (N.famArgs_agree hj) hps

/-- Every family's arguments lie in its container's parameter types, by induction over the families. -/
theorem extAll : ExtUpTo M b rec fams MJf fams.length := by
  suffices h : ∀ K, K ≤ fams.length → ExtUpTo M b rec fams MJf K from h _ (Nat.le_refl _)
  intro K
  induction K with
  | zero => intro _ j hj; omega
  | succ K ih =>
    intro hK j hj hjl r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact ih (by omega) j h hjl hr
    · exact N.extFam (ih (by omega)) hjl hr

/-- A slot's arguments lie in the container's parameter types at the parameters `ps`. -/
theorem keyExt {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock}
    {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) {ls : List Nat} {ps : List V}
    (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps) :
    Ext (MJf r) (lv.map (VLevel.eval ls)) r.b.params []
      (Ds.map (interp (M₁ M b (carrierFn M b)) ls · ps.reverse)) := by
  obtain ⟨j, hj, rfl, rfl, hr, -, -, -⟩ := hs.link
  exact N.extAll j hj hj hr hl hps

/-- `keyExt` read through any tuple that is the carrier at the user types. -/
theorem keyExt_at {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock}
    {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) {ls : List Nat} {ps : List V}
    (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps) {X : List Nat → List V → Nat → V}
    (hX : ∀ s < b.ntypes, s < nuser → ∀ ls ρ, X ls ρ s = carrier M ls b ρ s) :
    Ext (MJf r) (lv.map (VLevel.eval ls)) r.b.params []
      (Ds.map (interp (M₁ M b X) ls · ps.reverse)) :=
  N.keyExt_at_of (fun hl' hps' => N.keyExt hs hl' hps') hs hl hps hX

theorem allKeys_slot {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps)
    {j : Nat}
    (hj : j < fams.length) {r : RBlock} (hr : rec[fams[j].ri]? = some r) {s g : Nat}
    (hs : s < r.b.ntypes) (hk : KeyRel tr fams[j].lv fams[j].Ds r g s) :
    allKeys M b rec tr nuser fams MJf ls ps (nuser + g) = carrier (MJf r)
      (fams[j].lv.map (VLevel.eval ls)) r.b
      (keyArgs (M₁ M b (carrierFn M b)) ls fams[j].Ds ps.reverse) s :=
  N.allKeys_slotK hl hps (N.extAll.mono (by omega)) hj hr hs hk

theorem allKeys_aux {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps)
    {n : Nat} {a : Aux}
    {J : Name} {lv : List VLevel} {Ds : List VExpr} {r : RBlock} {m d : Nat}
    (hs : Slot rec n tr b nuser fams a J lv Ds r m d) :
    allKeys M b rec tr nuser fams MJf ls ps d = carrier (MJf r) (lv.map (VLevel.eval ls)) r.b
      (keyArgs (M₁ M b (carrierFn M b)) ls Ds ps.reverse) m := by
  obtain ⟨j, hj, rfl, rfl, hr, hge, hk, -⟩ := hs.link
  have := N.allKeys_slot hl hps hj hr hs.m_lt hk
  rwa [Nat.add_sub_cancel' hge] at this

theorem restoreHyp {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars)
    (hps : Ext M ls b.params [] ps) :
    RestoreHyp (canonOverride M b (patch M b ls ps.reverse (allKeys M b rec tr nuser fams MJf ls
        ps)) ls tr ps)
      (M₁ M b (patch M b ls ps.reverse (allKeys M b rec tr nuser fams MJf ls ps))) ls tr []
      (auxNs tr b nuser) (auxMs tr b nuser) (ownLevels b.uvars) b.nparams (· = ps) := by
  have h := N.restoreHypK N.extAll hl hps
  rwa [N.zTuple_full, N.keyOv_full] at h

theorem frame {a : Aux} (ha : a ∈ tr.aux) {J : Name} {lv : List VLevel} {Ds : List VExpr}
    {r : RBlock} {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d)
    {j : Nat} (hj : j < fams.length) (hlv : fams[j].lv = lv) (hDs : fams[j].Ds = Ds)
    (hr : rec[fams[j].ri]? = some r) (hk : KeyRel tr lv Ds r (d - nuser) m)
    {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps) :
    AuxFrame M env env₁ b (MJf r) (envJf r) (envJ₁f r) rec b.nparams tr a J lv Ds r m d nuser fams
      fams[j].ri (Covered tr rec (fams.take j)) ls ps
      (allKeys M b rec tr nuser fams MJf ls ps)
      (canonOverride M b (patch M b ls ps.reverse (allKeys M b rec tr nuser fams MJf ls ps)) ls tr ps)
      (auxNs tr b nuser) (auxMs tr b nuser) (ownLevels b.uvars) := by
  have F := N.frameK N.extAll ha hs hj hj hlv hDs hr hk hl hps
  rwa [N.zTuple_full, N.keyOv_full] at F

theorem frameOf {a : Aux} (ha : a ∈ tr.aux) {J : Name} {lv : List VLevel} {Ds : List VExpr}
    {r : RBlock} {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d)
    {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars) (hps : Ext M ls b.params [] ps) :
    ∃ ri earlier, AuxFrame M env env₁ b (MJf r) (envJf r) (envJ₁f r) rec b.nparams tr a J lv Ds
      r m d nuser fams ri earlier ls ps (allKeys M b rec tr nuser fams MJf ls ps)
      (canonOverride M b (patch M b ls ps.reverse (allKeys M b rec tr nuser fams MJf ls ps)) ls tr ps)
      (auxNs tr b nuser) (auxMs tr b nuser) (ownLevels b.uvars) :=
  let ⟨_, hj, hlv, hDs, hr, _, hk, _⟩ := hs.link
  ⟨_, _, N.frame ha hs hj hlv hDs hr hk hl hps⟩

theorem carrier_allKeys {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars)
    (hps : Ext M ls b.params [] ps) {g : Nat} (_hg : g < b.ntypes) :
    carrier M ls b ps.reverse g = allKeys M b rec tr nuser fams MJf ls ps g := by
  cases h : auxAt tr nuser g with
  | none => rw [NWF.allKeys_none h]
  | some a =>
    obtain ⟨_, J, lv, Ds, r, m, hs⟩ := N.auxSpec_at h
    obtain ⟨j, hj, rfl, rfl, hr, hge, hk, -⟩ := hs.link
    have := N.fam_eq hl hps j (N.extAll.mono (by omega)) hj hr m (NWF.m_lt hs) _ hk
    rwa [Nat.add_sub_cancel' hge] at this

theorem carrier_slot {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars)
    (hps : Ext M ls b.params [] ps) {a : Aux} {J : Name} {lv : List VLevel} {Ds : List VExpr}
    {r : RBlock} {m d : Nat} (hs : Slot rec b.nparams tr b nuser fams a J lv Ds r m d) :
    carrier M ls b ps.reverse d = carrier (MJf r) (lv.map (VLevel.eval ls)) r.b
      (keyArgs (M₁ M b (carrierFn M b)) ls Ds ps.reverse) m := by
  rw [N.carrier_allKeys hl hps hs.hd, N.allKeys_aux hl hps hs]

/-- Two auxiliary types with level-equal keys have one carrier, the container's at the slot either is key-related
to, however the kernel grouped occurrences into auxiliary types (grouping invariance, G39). -/
theorem carrier_keyEq {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars)
    (hps : Ext M ls b.params [] ps) {g g' : Nat} {a a' : Aux} (ha : tr.aux[g]? = some a)
    (ha' : tr.aux[g']? = some a') (h : a.key.EqL a'.key) :
    carrier M ls b ps.reverse (nuser + g) = carrier M ls b ps.reverse (nuser + g') := by
  obtain ⟨j, hj, r, hr, σ, hσ, hk⟩ := N.famsOK.2 g (List.getElem?_eq_some_iff.mp ha).1
  have hk' := keyRel_of_key ha ha' h hk
  have hX : ExtUpTo M b rec fams MJf (j + 1) := N.extAll.mono (by omega)
  rw [N.fam_eq hl hps j hX hj hr σ hσ g hk, N.fam_eq hl hps j hX hj hr σ hσ g' hk',
    N.allKeys_slot hl hps hj hr hσ hk, N.allKeys_slot hl hps hj hr hσ hk']

end NWF

end Soulgem.Nested
