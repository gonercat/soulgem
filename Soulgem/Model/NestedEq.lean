import Soulgem.Model.NestedFrame
import ConLeche.SetModel.HoleClose

/-! # Nested blocks: the auxiliary carriers are the containers' carriers at the keys -/

namespace Soulgem.Nested
open ConLeche ConLeche.SetTheory ConLeche.SetTheory.Tower Lean4Lean Spec BlockSem BlockModel

universe u
variable {V : Type u} [SetTheory V]

namespace NWF
variable {M : CInterp V} {env env₁ envT : VEnv} {b : SBlock} {rec : List RBlock} {tr : Translated}
  {nuser : Nat} {fams : List Fam} {MJf : RBlock → CInterp V} {envJf envJ₁f : RBlock → VEnv}
  (N : NWF M env env₁ envT b rec tr nuser fams MJf envJf envJ₁f)
include N

/-- The carrier is at most `zTuple K` once the families below `K` have their arguments: the frames of those families
read `zTuple K`, which is `allKeys` only at the auxiliary types they cover (R1: replaces a global bound whose frames
needed every family's arguments). -/
theorem le_step {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars)
    (hps : Ext M ls b.params [] ps) {K : Nat} (hX : ExtUpTo M b rec fams MJf K) :
    TupleLe b.ntypes (Is M ls b ps.reverse) (carrier M ls b ps.reverse)
      (zTuple M b rec tr nuser fams MJf ls ps K) := by
  have S := N.S
  have hon : ∀ g, g < b.ntypes → (nuser ≤ g ∧ Covered tr rec (fams.take K) (g - nuser)) →
      FamLe (Is M ls b ps.reverse g) (carrier M ls b ps.reverse g)
        (zTuple M b rec tr nuser fams MJf ls ps K g) := by
    refine lfpTuple_le_on (closed S.hK (S.hSmall hl hps) (S.hBound hl hps)) (mono S.hK)
      (fun g => nuser ≤ g ∧ Covered tr rec (fams.take K) (g - nuser)) (N.zTuple_mem ls ps K)
      fun g hg hG => ?_
    have emix : ∀ Z : Nat → V, (∀ x, Z x = zTuple M b rec tr nuser fams MJf ls ps K x) →
        Φ M ls b ps.reverse Z g = Φ M ls b ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K) g :=
      fun Z h => by rw [funext h]
    rw [emix _ ?_]
    rotate_left
    · intro x
      split
      · rfl
      · rename_i hx; rw [zTuple_of_not hx]; rfl
    obtain ⟨hge, hcov⟩ := hG
    obtain ⟨j, hjt, r, hr, σ, hσ, hk⟩ := id hcov
    have hjK : j < K := by rw [List.length_take] at hjt; omega
    have hj : j < fams.length := by rw [List.length_take] at hjt; omega
    simp only [List.getElem_take] at hr hk
    obtain ⟨a, ha, hs⟩ := N.slotSpec hj hr hσ hk
    rw [Nat.add_sub_cancel' hge] at hs
    have F := N.frameK hX (List.mem_of_getElem? ha) hs hj hjK rfl rfl hr hk hl hps
    have hrm := hs.mem
    have hf := hs.link
    have SJ := (N.canon r hrm).setting
    have hm := NWF.m_lt hs
    have hkp := N.keyArgs_patchZ hs.dsfree ls ps K ps.reverse
    have hpsJ := F.hpsJ
    have hcar := carrier_mem (M := MJf r) (ls := fams[j].lv.map (VLevel.eval ls)) (b := r.b)
      (ρp := keyArgs (M₁ M b (patch M b ls ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K))) ls
          fams[j].Ds ps.reverse)
    have corr := F.ctor_corr (X := zTuple M b rec tr nuser fams MJf ls ps K)
      (Y := carrier (MJf r) (fams[j].lv.map (VLevel.eval ls)) r.b
        (keyArgs (M₁ M b (patch M b ls ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K))) ls
          fams[j].Ds ps.reverse))
      (N.zTuple_mem ls ps K) hcar (TupleLe.refl _ _ _)
      (fun m' g' hm' hg' => by
        have hc : Covered tr rec (fams.take K) (nuser + g' - nuser) := by
          rw [Nat.add_sub_cancel_left]; exact covered_of_fam hj hjK hr hm' hg'
        rw [zTuple_cov (Nat.le_add_right _ _) hc,
          N.allKeys_slotK hl hps (hX.mono (by omega)) hj hr hm' hg', hkp])
      (fun q _ k _ w _ _ => (N.S.field_scoped (P := fun _ => True) (fun _ _ => trivial) hs.hd
        (getElem!_mem' (by assumption)) (by assumption)).2.mono fun _ _ _ _ _ => rfl)
      (TupleLe.refl _ _ _) (fun _ _ _ _ _ _ _ _ _ => rfl)
    have hzg : zTuple M b rec tr nuser fams MJf ls ps K g = carrier (MJf r)
        (fams[j].lv.map (VLevel.eval ls)) r.b (keyArgs (M₁ M b (carrierFn M b)) ls fams[j].Ds ps.reverse) σ := by
      rw [zTuple_cov hge hcov]
      have := N.allKeys_slotK hl hps (hX.mono (by omega)) hj hr hσ hk
      rwa [Nat.add_sub_cancel' hge] at this
    intro i hi
    have hiJ : i ∈ˢ Is (MJf r) (fams[j].lv.map (VLevel.eval ls)) r.b
        (keyArgs (M₁ M b (patch M b ls ps.reverse (zTuple M b rec tr nuser fams MJf ls ps K))) ls
          fams[j].Ds ps.reverse) σ := by
      rw [← aux_Is N.S (N.canon r hrm) hs hm _ ls ps.reverse]; exact hi
    rw [app_Φ_congr (N.lev_aux hf ls) corr hi hiJ]
    have hfix := app_carrier SJ.hK (SJ.hSmall F.hlJ hpsJ) (SJ.hBound F.hlJ hpsJ) hm
      (by simpa using hiJ)
    simp only [List.reverse_reverse] at hfix
    rw [← app_Φ hiJ] at hfix
    rw [← hfix, hzg, ← hkp]
    exact Subset.refl _
  intro g hg
  by_cases hG : nuser ≤ g ∧ Covered tr rec (fams.take K) (g - nuser)
  · exact hon g hg hG
  · rw [zTuple_of_not hG]; exact FamLe.refl _ _

/-- `ge_step`'s bound: from the container's carrier, at slot `m'`, what every auxiliary type key-related to `m'` holds.
The kernel may give one slot several auxiliary types (`X1`), so no single one of ours stands for the slot. -/
noncomputable def keyMeet (M : CInterp V) (ls : List Nat) (b : SBlock) (ps : List V) (tr : Translated)
    (nuser : Nat) (F : Fam) (r : RBlock) (MJ : CInterp V) (ρJ : List V) : Nat → V :=
  sepTuple (lev (F.lv.map (VLevel.eval ls)) r.b) r.b.ntypes (Is MJ (F.lv.map (VLevel.eval ls)) r.b ρJ)
    (Φ MJ (F.lv.map (VLevel.eval ls)) r.b ρJ)
    fun m' i z => ∀ g, KeyRel tr F.lv F.Ds r g m' → z ∈ˢ app (carrier M ls b ps.reverse (nuser + g)) i

theorem ge_step {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars)
    (hps : Ext M ls b.params [] ps) {j : Nat} (hX : ExtUpTo M b rec fams MJf (j + 1))
    (hj : j < fams.length) {r : RBlock}
    (hr : rec[fams[j].ri]? = some r) {m g : Nat} (hm : m < r.b.ntypes)
    (hkm : KeyRel tr fams[j].lv fams[j].Ds r g m)
    (IH : ∀ g, Covered tr rec (fams.take j) g →
      carrier M ls b ps.reverse (nuser + g) = allKeys M b rec tr nuser fams MJf ls ps (nuser + g)) :
    FamLe (Is M ls b ps.reverse (nuser + g)) (allKeys M b rec tr nuser fams MJf ls ps (nuser + g))
      (carrier M ls b ps.reverse (nuser + g)) := by
  classical
  have S := N.S
  have hrm : r ∈ rec := List.mem_of_getElem? hr
  have cJ := N.canon r hrm
  have SJ := cJ.setting
  obtain ⟨r', hr', ⟨-, -, -, -, hslots⟩, -⟩ := N.famsOK.1 j hj
  rw [hr, Option.some.injEq] at hr'; subst hr'
  obtain ⟨_, -, hs₀⟩ := N.slotSpec hj hr hm hkm
  have hkp := N.keyArgs_patchZ hs₀.dsfree ls ps (j + 1) ps.reverse
  generalize hρJ : keyArgs (M₁ M b (carrierFn M b)) ls fams[j].Ds ps.reverse = ρJ at hkp
  generalize hlsJ : fams[j].lv.map (VLevel.eval ls) = lsJ
  have hlev : lev ls b = lev lsJ r.b := hlsJ ▸ N.lev_aux hs₀.link ls
  let Y := keyMeet M ls b ps tr nuser fams[j] r (MJf r) ρJ
  have hY : ∀ m', Y m' = sepTuple (lev lsJ r.b) r.b.ntypes (Is (MJf r) lsJ r.b ρJ)
      (Φ (MJf r) lsJ r.b ρJ) (fun m' i z => ∀ g, KeyRel tr fams[j].lv fams[j].Ds r g m' →
        z ∈ˢ app (carrier M ls b ps.reverse (nuser + g)) i) m' := fun m' => by
    simp only [Y, keyMeet, hlsJ]
  have hYmem : InTupleSpace (lev lsJ r.b) r.b.ntypes (Is (MJf r) lsJ r.b ρJ) Y :=
    fun m' hm' => by rw [hY]; exact sepTuple_mem _ _ _ _ _ m' hm'
  have hYle : TupleLe r.b.ntypes (Is (MJf r) lsJ r.b ρJ) Y (carrier (MJf r) lsJ r.b ρJ) :=
    fun m' hm' => by rw [hY]; exact sepTuple_le _ _ _ _ _ m' hm'
  have hYapp : ∀ m' i, i ∈ˢ Is (MJf r) lsJ r.b ρJ m' → ∀ z, z ∈ˢ app (Y m') i ↔
      z ∈ˢ app (carrier (MJf r) lsJ r.b ρJ m') i ∧ ∀ g, KeyRel tr fams[j].lv fams[j].Ds r g m' →
        z ∈ˢ app (carrier M ls b ps.reverse (nuser + g)) i := fun m' i hi z => by
    rw [hY]; unfold sepTuple; rw [app_graph hi, mem_sep]; rfl
  -- the container's carrier at a slot is every key-related auxiliary type's `allKeys`
  have hCJ : ∀ m' g', m' < r.b.ntypes → KeyRel tr fams[j].lv fams[j].Ds r g' m' →
      allKeys M b rec tr nuser fams MJf ls ps (nuser + g') = carrier (MJf r) lsJ r.b ρJ m' :=
    fun m' g' hm' hk => by rw [N.allKeys_slotK hl hps hX hj hr hm' hk, hlsJ, hρJ]
  have hIs : ∀ m' g', m' < r.b.ntypes → KeyRel tr fams[j].lv fams[j].Ds r g' m' →
      Is M ls b ps.reverse (nuser + g') = Is (MJf r) lsJ r.b ρJ m' := fun m' g' hm' hk => by
    obtain ⟨_, _, hsp⟩ := N.slotSpec hj hr hm' hk
    rw [← hlsJ, ← hρJ]; exact aux_Is S cJ hsp hm' _ ls ps.reverse
  -- `Y` reads only the key class of a slot
  have hYcongr : ∀ m₁ m₂ g', m₁ < r.b.ntypes → m₂ < r.b.ntypes →
      KeyRel tr fams[j].lv fams[j].Ds r g' m₁ → KeyRel tr fams[j].lv fams[j].Ds r g' m₂ →
      Y m₁ = Y m₂ := fun m₁ m₂ g' h1 h2 k1 k2 => by
    have eP : (∀ g, KeyRel tr fams[j].lv fams[j].Ds r g m₁ ↔ KeyRel tr fams[j].lv fams[j].Ds r g m₂) :=
      fun g => ⟨fun h => keyRel_move k1 h k2, fun h => keyRel_move k2 h k1⟩
    have eI := (hIs m₁ g' h1 k1).symm.trans (hIs m₂ g' h2 k2)
    have eC := (hCJ m₁ g' h1 k1).symm.trans (hCJ m₂ g' h2 k2)
    refine famSpace_ext (hYmem m₁ h1) (eI ▸ hYmem m₂ h2) fun i hi => SetTheory.ext fun z => ?_
    rw [hYapp m₁ i hi, hYapp m₂ i (eI ▸ hi), eC]
    exact and_congr_right fun _ => forall_congr' fun g => imp_congr_left (eP g)
  -- our tuple: `Y` at the auxiliary types key-related to a slot of `r`, the carrier elsewhere
  let X : Nat → V := fun s =>
    if h : nuser ≤ s ∧ ∃ m', m' < r.b.ntypes ∧ KeyRel tr fams[j].lv fams[j].Ds r (s - nuser) m'
    then Y h.2.choose else carrier M ls b ps.reverse s
  have hXrel : ∀ m' g', m' < r.b.ntypes → KeyRel tr fams[j].lv fams[j].Ds r g' m' →
      X (nuser + g') = Y m' := fun m' g' hm' hk => by
    have hc : nuser ≤ nuser + g' ∧ ∃ m', m' < r.b.ntypes ∧
        KeyRel tr fams[j].lv fams[j].Ds r (nuser + g' - nuser) m' :=
      ⟨Nat.le_add_right _ _, m', hm', by rw [Nat.add_sub_cancel_left]; exact hk⟩
    show (if h : _ then _ else _) = _
    rw [dite_eq_left hc]
    obtain ⟨h1, h2⟩ := hc.2.choose_spec
    generalize hc.2.choose = m₀ at h1 h2 ⊢
    rw [Nat.add_sub_cancel_left] at h2
    exact hYcongr _ _ g' h1 hm' h2 hk
  have hXcases : ∀ s, (∃ m' g', m' < r.b.ntypes ∧ KeyRel tr fams[j].lv fams[j].Ds r g' m' ∧
      s = nuser + g') ∨ X s = carrier M ls b ps.reverse s := fun s => by
    by_cases hc : nuser ≤ s ∧ ∃ m', m' < r.b.ntypes ∧ KeyRel tr fams[j].lv fams[j].Ds r (s - nuser) m'
    · obtain ⟨hge, m', hm', hk⟩ := hc
      exact Or.inl ⟨m', s - nuser, hm', hk, (Nat.add_sub_cancel' hge).symm⟩
    · exact Or.inr (by show (if h : _ then _ else _) = _; rw [dite_eq_right hc])
  have hXmem : InTupleSpace (lev ls b) b.ntypes (Is M ls b ps.reverse) X := fun s hs => by
    rcases hXcases s with ⟨m', g', hm', hk, rfl⟩ | e
    · rw [hXrel m' g' hm' hk, hIs m' g' hm' hk, hlev]; exact hYmem m' hm'
    · rw [e]; exact carrier_mem s hs
  have hXle : TupleLe b.ntypes (Is M ls b ps.reverse) X (carrier M ls b ps.reverse) := fun s _ => by
    rcases hXcases s with ⟨m', g', hm', hk, rfl⟩ | e
    · intro i hi z hz
      rw [hXrel m' g' hm' hk] at hz
      rw [hIs m' g' hm' hk] at hi
      exact ((hYapp m' i hi z).mp hz).2 g' hk
    · rw [e]; exact FamLe.refl _ _
  have hXe : ∀ s, (auxAt tr nuser s = none ∨ (nuser ≤ s ∧ Covered tr rec (fams.take j) (s - nuser))) →
      X s = allKeys M b rec tr nuser fams MJf ls ps s := fun s hs => by
    rcases hXcases s with ⟨m', g', hm', hk, rfl⟩ | e
    · rw [hXrel m' g' hm' hk, hCJ m' g' hm' hk]
      rcases hs with hn | ⟨-, hcov⟩
      · have hi := keyRel_lt hk
        unfold auxAt at hn
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi] at hn
        cases hn
      rw [Nat.add_sub_cancel_left] at hcov
      refine famSpace_ext (hYmem m' hm') (carrier_mem m' hm') fun i hi =>
        SetTheory.ext fun z => ?_
      rw [hYapp m' i hi]
      refine ⟨And.left, fun hz => ⟨hz, fun g'' hk'' => ?_⟩⟩
      rw [IH g'' (covered_move hk hk'' hcov), hCJ m' g'' hm' hk'']
      exact hz
    · rw [e]
      rcases hs with hn | ⟨hge, hcov⟩
      · exact (NWF.allKeys_none hn ls ps).symm
      · have := IH _ hcov; rwa [Nat.add_sub_cancel' hge] at this
  have hXz : ∀ s, (auxAt tr nuser s = none ∨ (nuser ≤ s ∧ Covered tr rec (fams.take j) (s - nuser))) →
      X s = zTuple M b rec tr nuser fams MJf ls ps (j + 1) s :=
    fun s h => (hXe s h).trans (zTuple_allKeys (Nat.le_succ j) h).symm
  have hXB : TupleLe b.ntypes (Is M ls b ps.reverse) X (zTuple M b rec tr nuser fams MJf ls ps (j + 1)) :=
    fun s hs => FamLe.trans (hXle s hs) (N.le_step hl hps hX s hs)
  have hearly : ∀ s, (auxAt tr nuser s).isSome → nuser ≤ s := fun s h => by
    unfold auxAt at h; split at h
    · simp at h
    · omega
  -- `Y` is closed under the container's functor
  have hclosed : TupleLe r.b.ntypes (Is (MJf r) lsJ r.b ρJ) (Φ (MJf r) lsJ r.b ρJ Y) Y := by
    intro m' hm' i hi z hz
    obtain ⟨g₀, hk₀⟩ := (hslots m' hm').1
    obtain ⟨a₀, ha₀, hs₀⟩ := N.slotSpec hj hr hm' hk₀
    have F₀ := N.frameK hX (List.mem_of_getElem? ha₀) hs₀ hj (Nat.lt_succ_self j) rfl rfl hr
      (by rw [Nat.add_sub_cancel_left]; exact hk₀) hl hps
    have hlJ : lsJ.length = r.b.uvars := hlsJ ▸ F₀.hlJ
    have hpsJ : Ext (MJf r) lsJ r.b.params [] ρJ.reverse := by
      have := F₀.hpsJ; rw [hkp, hlsJ] at this; exact this
    refine (hYapp m' i hi z).mpr ⟨?_, fun g' hk' => ?_⟩
    · have hz' := mono (w := lev lsJ r.b) SJ.hK Y _ hYmem carrier_mem hYle m' hm' i hi z hz
      have hfix := app_carrier SJ.hK (SJ.hSmall hlJ hpsJ) (SJ.hBound hlJ hpsJ) hm'
        (by simpa using hi)
      simp only [List.reverse_reverse] at hfix
      rw [hfix, ← app_Φ hi]
      exact hz'
    obtain ⟨a', ha', hsp⟩ := N.slotSpec hj hr hm' hk'
    have F' := N.frameK hX (List.mem_of_getElem? ha') hsp hj (Nat.lt_succ_self j) rfl rfl hr
      (by rw [Nat.add_sub_cancel_left]; exact hk') hl hps
    have hib : i ∈ˢ Is M ls b ps.reverse (nuser + g') := by rw [hIs m' g' hm' hk']; exact hi
    have corr := F'.ctor_corr (X := X) (Y := Y) hXmem (by rw [hkp, hlsJ]; exact hYmem)
      (by rw [hkp, hlsJ]; exact hYle) (fun m'' g'' hm'' hk'' => hXrel m'' g'' hm'' hk'')
      (fun q hq k hk w hw hearl => by
        refine constsIn_of_mentions_imp fun c hc s hs hn => hXz s ?_
        cases hax : auxAt tr nuser s with
        | none => exact Or.inl rfl
        | some a'' =>
          have hge := hearly s (by rw [hax]; rfl)
          unfold auxAt at hax
          rw [ite_eq_right (by omega)] at hax
          have hn'' := N.member_name hax (by omega : nuser + (s - nuser) < b.ntypes)
          rw [Nat.add_sub_cancel' hge] at hn''
          exact Or.inr ⟨hge, hearl (s - nuser) a'' hax (by rw [← hn'', hn]; exact hc)⟩)
      hXB
      (fun _ _ _ _ _ s _ _ hord => hXz s (by
        cases hax : auxAt tr nuser s with
        | none => exact Or.inl rfl
        | some _ =>
          have hge := hearly s (by rw [hax]; rfl)
          exact Or.inr ⟨hge, hord hge⟩))
    rw [hkp, hlsJ] at corr
    have e1 := app_Φ_congr (hlsJ ▸ N.lev_aux hsp.link ls) corr hib hi
    have hz' : z ∈ˢ app (Φ M ls b ps.reverse X (nuser + g')) i := by rw [e1]; exact hz
    have hz'' := mono (w := lev ls b) S.hK X _ hXmem carrier_mem hXle (nuser + g') hsp.hd i hib z hz'
    rw [app_carrier S.hK (S.hSmall hl hps) (S.hBound hl hps) hsp.hd hib, ← app_Φ hib]
    exact hz''
  have hle := lfpTuple_le (X := Y) ⟨hYmem, hclosed⟩
  intro i hi z hz
  rw [hCJ m g hm hkm] at hz
  have hiJ : i ∈ˢ Is (MJf r) lsJ r.b ρJ m := by rw [← hIs m g hm hkm]; exact hi
  exact ((hYapp m i hiJ z).mp (hle m hm i hiJ z hz)).2 g hkm

theorem fam_eq {ls : List Nat} {ps : List V} (hl : ls.length = b.uvars)
    (hps : Ext M ls b.params [] ps) (j : Nat) : ExtUpTo M b rec fams MJf (j + 1) → ∀ (hj : j < fams.length)
    {r : RBlock}, rec[fams[j].ri]? = some r → ∀ m < r.b.ntypes, ∀ g, KeyRel tr fams[j].lv fams[j].Ds r g m →
      carrier M ls b ps.reverse (nuser + g) = allKeys M b rec tr nuser fams MJf ls ps (nuser + g) := by
  induction j using Nat.strongRecOn with
  | ind j IH =>
    intro hX hj r hr m hm g hk
    have hIH : ∀ g, Covered tr rec (fams.take j) g → carrier M ls b ps.reverse (nuser + g) =
        allKeys M b rec tr nuser fams MJf ls ps (nuser + g) := by
      rintro g ⟨j', hj', r', hr', σ, hσ, hk'⟩
      have hj'j : j' < j := by simp at hj'; omega
      have hj'l : j' < fams.length := by omega
      simp only [List.getElem_take] at hr' hk'
      exact IH j' hj'j (hX.mono (by omega)) hj'l hr' σ hσ g hk'
    have hge := N.ge_step hl hps hX hj hr hm hk hIH
    obtain ⟨a, ha, hs⟩ := N.slotSpec hj hr hm hk
    have hle := N.le_step hl hps hX _ hs.hd
    have hc : Covered tr rec (fams.take (j + 1)) (nuser + g - nuser) := by
      rw [Nat.add_sub_cancel_left]; exact covered_of_fam hj (Nat.lt_succ_self j) hr hm hk
    rw [zTuple_cov (Nat.le_add_right _ _) hc] at hle
    exact famSpace_ext (carrier_mem _ hs.hd) (N.allKeys_mem ls ps _ hs.hd) fun t ht =>
      Subset.antisymm (hle t ht) (hge t ht)

end NWF

end Soulgem.Nested
