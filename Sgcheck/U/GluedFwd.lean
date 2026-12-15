import Sgcheck.U.GluedCtorRow
import Sgcheck.U.EtaFwd
import Soulgem.Model.BlockFit

/-! # Forward ι and M3

Facts about proposition-sorted fields and the forward direction of the ι rule for both recursor rows. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec Lean4Lean.VEnv.Infer

theorem inst_zero_of_isAlwaysZero {l : VLevel} (h : l.isAlwaysZero = true) (ls : List VLevel) :
    l.inst ls ≈ .zero := by
  refine VLevel.equiv_def.2 fun ls' => ?_
  rw [VLevel.eval_inst]
  exact VLevel.eval_of_isAlwaysZero h

section FieldProp
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- A field whose sort is always zero has a proposition as its type, at the entries of the block's
parameters-then-fields telescope, and its entry has no tokens. -/
theorem midTgt_field_prop {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {b : SBlock} {d q : Nat}
    (hF : CtorFacts E b d q) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {esM : List (VExpr × VExpr × List Tok)} {σM : Subst} {ρM : SEnv}
    (hM : TelRaw K O (midTgt b d q ls) .id ρnil esM σM ρM) {a : Nat} (ha : a < (iCtor b d q).fields.length)
    (hz : ((iCtor b d q).fields[a]!).sort.isAlwaysZero = true) :
    K.env.HasType K.U K.Γ (esM[b.nparams + a]!).1 (.sort .zero) ∧ (esM[b.nparams + a]!).2.2 = [] := by
  have hLwf := blockLs_wf (b := b) hls
  have hlen := midTgt_length (b := b) (d := d) (q := q) ls
  have hpl : ((midTgt b d q ls).take (b.nparams + a)).length = b.nparams + a := by
    simp only [List.length_take, hlen]; omega
  have hMu : TelRaw K O ((midTgt b d q ls).take (b.nparams + a) ++ (midTgt b d q ls).drop (b.nparams + a))
      .id ρnil esM σM ρM := by rw [List.take_append_drop]; exact hM
  obtain ⟨σ1, ρ1, hM1, hM2⟩ := TelRaw.split hMu
  rw [hpl] at hM1 hM2
  have hTT := (telTyped_of_get (telTyped_take hF.midOK (b.nparams + a))).instL hLwf
  rw [List.map_take] at hTT
  have hrefl : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
      (esM.take (b.nparams + a)) (esM.take (b.nparams + a)) :=
    forall₂_of_get rfl fun i _ _ => ⟨Or.inl rfl, fun _ hb => Down.self hb⟩
  have hfit := (TelRaw.fits2 henv hΓ₀ hE hv (Γ0 := []) hM1 hM1 hrefl trivial (TelTyped.isType hE hTT trivial)
    (fits_nil _ _ _) (fun _ _ h => Down.self h)).1
  have hctx := TelTyped.ctx hTT trivial
  have hFk := (hF.fields a ha).1.instL hLwf
  rw [← midTgt_take_fields (ls := ls) (Nat.le_of_lt ha)] at hFk
  have hwf := IsDefEq.sort_r hE hctx hFk
  have hz0 := inst_zero_of_isAlwaysZero hz (blockLs b ls)
  have hP0 : E.HasType K.U _ _ (.sort .zero) :=
    .defeqDF (.sortDF hwf trivial hz0) hFk
  have hdrop : (midTgt b d q ls).drop (b.nparams + a) =
      ((iCtor b d q).fields[a]!).ty.instL (blockLs b ls) :: (midTgt b d q ls).drop (b.nparams + a + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), midTgt_field ha (by omega)]
  rw [hdrop] at hM2
  generalize hq : esM.drop (b.nparams + a) = esd at hM2
  cases hM2 with
  | @cons _ _ _ _ _ _ t x es' ht hx hrest =>
    have h0 : esM[b.nparams + a]! = ((((iCtor b d q).fields[a]!).ty.instL (blockLs b ls)).subst σ1, t, x) := by
      have h1 : esM[b.nparams + a]? = some ((((iCtor b d q).fields[a]!).ty.instL (blockLs b ls)).subst σ1, t, x) := by
        rw [← Nat.add_zero (b.nparams + a), ← List.getElem?_drop, hq]; rfl
      obtain ⟨hlt, h2⟩ := List.getElem?_eq_some_iff.1 h1
      rw [getElem!_pos esM _ hlt, h2]
    rw [h0]
    refine ⟨?_, ?_⟩
    · have := subst_defeq henv hΓ₀ hfit (hP0.mono hv.le)
      exact this
    · cases x with
      | nil => rfl
      | cons τ _ =>
        exact absurd ((realAtL_iff _).1 hx τ (.head _))
          (not_real_prop henv hΓ₀ hE hv hctx hP0 hfit τ)

/-- The same at the ι telescope's entries: a field whose sort is always zero has a proposition as the type of
its entry, which has no tokens. -/
theorem iota_field_prop {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {b : SBlock} {d q : Nat}
    (hF : CtorFacts E b d q) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K O ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ') {a : Nat}
    (ha : a < (iCtor b d q).fields.length) (hz : ((iCtor b d q).fields[a]!).sort.isAlwaysZero = true) :
    K.env.HasType K.U K.Γ (es[b.pre + a]!).1 (.sort .zero) ∧ (es[b.pre + a]!).2.2 = [] := by
  have hnp := nparams_le_pre b
  have hesl : es.length = b.pre + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq htel, List.length_map, iotaTel_length]
  have hAt := telAt_midSrc htel (fun k hk => hF.pclosed hE hk) fun a ha => hF.fclosed hE ha
  have hS := telRaw_of_telAt hAt
  obtain ⟨esM, hM, hM2⟩ := TelRaw.convT henv hΓ₀ hE hv hS (hF.convMid hls) trivial (fits_nil _ _ _)
  have hlt : b.nparams + a < (es.take b.nparams ++ es.drop b.pre).length := by
    simp only [List.length_append, List.length_take, List.length_drop]; omega
  have hlt' : b.nparams + a < esM.length := by
    have := congrArg List.length hM2; simp only [List.length_map] at this; omega
  -- the selected entry is the ι telescope's entry
  have hsel : (es.take b.nparams ++ es.drop b.pre)[b.nparams + a]'hlt = es[b.pre + a]'(by omega) := by
    rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
    simp only [List.length_take]; congr 1; omega
  have hlenMs : (midSrc b d q ls).length = b.nparams + (iCtor b d q).fields.length := midSrc_length b d q ls
  obtain ⟨hD1, -, -⟩ := hAt.2 (b.nparams + a) hlt (by omega)
  have hAtM := telAt_of_telRaw hM
  obtain ⟨hD2, -, -⟩ := hAtM.2 (b.nparams + a) hlt' (by rw [midTgt_length]; omega)
  have hTM : (esM.take (b.nparams + a)).map (·.2) = ((es.take b.nparams ++ es.drop b.pre).take (b.nparams + a)).map (·.2) := by
    rw [List.map_take, List.map_take, hM2]
  obtain ⟨e1, -⟩ := ent_congr hTM .id ρnil
  have hfld := midTgt_field_prop henv hΓ₀ hE hv hF hls hM ha hz
  have hEq : (esM[b.nparams + a]!).1 = (es[b.pre + a]!).1 := by
    rw [getElem!_pos esM _ hlt', getElem!_pos es _ (by omega), hD2, ← hsel, hD1, midTgt_field ha (by rw [midTgt_length]; omega),
      midSrc_field ha (by omega), e1]
  have hEq2 : (esM[b.nparams + a]!).2 = (es[b.pre + a]!).2 := by
    have := List.getElem_of_eq hM2 (i := b.nparams + a) (by simpa using hlt')
    simp only [List.getElem_map] at this
    rw [getElem!_pos esM _ hlt', getElem!_pos es _ (by omega), this, hsel]
  refine ⟨hEq ▸ hfld.1, ?_⟩
  have := hfld.2
  rwa [hEq2] at this

end FieldProp

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' →
    ∀ i (h : i < l.length) (h' : i < l'.length), R (l[i]'h) (l'[i]'h')
  | _, _, .nil, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _, _, .cons r _, 0, _, _ => r
  | _, _, .cons _ hF, i + 1, h, h' => forall₂_getElem hF i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

open Soulgem.Spec in
theorem iIdx_var {b : SBlock} {d q a j : Nat} (ha : a < (iCtor b d q).fields.length)
    (h : (iCtor b d q).idx[j]? = some (Spec.var (b.nparams + (iCtor b d q).fields.length) (b.nparams + a))) :
    (iIdx b d q)[j]? = some (Spec.var (b.pre + (iCtor b d q).fields.length) (b.pre + a)) := by
  have e : (iIdx b d q) = (iCtor b d q).idx.map fun t => b.sh (Spec.place (b.nparams + (iCtor b d q).fields.length)
      (b.σ1 b.pre) (b.pre + (iCtor b d q).fields.length) t) := by
    simp only [iIdx, SBlock.rulePieces, iCtor]
  rw [e, List.getElem?_map, h]
  simp only [Option.map_some]
  congr 1
  simp only [Spec.var, Spec.place, Spec.remap, SBlock.sh]
  have := σ1_ge (b := b) (a := a)
  simp only [Nat.not_lt_zero, if_false, Nat.sub_zero, Nat.add_zero]
  have h2 : b.nparams + (iCtor b d q).fields.length - 1 -
      (b.nparams + (iCtor b d q).fields.length - 1 - (b.nparams + a)) = b.nparams + a := by omega
  rw [h2, this]; rfl

section IotaFwd
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

open Soulgem.Spec in
/-- The end of forward ι, common to both recursor rows: the row's arguments, related to the rule's, fit the
rule's telescope up to the level change the row allows, and soundness of the right side does the rest. -/
theorem iota_fwd_tail {b : SBlock} {d q : Nat} {envC : VEnv} (hC : envC.Ordered)
    (hvC : Valid K (rowO K P) envC) {res : VExpr}
    (hTr : TelTyped envC b.recUvars [] (iotaTel b d q) (iotaRhs b d q) res)
    {ls ls0 : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hls0 : ∀ l ∈ ls0, l.WF K.U)
    (e0 : List.Forall₂ (· ≈ ·) ls0 ls)
    {es es2 : List (VExpr × VExpr × List Tok)} {σ' σ'' : Subst} {ρ' ρ'' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (htel2 : TelRaw K (rowO K P) ((iotaTel b d q).map (VExpr.instL ls0)) .id ρnil es2 σ'' ρ'')
    (hrel : List.Forall₂ (RelP K) es2 es)
    (hy0 : Raw K (rowO K P) ((iotaRhs b d q).instL ls0) σ'' ρ'' y) :
    Obs K (rowO K P) ((iotaRhs b d q).instL ls) σ' ρ' y := by
  obtain ⟨es0, htel0, hsame⟩ := TelRaw.lvl henv hΓ₀ hC hvC (U' := b.recUvars) (res := res) hls hls0
    (Γ0 := []) (lvs_symm e0) htel trivial (TelTyped.isType hC hTr trivial) (fits_nil _ _ _)
  have hrel' := forall₂_transfer (S := RelP K) (fun x e e' he h => by unfold RelP at h ⊢; rw [he]; exact h)
    hrel hsame
  obtain ⟨hf, hρ2⟩ := TelRaw.fits2P henv hΓ₀ hC hvC (res := res.instL ls0) (Γ0 := []) htel0 htel2 hrel' trivial
    (TelTyped.isType hC (hTr.instL hls0) trivial) (fits_nil _ _ _) (fun _ _ h => h.elim)
  have hy1 := Raw_mono henv hΓ₀ _ σ'' ρ'' ρ' hρ2 y hy0
  have hctxC : OnCtx ((iotaTel b d q).reverse ++ []) (envC.IsType b.recUvars) := TelTyped.ctx hTr trivial
  have e := IsDefEq.instL_r hC hctxC hls0 hls e0 (TelTyped.body hTr)
  have s := sound henv hΓ₀ hvC (IsDefEq.strong hC (hctxC.instL hls0) e)
  rw [List.map_append, List.map_reverse] at s
  exact ((s σ'' σ' ρ' hf.swap).1 y).1 hy1

open Soulgem.Spec in
/-- Forward ι: a token of the left side at the rule's telescope arguments is one of the right side's. The
recursor's row matched some constructor (M0: the major's chain fixes it; M3: the member has one constructor, and
its fields are propositions or index variables tied to the index arguments), and the row's arguments then fit the
telescope's, up to the level change the row allows. -/
theorem iota_fwd (hP : P.Mono) {b : SBlock} {d q : Nat}
    (hnd : ((b.types[d]!).ctors.map (·.name)).Nodup) (hq : q < (b.types[d]!).ctors.length)
    (hidx : (iIdx b d q).length = (b.types[d]!).indices.length)
    (hCq : ∀ O ls, P O (iCtor b d q).name ls = ctorRow b d (iCtor b d q) ls)
    (hR : ∀ O ls, P O (b.recName d) ls = recRow K b d O ls) (hEta : b.EtaAt K)
    {envC : VEnv} (hC : envC.Ordered) (hvC : Valid K (rowO K P) envC) (hFc : CtorFacts envC b d q)
    {res : VExpr} (hTr : TelTyped envC b.recUvars [] (iotaTel b d q) (iotaRhs b d q) res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.recUvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hy : Raw K (rowO K P) ((iotaLb b d q).instL ls) σ' ρ' y) :
    Obs K (rowO K P) ((iotaRhs b d q).instL ls) σ' ρ' y := by
  have hesl : es.length = b.pre + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq htel, List.length_map, iotaTel_length]
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  -- the left side as a spine of the recursor
  have hlb : (iotaLb b d q).instL ls = appN (.const (b.recName d) ls)
      ((Spec.vars es.length 0 b.pre ++ (iIdx b d q).map (VExpr.instL ls)) ++ [(iIntro b d q).instL ls]) := by
    rw [appN_snoc, hesl]
    show VExpr.app (VExpr.instL ls (appN _ _)) _ = _
    rw [instL_appN, List.map_append, vars_instL]
    show VExpr.app (appN (.const _ (b.recLevels.map (VLevel.inst ls))) _) _ = _
    rw [show b.recLevels = VLevel.params b.recUvars from rfl, VLevel.inst_map_id hlen]
  rw [hlb] at hy
  obtain ⟨es', hf, hF⟩ := (raw_appN _ _ _).1 hy
  obtain ⟨⟨ls0, hls0, e0, hp⟩, -⟩ := (rowO_fix hP _ _ _).1 hf
  rw [hR] at hp
  -- the row arguments against the telescope's (shared by both rows)
  have e1 : ∀ L (h : L < es.length), (Spec.var es.length L).subst σ' = (es[L]'h).2.1 := fun L h => by
    rw [hσ]; exact var_entσ h _
  have e2 : ∀ L (h : L < es.length), Raw K (rowO K P) (Spec.var es.length L) σ' ρ' = (· ∈ (es[L]'h).2.2) :=
    fun L h => by rw [hρ]; exact var_entρ h _
  have esplit : es = (es.drop 0).take b.pre ++ (es.drop b.pre).take (iCtor b d q).fields.length := by
    have h1 : (es.drop b.pre).take (iCtor b d q).fields.length = es.drop b.pre :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [List.drop_zero, h1, List.take_append_drop]
  have hrelP : ∀ {esPre fE : List (VExpr × VExpr × List Tok)},
      List.Forall₂ (RelP K) esPre ((es.drop 0).take b.pre) →
      List.Forall₂ (RelP K) fE ((es.drop b.pre).take (iCtor b d q).fields.length) →
      List.Forall₂ (RelP K) (esPre ++ fE) es := fun h1 h2 => by
    have := forall₂_append_intro h1 h2
    rwa [← esplit] at this
  have hnp := nparams_le_pre b
  rcases hp with hp | hp3 | hp2
  · obtain ⟨esPre, esIdx, maj, q', fE, y0, σ'', ρ'', heq, hlP, hlI, hq', htel2, hent, hy0⟩ := hp
    obtain ⟨rfl, rfl⟩ := lamN_inj heq (by
      rw [forall₂_len hF]; simp [Spec.vars, hlP, hlI, hidx])
    obtain ⟨hF1, hFm⟩ := forall₂_append_split hF (by simp [Spec.vars, hlP, hlI, hidx])
    obtain ⟨hFpre, -⟩ := forall₂_append_split hF1 (by simp [Spec.vars, hlP])
    cases hFm with
    | cons hmaj _ =>
      -- the major's chain fixes the constructor and its fields
      obtain ⟨X, hX, hXe⟩ := Down.ent henv hΓ₀ hmaj.2 hent
      have hintro : (iIntro b d q).instL ls = appN (.const (iCtor b d q).name (b.blockLevels.map (VLevel.inst ls)))
          (Spec.vars es.length 0 b.nparams ++ Spec.vars es.length b.pre (iCtor b d q).fields.length) := by
        rw [iIntro_eq, instL_appN, List.map_append, vars_instL, vars_instL, hesl]; rfl
      have hmem : ∀ z ∈ X, ChainOf (fun e a => TmEq K e.1 e.2.1 (a.subst σ') ∧
          ∀ b ∈ e.2.2, Down K (Raw K (rowO K P) a σ' ρ') b)
          (fun z => ∃ L, z = .cnil (b.types[d]!).name (iCtor b d q).name L)
          (Spec.vars es.length b.pre (iCtor b d q).fields.length) z := by
        intro z hz
        have h := hX z hz
        rw [hintro] at h
        obtain ⟨es2, hf2, hF2⟩ := (raw_appN _ _ _).1 h
        obtain ⟨⟨L0, -, -, hp2⟩, -⟩ := (rowO_fix hP _ _ _).1 hf2
        rw [hCq] at hp2
        obtain ⟨esP, esF, heq2, hlP2, hlF2⟩ := hp2
        obtain ⟨rfl, rfl⟩ := lamN_inj heq2 (by rw [forall₂_len hF2]; simp [Spec.vars, hlP2, hlF2, SBlock.nparams])
        obtain ⟨-, hF2'⟩ := forall₂_append_split hF2 (by simp [Spec.vars, hlP2, SBlock.nparams])
        exact ⟨esF, _, rfl, ⟨L0, rfl⟩, hF2'⟩
      obtain ⟨⟨_, -, ⟨L', hz⟩⟩, hfields⟩ := ent_chain_inv henv hΓ₀ (fun e a h => h.2)
        (fun z ⟨L, hz⟩ D t x r h => by rw [hz] at h; exact nomatch h) fE _ X hmem hXe
      have hname : ((b.types[d]!).ctors[q']!).name = (iCtor b d q).name := by
        simp only [Tok.cnil.injEq] at hz; exact hz.2.1
      obtain rfl : q = q' := by
        refine (nodup_map_inj (·.name) hnd hq' hq ?_).symm
        rw [← getElem!_pos (b.types[d]!).ctors q' hq', ← getElem!_pos (b.types[d]!).ctors q hq]; exact hname
      have hS1 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
          esPre ((es.drop 0).take b.pre) :=
        forall₂_vars es b.pre 0 esPre (by omega) (fun x i h _ hr => by
          rw [e1 _ h] at hr; rw [e2 _ h] at hr; exact hr) hFpre
      have hS2 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
          fE ((es.drop b.pre).take (iCtor b d q).fields.length) :=
        forall₂_vars es (iCtor b d q).fields.length b.pre fE (by omega) (fun x i h _ hr => by
          obtain ⟨⟨e', ⟨hr1, -⟩, hTy, hTm⟩, hx⟩ := hr
          rw [e1 _ h] at hr1; dsimp only at hx; rw [e2 _ h] at hx
          exact ⟨hTm.trans (TmEq.conv hTy.symm hr1), hx⟩) hfields
      exact iota_fwd_tail henv hΓ₀ hC hvC hTr hls hls0 e0 htel htel2
        (hrelP (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS1)
          (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS2)) hy0
  · obtain ⟨esPre, esIdx, maj, q', fE, y0, σ'', ρ'', heq, hlP, hlI, hq', htel2, hlink, hy0⟩ := hp3
    obtain ⟨rfl, rfl⟩ := lamN_inj heq (by
      rw [forall₂_len hF]; simp [Spec.vars, hlP, hlI, hidx])
    obtain ⟨hF1, -⟩ := forall₂_append_split hF (by simp [Spec.vars, hlP, hlI, hidx])
    obtain ⟨hFpre, hFidx⟩ := forall₂_append_split hF1 (by simp [Spec.vars, hlP])
    obtain rfl : q = q' := by have := hlink.2.1; omega
    have hS1 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
        esPre ((es.drop 0).take b.pre) :=
      forall₂_vars es b.pre 0 esPre (by omega) (fun x i h _ hr => by
        rw [e1 _ h] at hr; rw [e2 _ h] at hr; exact hr) hFpre
    have hfl : fE.length = (iCtor b d q).fields.length := by
      have := TelRaw.length_eq htel2
      simp only [List.length_append, List.length_map, iotaTel_length, hlP] at this
      omega
    have hS2 : List.Forall₂ (RelP K) fE ((es.drop b.pre).take (iCtor b d q).fields.length) := by
      refine forall₂_of_get (by simp [hfl, hesl]) fun a h1 h2 => ?_
      have ha : a < (iCtor b d q).fields.length := hfl ▸ h1
      have hlt : b.pre + a < (esPre ++ fE).length := by simp [hlP, hfl]; omega
      have hget : ((es.drop b.pre).take (iCtor b d q).fields.length)[a]'h2 = es[b.pre + a]'(by omega) := by
        simp [List.getElem_take, List.getElem_drop]
      have hent : (esPre ++ fE)[b.pre + a]! = fE[a]'h1 := by
        rw [getElem!_pos (esPre ++ fE) _ hlt, List.getElem_append_right (by omega)]
        simp [hlP]
      rw [hget]
      rcases hlink.2.2 a ha with hz | ⟨j, hj, hjv, hterm, hty, htok⟩
      · obtain ⟨hPr, hnil⟩ := iota_field_prop henv hΓ₀ hC hvC hFc hls0 htel2 ha hz
        rw [hent] at hPr hnil
        exact ⟨.inr ⟨hPr, hnil⟩, fun b hb => by rw [hnil] at hb; cases hb⟩
      · have hj' := iIdx_var ha hjv
        obtain ⟨hjl, hjg⟩ := List.getElem?_eq_some_iff.1 hj'
        have hrj := forall₂_getElem hFidx j hj (by simpa using hjl)
        simp only [List.getElem_map] at hrj
        rw [hjg] at hrj
        have hlt2 : b.pre + a < es.length := by omega
        have hv : (Spec.var (b.pre + (iCtor b d q).fields.length) (b.pre + a)).instL ls =
            Spec.var es.length (b.pre + a) := by rw [hesl]; rfl
        rw [hv, e1 _ hlt2, e2 _ hlt2] at hrj
        obtain ⟨hr1, hr2⟩ := hrj
        rw [getElem!_pos fE a h1, getElem!_pos esIdx j hj] at hterm hty htok
        refine ⟨.inl ?_, fun t ht => ?_⟩
        · rw [hterm]; exact TmEq.conv hty.symm hr1
        · exact Down.down henv hΓ₀ (Down.mono (fun s hs => hr2 s hs) (htok t ht))
    exact iota_fwd_tail henv hΓ₀ hC hvC hTr hls hls0 e0 htel htel2
      (hrelP (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS1) hS2) hy0
  · obtain ⟨hd0, hηT, c, hc, esPre, esIdx, maj, fE, y0, σ'', ρ'', heq, hlP, hlI, htel2, hnil, hmajT, hmajC, hb, hy0⟩ := hp2
    obtain ⟨rfl, rfl⟩ := lamN_inj heq (by
      rw [forall₂_len hF]; simp [Spec.vars, hlP, hlI, hidx])
    subst hd0
    obtain ⟨t, ht, -, -, hcs, -⟩ := SBlock.etaCtor_facts hc
    obtain rfl : q = 0 := by
      have := hq; simp [ht, hcs] at this; omega
    obtain ⟨E, hleE, H, hctx⟩ := hEta c hc hηT
    have hlP' : esPre.length = b.nparams + 2 := by rw [hlP]; exact SBlock.pre_eta hc
    obtain ⟨hF1, hFm⟩ := forall₂_append_split hF (by simp [Spec.vars, hlP, hlI, hidx])
    obtain ⟨hFpre, -⟩ := forall₂_append_split hF1 (by simp [Spec.vars, hlP])
    have hS1 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
        esPre ((es.drop 0).take b.pre) :=
      forall₂_vars es b.pre 0 esPre (by omega) (fun x i h _ hr => by
        rw [e1 _ h] at hr; rw [e2 _ h] at hr; exact hr) hFpre
    obtain ⟨es0, htel0, hsame⟩ := TelRaw.lvl henv hΓ₀ hC hvC (U' := b.recUvars) (res := res) hls hls0
      (Γ0 := []) (lvs_symm e0) htel trivial (TelTyped.isType hC hTr trivial) (fits_nil _ _ _)
    have hKo := henv
    have hEF := H.facts
    have hcn : b.nparams ≤ esPre.length := by omega
    have hesl' : es.length = b.nparams + 2 + c.fields.length := SBlock.es_length_eta hEF hc htel
    have hP : ∀ i < b.nparams, TmEq K (esPre[i]!).1 (esPre[i]!).2.1 (es0[i]!).2.1 := by
      intro i hi
      have hr := forall₂_getElem hS1 i (by omega) (by simp; omega)
      have h0 := forall₂_getElem hsame i (by rw [forall₂_len hsame]; omega) (by omega)
      rw [getElem!_pos esPre i (by omega), getElem!_pos es0 i (by rw [forall₂_len hsame]; omega)]
      simp only [List.getElem_take, List.getElem_drop] at hr
      rw [h0]
      simpa using hr.1
    have hCe : iCtor b 0 0 = c := SBlock.iCtor_eta hEF
    have hmaj : TmEq K maj.1 maj.2.1 (b.mkA c ls es) := by
      cases hFm with
      | cons hmaj _ =>
        rw [SBlock.mkA_eq hEF hc ls hesl', ← hσ]; exact hmaj.1
    have hmj := SBlock.m2_major henv hΓ₀ hleE H hctx hls hls0 e0 htel2 htel htel0 hsame hlP' hP hmajT hmajC hmaj
    have hfields := SBlock.m2_row henv hΓ₀ hleE H hctx hls0 hlP' htel2 htel0 hP hmj hb
    have hfl : fE.length = c.fields.length := by
      have := TelRaw.length_eq htel2
      simp only [List.length_append, List.length_map, iotaTel_length, hlP, hCe] at this
      omega
    have hS2 : List.Forall₂ (RelP K) fE ((es.drop b.pre).take (iCtor b 0 0).fields.length) := by
      refine forall₂_of_get (by simp [hfl, hesl', hCe]; omega) fun a h1 h2 => ?_
      have ha : a < c.fields.length := hfl ▸ h1
      have hm := hfields a ha
      have hpre := SBlock.pre_eta hc
      have hlt : b.nparams + 2 + a < es.length := by omega
      have h0 := forall₂_getElem hsame (b.nparams + 2 + a) (by rw [forall₂_len hsame]; omega) hlt
      have hget : ((es.drop b.pre).take (iCtor b 0 0).fields.length)[a]'h2 = es[b.nparams + 2 + a]'hlt := by
        simp [List.getElem_take, List.getElem_drop, hpre]
      rw [hget]
      rw [getElem!_pos es0 _ (by rw [forall₂_len hsame]; omega), h0, getElem!_pos fE a h1] at hm
      refine ⟨.inl hm, fun t ht => ?_⟩
      rw [hnil _ (List.getElem_mem h1)] at ht; cases ht
    exact iota_fwd_tail henv hΓ₀ hC hvC hTr hls hls0 e0 htel htel2
      (hrelP (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS1) hS2) hy0

end IotaFwd

end Glued
end VEnv
end Lean4Lean
