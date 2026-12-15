import Sgcheck.U.GluedType

/-! # A constructor's chain is in the oracle (backward ι)

At entries of a constructor's own telescope that also fit the block's parameters-then-fields telescope,
the constructor observes the chain of its field entries. The row passes `rowStep`'s filter through
`real_mkChain`: `ChainOK` takes the type former's `ind` token (`typeRow_ind`) and each field's realizability
takes the type former's `fty` token (`typeRow_fty`), whose own filter is the field type's soundness at its
prefix. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec

theorem ownLevels_inst {L : List VLevel} {n : Nat} (h : L.length = n) :
    (ownLevels n).map (VLevel.inst L) = L := by
  subst h
  refine List.ext_getElem (by simp [ownLevels]) fun i h1 h2 => ?_
  simp [ownLevels, VLevel.inst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem forall₂_map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ} {g : β → δ}
    (H : ∀ a b, R a b → S (f a) (g b)) : ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
    List.Forall₂ S (l1.map f) (l2.map g)
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (H _ _ h) (forall₂_map H t)

theorem telTyped_take {E : VEnv} {U : Nat} {Γ tel : List VExpr}
    (H : ∀ i (hi : i < tel.length), E.IsType U ((tel.take i).reverse ++ Γ) tel[i]) (p : Nat) :
    ∀ i (hi : i < (tel.take p).length), E.IsType U (((tel.take p).take i).reverse ++ Γ) (tel.take p)[i] := by
  intro i hi
  have hi' : i < tel.length := by simp at hi; omega
  have hip : i < p := by simp at hi; omega
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hip), List.getElem_take]
  exact H i hi'

section CtorRow
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Member `d`'s type former at `ls` observes, at any entries of its telescope, the type of a constructor's
field after a chain prefix, at each observation of that field type realizable at a universe. -/
theorem typeRow_fty (hP : P.Mono) {b : SBlock} {d : Nat}
    (hT : ∀ O ls, P O (b.types[d]!).name ls = typeRow K b d O ls)
    (hc : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    {E : VEnv} (hE : E.Ordered) (hv : Valid K (rowO K P) E)
    (htys : DefEqTy E b.uvars [] (b.types[d]!).type
      (Spec.forallTel (b.params ++ (b.types[d]!).indices) (.sort b.level)))
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = b.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K (rowO K P) ((b.params ++ (b.types[d]!).indices).map (VExpr.instL ls)) .id ρnil
      es σ' ρ')
    {c : SCtor} (hcm : c ∈ (b.types[d]!).ctors) {k : Nat} (hk : k < c.fields.length)
    {fE : List (VExpr × VExpr × List Tok)} (hfE : fE.length = k) {σf : Subst} {ρf : SEnv}
    (hσf : entσ .id (es.take b.nparams ++ fE) = σf) (hρf : entρ ρnil (es.take b.nparams ++ fE) = ρf)
    {y : Tok} (hy : Down K (Raw K (rowO K P) ((c.fields[k]!).ty.instL ls) σf ρf) y)
    (hreal : ∃ u, RealAt K (Univ u) (((c.fields[k]!).ty.instL ls).subst σf) (.sort u) y) :
    rowO K P (b.types[d]!).name ls
      (lamN es (.fty (mkChain fE (.cnil (b.types[d]!).name c.name ls))
        (((c.fields[k]!).ty.instL ls).subst σf) y)) := by
  have hesl : es.length = b.nparams + (b.types[d]!).indices.length := by
    rw [TelRaw.length_eq htel]; simp [SBlock.nparams]
  rw [rowO_fix hP]
  refine ⟨⟨ls, hls, lvs_refl ls, ?_⟩, _, hc, ?_⟩
  · rw [hT]
    subst hσf hρf
    refine ⟨es.take b.nparams, es.drop b.nparams, _, by rw [List.take_append_drop],
      by simp [hesl], by simp [hesl], ⟨σ', ρ', by rw [List.take_append_drop]; exact htel⟩,
      .inr ⟨c, hcm, k, hk, fE, y, hfE, rfl, hy⟩⟩
  · obtain ⟨u, h⟩ := htys
    have h' := (h.instL hls).symm
    rw [spec_forallTel_eq, instL_forallTel] at h'
    refine real_lamN_closed henv hΓ₀ hE hv h' (.constDF hc hls hls hlen (lvs_refl ls)) htel ?_
    show (∃ l, _) ∧ ∃ l', _
    exact ⟨⟨_, (obs_sort ..).2 ⟨_, rfl, lv_refl⟩⟩, hreal⟩

/-- Constructor `q` of member `d` at the block levels of `ls` observes the chain of its field entries, at
entries of its own telescope that also fit the block's parameters-then-fields telescope. -/
theorem ctorRow_chain (hP : P.Mono) {b : SBlock} {d q : Nat}
    (hT : ∀ O ls, P O (b.types[d]!).name ls = typeRow K b d O ls)
    (hC : ∀ O ls, P O (iCtor b d q).name ls = ctorRow b d (iCtor b d q) ls)
    (hcT : K.env.constants (b.types[d]!).name = some ⟨b.uvars, (b.types[d]!).type⟩)
    (hcC : K.env.constants (iCtor b d q).name = some ⟨b.uvars, (iCtor b d q).type⟩)
    {E : VEnv} (hE : E.Ordered) (hv : Valid K (rowO K P) E) (hF : CtorFacts E b d q)
    (hidx : (iCtor b d q).idx.length = (b.types[d]!).indices.length)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    (hl : ¬b.level.inst (blockLs b ls) ≈ .zero)
    {esM esC : List (VExpr × VExpr × List Tok)} {σM : Subst} {ρM : SEnv}
    (hM : TelRaw K (rowO K P) (midTgt b d q ls) .id ρnil esM σM ρM)
    (hCt : TelRaw K (rowO K P) (ctorTel b d q ls) .id ρnil esC σM ρM)
    (h2 : esC.map (·.2) = esM.map (·.2))
    (hη : K.etaT (b.types[d]!).name → ∃ f ∈ esC.drop b.nparams, f.2.2 ≠ [])
    (hηI : K.etaT (b.types[d]!).name → (b.types[d]!).indices = []) :
    rowO K P (iCtor b d q).name (blockLs b ls)
      (lamN esC (mkChain (esC.drop b.nparams)
        (.cnil (b.types[d]!).name (iCtor b d q).name (blockLs b ls)))) := by
  have hLwf := blockLs_wf (b := b) hls
  have hLlen : (blockLs b ls).length = b.uvars := by simp [blockLs, SBlock.blockLevels]
  have hCl : esC.length = b.nparams + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq hCt]; simp [ctorTel, hF.plen]
  have hMl : esM.length = b.nparams + (iCtor b d q).fields.length := by
    rw [TelRaw.length_eq hM]; simp [midTgt, SBlock.nparams]
  obtain ⟨hσC, hρC⟩ := TelRaw.ent hCt
  obtain ⟨esT, σT, ρT, hTt, hTa, hTtake⟩ := tyTel_of_mid henv hΓ₀ hE hv hF hidx hLwf hM
  have hind := typeRow_ind henv hΓ₀ hP hT hcT hE hv hF.types hLwf hLlen hTt
  -- the constructor's type, as a Π-telescope
  have e : (iCtor b d q).type.instL (blockLs b ls) = Soulgem.forallTel (ctorTel b d q ls)
      ((b.indApp d (b.nparams + (iCtor b d q).fields.length) (iCtor b d q).idx).instL (blockLs b ls)) := by
    rw [hF.shape, ← BlockModel.forallTel_append, spec_forallTel_eq, instL_forallTel, ctorTel]
  have hres : (b.indApp d (b.nparams + (iCtor b d q).fields.length) (iCtor b d q).idx).instL (blockLs b ls) =
      appN (.const (b.types[d]!).name (blockLs b ls))
        ((Spec.vars (b.nparams + (iCtor b d q).fields.length) 0 b.nparams ++ (iCtor b d q).idx).map
          (VExpr.instL (blockLs b ls))) := by
    unfold SBlock.indApp
    rw [spec_appN_eq, instL_appN]
    simp only [VExpr.instL, ownLevels_inst hLlen]
  -- the chain's arguments are the constructor telescope's terms
  have hpa : piArity (iCtor b d q).type = b.nparams + (iCtor b d q).fields.length := by
    rw [hF.shape, spec_forallTel_eq, spec_forallTel_eq, piArity_forallTel, piArity_forallTel, hF.plen]
    unfold SBlock.indApp
    rw [spec_appN_eq, piArity_appN _ _ rfl]
    simp
  have hCM : (esC.take b.nparams).map (·.2.1) = (esT.take b.nparams).map (·.2.1) := by
    rw [hTtake]
    have := congrArg (fun l => (l.take b.nparams).map Prod.fst) h2
    simpa [List.map_take, List.map_map, Function.comp_def] using this
  have hca : chainArgs ⟨b.uvars, (iCtor b d q).type⟩ (esT.map fun e => (e.1, e.2.1)) (esC.drop b.nparams) =
      entArgs esC := by
    have h3 : ((esT.map fun e => (e.1, e.2.1)).take b.nparams).map Prod.snd =
        (esC.take b.nparams).map (·.2.1) := by
      rw [hCM]; simp [Function.comp_def]
    unfold chainArgs entArgs
    rw [hpa, List.length_drop, hCl, show b.nparams + (iCtor b d q).fields.length -
      (b.nparams + (iCtor b d q).fields.length - b.nparams) = b.nparams by omega, h3, ← List.map_append,
      List.take_append_drop]
  have hm : K.env.HasType K.U K.Γ (.const (iCtor b d q).name (blockLs b ls))
      (Soulgem.forallTel (ctorTel b d q ls)
        ((b.indApp d (b.nparams + (iCtor b d q).fields.length) (iCtor b d q).idx).instL (blockLs b ls))) := by
    rw [← e]; exact .constDF hcC hLwf hLwf hLlen (lvs_refl _)
  rw [rowO_fix hP]
  refine ⟨⟨blockLs b ls, hLwf, lvs_refl _, ?_⟩, _, hcC, ?_⟩
  · rw [hC]
    exact ⟨esC.take b.nparams, esC.drop b.nparams, by rw [List.take_append_drop], by simp [hCl],
      by simp [hCl]⟩
  have hTM : (esC.take b.nparams).map (·.2) = (esM.take b.nparams).map (·.2) := by
    rw [List.map_take, List.map_take, h2]
  dsimp only
  obtain ⟨u, hu⟩ := hF.typed
  have hT0 := hu.instL hLwf
  rw [e] at hT0
  rw [hres] at e hm hT0
  rw [e]
  generalize hA : (Spec.vars (b.nparams + (iCtor b d q).fields.length) 0 b.nparams ++ (iCtor b d q).idx).map
    (VExpr.instL (blockLs b ls)) = A at e hm hT0 hTa ⊢
  refine real_lamN_closed henv hΓ₀ hE hv hT0 hm hCt ?_
  refine real_mkChain ?_ ?_
  · unfold ChainOK
    refine ⟨b.level.inst (blockLs b ls), esT.map (fun e => (e.1, e.2.1)), ⟨b.uvars, (iCtor b d q).type⟩,
      (appN (.const (b.types[d]!).name (blockLs b ls)) A).subst σM, A.map (VExpr.subst · σM), hl, ?_, hcC,
      ?_, ?_, ?_, ?_, fun h => ⟨hη h, ?_⟩, ?_⟩
    · exact Down.self ((raw_appN _ _ _).2 ⟨esT, hind, forall₂_imp (fun _ _ h => ⟨Or.inl h.1, h.2⟩) hTa⟩)
    · show piInst ((iCtor b d q).type.instL (blockLs b ls)) .id _ = _
      rw [hca, e, hσC]
      exact piInst_forallTel _ _ _ _ (TelRaw.length_eq hCt)
    · rw [subst_appN, spine_appN]; rfl
    · exact forall₂_map (f := fun e => (e.1, e.2.1)) (g := (VExpr.subst · σM))
        (S := fun a r => TmEq K a.1 a.2 r) (fun _ _ h => Or.inl h.1) hTa
    · show K.env.IsDefEq K.U K.Γ _ (appN (.const (iCtor b d q).name (blockLs b ls))
        (chainArgs ⟨b.uvars, (iCtor b d q).type⟩ _ _)) _
      rw [hca]
      exact hasType_appN_tel hCt (by rw [subst_id]; exact hm)
    · -- an η type's chain has exactly the constructor's fields
      have hi0 := hηI ‹_›
      have hTl : esT.length = b.nparams := by
        rw [TelRaw.length_eq hTt, List.length_map, tyTel, List.length_append, hi0]; rfl
      show (esC.drop b.nparams).length + (esT.map fun e => (e.1, e.2.1)).length ≤ piArity (iCtor b d q).type
      rw [hpa, List.length_drop, hCl, List.length_map]
      omega
    · -- each field's stated type is the constructor's field type at the earlier entries
      intro k hk
      have hk' : k < (iCtor b d q).fields.length := by simp at hk; omega
      have hp : b.nparams + k < esC.length := by omega
      have hq : b.nparams + k < (ctorTel b d q ls).length := by rw [← TelRaw.length_eq hCt]; exact hp
      obtain ⟨hD, hDt, -⟩ := (telAt_of_telRaw hCt).2 (b.nparams + k) hp hq
      have h3 : ((esT.map fun e => (e.1, e.2.1)).take b.nparams).map Prod.snd =
          (esC.take b.nparams).map (·.2.1) := by rw [hCM]; simp [Function.comp_def]
      have hargs : ((esT.map fun e => (e.1, e.2.1)).take (piArity (iCtor b d q).type -
          (esC.drop b.nparams).length)).map Prod.snd ++ ((esC.drop b.nparams).take k).map (·.2.1) =
          entArgs (esC.take (b.nparams + k)) := by
        rw [hpa, List.length_drop, hCl, show b.nparams + (iCtor b d q).fields.length -
          (b.nparams + (iCtor b d q).fields.length - b.nparams) = b.nparams by omega, h3,
          ← List.map_append, ← List.take_add]
        rfl
      have hp2 := piInst_forallTel_append ((ctorTel b d q ls).take (b.nparams + k))
        ((ctorTel b d q ls).drop (b.nparams + k)) (appN (.const (b.types[d]!).name (blockLs b ls)) A) .id
        (esC.take (b.nparams + k))
        (by simp [hCl]; omega)
      rw [List.take_append_drop, List.drop_eq_getElem_cons hq] at hp2
      refine ⟨by rw [List.getElem_drop, hD]; exact hDt, (esC.drop b.nparams)[k].1, ?B, ?hpi, .inl rfl⟩
      show piInst ((iCtor b d q).type.instL (blockLs b ls)) .id _ = _
      rw [hargs, e, List.getElem_drop, hD]
      exact hp2
  · intro k hk
    have hk' : k < (iCtor b d q).fields.length := by simp [hCl] at hk; omega
    have hp : b.nparams + k < esC.length := by omega
    have hq : b.nparams + k < (ctorTel b d q ls).length := by rw [← TelRaw.length_eq hCt]; exact hp
    obtain ⟨hD, -, hx⟩ := (telAt_of_telRaw hCt).2 (b.nparams + k) hp hq
    have hct : (ctorTel b d q ls)[b.nparams + k] = ((iCtor b d q).fields[k]!).ty.instL (blockLs b ls) := by
      simp only [ctorTel, List.getElem_map]
      rw [List.getElem_append_right (by rw [hF.plen]; omega), List.getElem_map, getElem!_pos _ k hk']
      simp [hF.plen]
    have eget : (esC.drop b.nparams)[k]'hk = esC[b.nparams + k] := List.getElem_drop ..
    rw [eget]
    rw [hct] at hD hx
    rw [hD]
    -- the field type's soundness at its prefix
    have hMu : TelRaw K (rowO K P) ((midTgt b d q ls).take (b.nparams + k) ++
        (midTgt b d q ls).drop (b.nparams + k)) .id ρnil esM σM ρM := by
      rw [List.take_append_drop]; exact hM
    obtain ⟨σ1, ρ1, hM1, -⟩ := TelRaw.split hMu
    have hpl : ((midTgt b d q ls).take (b.nparams + k)).length = b.nparams + k := by
      simp [midTgt, SBlock.nparams]; omega
    rw [hpl] at hM1
    obtain ⟨hσ1, hρ1⟩ := TelRaw.ent hM1
    have hTT := (telTyped_of_get (telTyped_take hF.midOK (b.nparams + k))).instL hLwf
    rw [List.map_take] at hTT
    have hrefl : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
        (esM.take (b.nparams + k)) (esM.take (b.nparams + k)) :=
      forall₂_of_get rfl fun i _ _ => ⟨Or.inl rfl, fun _ hb => Down.self hb⟩
    have hfit := (TelRaw.fits2 henv hΓ₀ hE hv (Γ0 := []) hM1 hM1 hrefl trivial (TelTyped.isType hE hTT trivial)
      (fits_nil _ _ _) (fun _ _ h => Down.self h)).1
    have hctx := TelTyped.ctx hTT trivial
    have hFk := (hF.fields k hk').1.instL hLwf
    rw [← midTgt_take_fields (ls := ls) (Nat.le_of_lt hk')] at hFk
    have s := sound henv hΓ₀ hv (IsDefEq.strong hE hctx hFk)
    have hTM2 : (esM.take (b.nparams + k)).map (·.2) = (esC.take (b.nparams + k)).map (·.2) := by
      rw [List.map_take, List.map_take, h2]
    obtain ⟨e1, e2'⟩ := ent_congr hTM2 .id ρnil
    rw [hσ1, e1, hρ1, e2'] at hfit
    have hreal := s.tyReal hfit
    have hent := ent_congr (es := esT.take b.nparams ++ (esC.drop b.nparams).take k)
      (es' := esC.take (b.nparams + k)) (by
        rw [List.take_add, List.map_append, List.map_append, hTtake, hTM]) .id ρnil
    refine RealAtL.mono (fun y hy => ?_) _ hx
    refine Down.self ((raw_appN _ _ _).2 ⟨esT, ?_, forall₂_imp (fun _ _ h => ⟨Or.inl h.1, h.2⟩) hTa⟩)
    exact typeRow_fty henv hΓ₀ hP hT hcT hE hv hF.types hLwf hLlen hTt (iCtor_mem hF.hq) hk'
      (by simp; omega) hent.1 hent.2 hy (hreal y hy)

end CtorRow

open Soulgem.Spec Soulgem.Nested Soulgem.BlockModel in
/-- The stage at which `b`'s ι rules are typed: `E` holds the block's types, constructors and recursors as
`b.add` declares them (`add_spec`'s first three steps), over a prefix `env₀` the block is well-formed at. -/
def BlockAt (b : SBlock) (E : VEnv) : Prop :=
  ∃ env₀ envT env₂ env₃, b.WF env₀ ∧ b.withTypes env₀ = some envT ∧ addFold envT (ctorConsts b) = some env₂ ∧
    addFold env₂ (recConsts b) = some env₃ ∧ env₃ ≤ E


end Glued
end VEnv
end Lean4Lean

