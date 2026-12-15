import Sgcheck.U.EtaCanon

/-! # Structure η: substitutions of the declared fields' context along a chain (layer 6, part 6)

`paramsSE`: the rule's parameter entries (a `TelRaw` over the block's parameter binders) are a substitution of the
parameters' context. `fieldsSE`: extended by field terms typed at the constructor's field types at the earlier terms,
a substitution of the declared fields' context. -/


open Lean4Lean Lean4Lean.VEnv in
theorem seTrans {env : VEnv} {U : Nat} (hE : env.Ordered) {Γ₀ : List VExpr} (h0 : OnCtx Γ₀ (env.IsType U))
    {σa σb σc : VExpr.Subst} {Γ : List VExpr} (W1 : Ctx.SubstEq env U Γ₀ σa σb Γ)
    (W2 : Ctx.SubstEq env U Γ₀ σb σc Γ) : Ctx.SubstEq env U Γ₀ σa σc Γ := by
  induction W1 generalizing σc with
  | nil => exact .nil
  | @cons σ σ' Γ A u hW hA hh ih =>
    cases W2 with
    | cons hW2 hA2 hh2 =>
      refine .cons (ih hW2) hA ?_
      have hAeq := hA.substDF hE hW.left.wf h0 hW
      exact hh.trans (.defeqDF hAeq.symm hh2)

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor} {K : Base} {E : VEnv}

theorem paramsSE (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase E b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) {O : Oracle}
    {es : List (VExpr × VExpr × List Tok)} {σ' : VExpr.Subst} {ρ' : SEnv}
    (htel : TelRaw K O (b.params.map (VExpr.instL ls)) .id ρnil es σ' ρ') :
    ∀ i ≤ b.nparams, Ctx.SubstEq K.env K.U K.Γ (entσ .id (es.take i)) (entσ .id (es.take i))
      ((b.params.take i).reverse.map (VExpr.instL ls)) := by
  have hlen : es.length = b.nparams := by rw [TelRaw.length_eq htel]; simp [nparams]
  intro i
  induction i with
  | zero => intro _; simp only [List.take_zero, List.reverse_nil, List.map_nil]; exact .nil
  | succ i ih =>
    intro hi
    have hW := ih (by omega)
    have hil : i < b.params.length := by simp [nparams] at hi; omega
    have hies : i < es.length := by omega
    have hP := H.hP i (by omega)
    have e : (b.params.take (i + 1)).reverse = b.params[i]! :: (b.params.take i).reverse := by
      rw [List.take_succ, List.getElem?_eq_getElem hil, getElem!_pos b.params i hil]; simp
    rw [e, List.map_cons, entσ_take_succ es hies]
    obtain ⟨u, hu⟩ := hP.1
    refine .cons (u := u.inst ls) hW (((hu.instL hls).mono hle)) ?_
    have htyp := TelRaw.entry_typed htel i hies
    have hty := TelRaw.entry_type htel i hies (by simp [TelRaw.length_eq htel]; omega)
    rw [hty] at htyp
    simp only [List.getElem_map, getElem!_pos b.params i hil] at htyp ⊢
    exact htyp

theorem fieldsSE (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase E b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) {σa σb : VExpr.Subst}
    (W0 : Ctx.SubstEq K.env K.U K.Γ σa σb (b.params.reverse.map (VExpr.instL ls))) (ts : List VExpr)
    (hts : ∀ k (hk : k < ts.length),
      Ctx.SubstEq K.env K.U K.Γ (tσ σa (ts.take k)) (tσ σb (ts.take k)) ((b.fieldCtx c k).map (VExpr.instL ls)) →
      K.env.HasType K.U K.Γ ts[k] (((c.fields[k]!).ty.instL ls).subst (tσ σa (ts.take k))))
    (ha : ts.length ≤ c.fields.length) :
    Ctx.SubstEq K.env K.U K.Γ (tσ σa ts) (tσ σb ts) ((b.fieldCtx c ts.length).map (VExpr.instL ls)) := by
  suffices h : ∀ a (ts : List VExpr), ts.length = a → (∀ k (hk : k < ts.length),
      Ctx.SubstEq K.env K.U K.Γ (tσ σa (ts.take k)) (tσ σb (ts.take k)) ((b.fieldCtx c k).map (VExpr.instL ls)) →
      K.env.HasType K.U K.Γ ts[k] (((c.fields[k]!).ty.instL ls).subst (tσ σa (ts.take k)))) → a ≤ c.fields.length →
      Ctx.SubstEq K.env K.U K.Γ (tσ σa ts) (tσ σb ts) ((b.fieldCtx c a).map (VExpr.instL ls)) from
    h _ ts rfl hts ha
  intro a
  induction a with
  | zero =>
    intro ts hl _ _
    obtain rfl : ts = [] := List.length_eq_zero_iff.1 hl
    simpa [fieldCtx, tσ] using W0
  | succ a ih =>
    intro ts hl hts ha
    have hnf : a < c.fields.length := by omega
    have hW := ih (ts.take a) (by simp; omega) (fun k hk hWk => by
      have hk' : k < a := by simpa [hl] using hk
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hk')] at hWk
      have := hts k (by omega) hWk
      simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hk')] using this) (by omega)
    have hsplit : ts = ts.take a ++ [ts[a]'(by omega)] := by
      have := List.take_succ (l := ts) (i := a)
      rw [List.getElem?_eq_getElem (by omega), Option.toList_some, show a + 1 = ts.length by omega,
        List.take_length] at this
      exact this
    rw [fieldCtx_succ b c hnf, List.map_cons]
    have e1 : ∀ σ0 : VExpr.Subst, tσ σ0 ts = (tσ σ0 (ts.take a)).cons (ts[a]'(by omega)) := fun σ0 =>
      (congrArg (tσ σ0) hsplit).trans (by unfold tσ; rw [List.foldl_append]; rfl)
    rw [e1 σa, e1 σb]
    refine .cons (u := ((c.fields[a]!).sort).inst ls) hW (((H.hFt a hnf).1.instL hls).mono hle) ?_
    exact hts a (by omega) hW

/-- The type former row's parameter entries are convertible, one by one, to the rule's. -/
theorem paramsRel (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase E b c) {ls0 : List VLevel} (hwf0 : ∀ l ∈ ls0, l.WF K.U) {O : Oracle}
    {es0 : List (VExpr × VExpr × List Tok)} {σ0 : VExpr.Subst} {ρ0 : SEnv}
    (hT0 : TelRaw K O ((b.params ++ (b.types[0]!).indices).map (VExpr.instL ls0)) .id ρnil es0 σ0 ρ0)
    {esP : List (VExpr × VExpr × List Tok)}
    (hrel : List.Forall₂ (fun e a => TmEq K e.1 e.2.1 (a.subst (entσ .id esP)) ∧ ∀ t ∈ e.2.2, Down K (Raw K O a (entσ .id esP) (entρ ρnil esP)) t)
      es0 (Spec.vars esP.length 0 b.nparams))
    (hesP : esP.length = b.nparams) :
    ∀ i ≤ b.nparams, Ctx.SubstEq K.env K.U K.Γ (entσ .id (es0.take i)) (entσ .id (esP.take i))
      ((b.params.take i).reverse.map (VExpr.instL ls0)) := by
  have hlen0 : es0.length = b.nparams := by
    have := forall₂_length hrel
    simpa [Spec.vars] using this
  intro i
  induction i with
  | zero => intro _; simp only [List.take_zero, List.reverse_nil, List.map_nil]; exact .nil
  | succ i ih =>
    intro hi
    have hW := ih (by omega)
    have hil : i < b.params.length := by simp [nparams] at hi; omega
    have hi0 : i < es0.length := by omega
    have hiP : i < esP.length := by omega
    have hP := H.hP i (by omega)
    have e : (b.params.take (i + 1)).reverse = b.params[i]! :: (b.params.take i).reverse := by
      rw [List.take_succ, List.getElem?_eq_getElem hil, getElem!_pos b.params i hil]; simp
    rw [e, List.map_cons, entσ_take_succ es0 hi0, entσ_take_succ esP hiP]
    obtain ⟨u, hu⟩ := hP.1
    refine .cons (u := u.inst ls0) hW (((hu.instL hwf0).mono hle)) ?_
    have htyp := TelRaw.entry_typed hT0 i hi0
    have hty := TelRaw.entry_type hT0 i hi0 (by simp only [List.length_map, List.length_append]; omega)
    have hr := forall₂_getElem hrel i hi0 (by simp [Spec.vars]; omega)
    have hv : ((Spec.vars esP.length 0 b.nparams)[i]'(by simp [Spec.vars]; omega)).subst (entσ .id esP) =
        (esP[i]'hiP).2.1 := by
      have := var_entσ (es := esP) hiP .id
      simpa [Spec.vars, hesP] using this
    rw [hv] at hr
    rw [hty] at htyp hr
    simp only [List.getElem_append_left (show i < b.params.length by omega), List.getElem_map,
      getElem!_pos b.params i hil] at htyp hr ⊢
    rcases hr.1 with h | h
    · rw [← h]; exact htyp
    · exact h

/-- A chain's parameters `as` (its `ind` token's arguments, `ArgsEq` to the type former row's entries) are a
substitution of the parameters' context, related to the row's entries term by term. -/
theorem asSE0 (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase E b c) {ls0 : List VLevel} (hwf0 : ∀ l ∈ ls0, l.WF K.U) {O : Oracle}
    {es0 : List (VExpr × VExpr × List Tok)} {σ0 : VExpr.Subst} {ρ0 : SEnv}
    (hT0 : TelRaw K O ((b.params ++ (b.types[0]!).indices).map (VExpr.instL ls0)) .id ρnil es0 σ0 ρ0)
    {as : List (VExpr × VExpr)} (hargs : ArgsEq K as (es0.map fun e => (e.1, e.2.1)))
    (hlen0 : es0.length = b.nparams) :
    ∀ i ≤ b.nparams, Ctx.SubstEq K.env K.U K.Γ (tσ .id ((as.map Prod.snd).take i)) (entσ .id (es0.take i))
      ((b.params.take i).reverse.map (VExpr.instL ls0)) := by
  have hlenA : as.length = b.nparams := by
    have := forall₂_length hargs; simpa [hlen0] using this
  intro i
  induction i with
  | zero => intro _; simp only [List.take_zero, List.reverse_nil, List.map_nil]; exact .nil
  | succ i ih =>
    intro hi
    have hW := ih (by omega)
    have hil : i < b.params.length := by simp [nparams] at hi; omega
    have hi0 : i < es0.length := by omega
    have hiA : i < as.length := by omega
    have hP := H.hP i (by omega)
    have e : (b.params.take (i + 1)).reverse = b.params[i]! :: (b.params.take i).reverse := by
      rw [List.take_succ, List.getElem?_eq_getElem hil, getElem!_pos b.params i hil]; simp
    have hsplit : tσ .id ((as.map Prod.snd).take (i + 1)) = (tσ .id ((as.map Prod.snd).take i)).cons (as[i]'hiA).2 := by
      rw [List.take_succ, List.getElem?_eq_getElem (by simpa using hiA)]
      simp only [Option.toList_some, List.getElem_map]
      unfold tσ; rw [List.foldl_append]; rfl
    rw [e, List.map_cons, entσ_take_succ es0 hi0, hsplit]
    obtain ⟨u, hu⟩ := hP.1
    refine .cons (u := u.inst ls0) hW (((hu.instL hwf0).mono hle)) ?_
    have hty := TelRaw.entry_type hT0 i hi0 (by simp only [List.length_map, List.length_append]; omega)
    have htyp := TelRaw.entry_typed hT0 i hi0
    have ha := forall₂_getElem hargs i hiA (by simpa using hi0)
    simp only [List.getElem_map] at ha
    -- the stated type of the row's entry, and the convertibility of the two substitutions into the type
    have hconv : K.env.IsDefEq K.U K.Γ ((VExpr.instL ls0 b.params[i]!).subst (tσ .id ((as.map Prod.snd).take i)))
        ((VExpr.instL ls0 b.params[i]!).subst (entσ .id (es0.take i))) (.sort (u.inst ls0)) := by
      simpa [VExpr.instL] using substK hKo hΓ₀ hle hwf0 hu hW
    obtain ⟨hTy, hTm⟩ := ha
    have h1 : K.env.IsDefEq K.U K.Γ (as[i]'hiA).2 (es0[i]'hi0).2.1 (es0[i]'hi0).1 := by
      rcases hTm with h | h
      · rw [h]; exact htyp
      · exact hTy.defeq h
    rw [hty] at h1
    simp only [List.getElem_append_left (show i < b.params.length by omega), List.getElem_map,
      getElem!_pos b.params i hil] at h1 ⊢
    rw [getElem!_pos b.params i hil] at hconv
    exact .defeqDF hconv.symm h1

/-- A chain's parameters and field terms, read at the type former's levels, against the rule's parameter entries
followed by the same field terms: a substitution of the declared fields' context. The chain's field types are at
its own levels `L`, equivalent to the row's. -/
theorem chain_se (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase E b c) {ls0 L : List VLevel} (hwf0 : ∀ l ∈ ls0, l.WF K.U) (hL : ∀ l ∈ L, l.WF K.U)
    (eL : List.Forall₂ (· ≈ ·) L ls0) {O : Oracle}
    {es0 : List (VExpr × VExpr × List Tok)} {σ0 : VExpr.Subst} {ρ0 : SEnv}
    (hT0 : TelRaw K O ((b.params ++ (b.types[0]!).indices).map (VExpr.instL ls0)) .id ρnil es0 σ0 ρ0)
    {esP : List (VExpr × VExpr × List Tok)}
    (hrel : List.Forall₂ (fun e a => TmEq K e.1 e.2.1 (a.subst (entσ .id esP)) ∧ ∀ t ∈ e.2.2, Down K (Raw K O a (entσ .id esP) (entρ ρnil esP)) t)
      es0 (Spec.vars esP.length 0 b.nparams))
    (hesP : esP.length = b.nparams) {as : List (VExpr × VExpr)}
    (hargs : ArgsEq K as (es0.map fun e => (e.1, e.2.1))) (hlen0 : es0.length = b.nparams)
    (ts : List VExpr)
    (hts : ∀ k (hk : k < ts.length), ∃ D, K.env.HasType K.U K.Γ ts[k] D ∧
      TyEq K K.Γ D (((c.fields[k]!).ty.instL L).subst (tσ .id (as.map Prod.snd ++ ts.take k))))
    (ha : ts.length ≤ c.fields.length) :
    Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd ++ ts)) (tσ (entσ .id esP) ts)
      ((b.fieldCtx c ts.length).map (VExpr.instL ls0)) := by
  have hlenA : as.length = b.nparams := by
    have := forall₂_length hargs; simpa [hlen0] using this
  have W1 := asSE0 hKo hΓ₀ hle H hwf0 hT0 hargs hlen0 b.nparams (Nat.le_refl _)
  have W2 := paramsRel hKo hΓ₀ hle H hwf0 hT0 hrel hesP b.nparams (Nat.le_refl _)
  have W0 := seTrans hKo hΓ₀ W1 W2
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)] at W0
  have e1 : tσ .id (as.map Prod.snd ++ ts) = tσ (tσ .id (as.map Prod.snd)) ts := by
    unfold tσ; rw [List.foldl_append]
  rw [e1]
  have W0' : Ctx.SubstEq K.env K.U K.Γ (tσ .id (as.map Prod.snd)) (entσ .id esP)
      (b.params.reverse.map (VExpr.instL ls0)) := by
    have := W0
    rwa [show (b.params.take b.nparams) = b.params from List.take_of_length_le (by simp [nparams])] at this
  refine fieldsSE hKo hΓ₀ hle H hwf0 W0' ts (fun k hk hWk => ?_) ha
  obtain ⟨D, hD, hTy⟩ := hts k hk
  have hkf : k < c.fields.length := by omega
  have hxe : tσ (tσ .id (as.map Prod.snd)) (ts.take k) = tσ .id (as.map Prod.snd ++ ts.take k) := by
    unfold tσ; rw [List.foldl_append]
  have hI := IsDefEq.instL_r H.ordered (fieldCtx_ok H k (by omega)) hwf0 hL (lvs_symm eL) (H.hFt k hkf).1
  have hI2 := (hI.mono hle).substDF hKo hWk.left.wf hΓ₀ hWk.left
  rw [hxe] at hI2 hWk ⊢
  have h1 := hTy.defeq hD
  exact .defeqDF (by simpa [VExpr.instL, VExpr.subst] using hI2.symm) h1

end SBlock
end Soulgem.Spec
