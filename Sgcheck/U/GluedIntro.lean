import Sgcheck.U.GluedIota

/-! # Constructor values in the glued model (backward ι)

A constructor applied to typed fields observes the chain of its field entries, and that chain is realizable at
the inductive type: its end is the type's head (a type-former row), each field's observations are realizable at
the type's view of that field (`fty` rows). These lemmas build the rows the backward half of ι needs. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Lean4Lean.VEnv.Infer

/-! ## Chains -/

section Chain
variable {K : Base}

theorem chain_mkChain_cnil (I c : Name) (ls : List VLevel) :
    ∀ fE : List (VExpr × VExpr × List Tok), (mkChain fE (.cnil I c ls)).chain = (fE, .cnil I c ls)
  | [] => rfl
  | f :: fE => by
    show ((f.1, f.2.1, f.2.2) :: (mkChain fE (.cnil I c ls)).chain.1, (mkChain fE (.cnil I c ls)).chain.2) = _
    rw [chain_mkChain_cnil I c ls fE]

/-- The later fields of a chain, each realizable at the type's view of it after its prefix. -/
theorem realCh_mkChain {P : Tok → Prop} {I c : Name} {ls : List VLevel} :
    ∀ (rest acc : List (VExpr × VExpr × List Tok)),
    (∀ k (h : k < rest.length), RealAtL K (fun y => P (.fty (mkChain (acc.reverse ++ rest.take k) (.cnil I c ls))
      (rest[k]'h).1 y)) (rest[k]'h).2.1 (rest[k]'h).1 (rest[k]'h).2.2) →
    RealCh K P acc (mkChain rest (.cnil I c ls))
  | [], _, _ => by show RealCh K P _ (.cnil I c ls); unfold RealCh; trivial
  | f :: rest, acc, H => by
    show RealCh K P acc (.carg f.1 f.2.1 f.2.2 (mkChain rest (.cnil I c ls)))
    unfold RealCh
    rw [chain_mkChain_cnil]
    refine ⟨?_, realCh_mkChain rest ((f.1, f.2.1, f.2.2) :: acc) fun k h => ?_⟩
    · have := H 0 (by simp)
      simpa using this
    · have := H (k + 1) (by simp; omega)
      simpa [List.reverse_cons, List.append_assoc] using this

/-- A chain is realizable when its end is (`ChainOK`) and each field's observations are realizable at the
type's view of that field. -/
theorem real_mkChain {P : Tok → Prop} {m T : VExpr} {I c : Name} {ls : List VLevel}
    {fE : List (VExpr × VExpr × List Tok)} (hok : ChainOK K P m T fE (.cnil I c ls))
    (hf : ∀ k (h : k < fE.length), RealAtL K (fun y => P (.fty (mkChain (fE.take k) (.cnil I c ls))
      (fE[k]'h).1 y)) (fE[k]'h).2.1 (fE[k]'h).1 (fE[k]'h).2.2) :
    RealAt K P m T (mkChain fE (.cnil I c ls)) := by
  cases fE with
  | nil => show RealAt K P m T (.cnil I c ls); unfold RealAt; exact hok
  | cons f rest =>
    show RealAt K P m T (.carg f.1 f.2.1 f.2.2 (mkChain rest (.cnil I c ls)))
    unfold RealAt
    rw [chain_mkChain_cnil]
    refine ⟨hok, ?_, realCh_mkChain rest [(f.1, f.2.1, f.2.2)] fun k h => ?_⟩
    · exact hf 0 (by simp)
    · exact hf (k + 1) (by simp; omega)

end Chain

/-! ## Moving realizability across conversions -/

section Conv
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Realizability for a term moves along a closed conversion of its type. -/
theorem real_conv_closed {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {A B : VExpr} {u : VLevel}
    (h : E.IsDefEq K.U [] A B (.sort u)) {m : VExpr} (hm : K.env.HasType K.U K.Γ m B) {τ : Tok}
    (hτ : RealAt K (Obs K O A .id ρnil) m A τ) : RealAt K (Obs K O B .id ρnil) m B τ := by
  have s := sound henv hΓ₀ hv (IsDefEq.strong (Γ := []) hE trivial h)
  have e := (s .id .id ρnil (fits_nil _ _ _)).1
  refine RealAt.move (fun τ hτ => (e τ).1 hτ) (tyReal_closed henv hΓ₀ hE hv (IsDefEq.hasType h).2 .id ρnil)
    (.inr (.one ((h.mono hv.le).weak0 henv))) hm τ hτ

/-- A curried token over a telescope is realizable for `m` at any closed type converting to the
telescope's Π-type, when its output is realizable for `m` applied to the entries. -/
theorem real_lamN_closed {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {T res : VExpr} {tel : List VExpr}
    {u : VLevel} (hT : E.IsDefEq K.U [] (forallTel tel res) T (.sort u)) {m : VExpr}
    (hm : K.env.HasType K.U K.Γ m T) {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv}
    (htel : TelRaw K O tel .id ρnil es σ' ρ') {y : Tok}
    (hy : RealAt K (Obs K O res σ' ρ') (appN m (entArgs es)) (res.subst σ') y) :
    RealAt K (Obs K O T .id ρnil) m T (lamN es y) := by
  have r := real_lamN htel hy
  rw [subst_id] at r
  exact real_conv_closed henv hΓ₀ hE hv hT hm r

/-- Pointwise conversion of two telescopes, each binder's in the context of the earlier source binders. -/
inductive TelConvS (E : VEnv) (U : Nat) : List VExpr → List VExpr → List VExpr → Prop where
  | nil {Γ0 : List VExpr} : TelConvS E U Γ0 [] []
  | cons {Γ0 : List VExpr} {A A' : VExpr} {tel tel' : List VExpr} {u : VLevel} :
    E.IsDefEq U Γ0 A A' (.sort u) → TelConvS E U (A :: Γ0) tel tel' → TelConvS E U Γ0 (A :: tel) (A' :: tel')

/-- Pointwise conversion of two telescopes, each binder's in the context of the earlier target binders. -/
inductive TelConvT (E : VEnv) (U : Nat) : List VExpr → List VExpr → List VExpr → Prop where
  | nil {Γ0 : List VExpr} : TelConvT E U Γ0 [] []
  | cons {Γ0 : List VExpr} {A A' : VExpr} {tel tel' : List VExpr} {u : VLevel} :
    E.IsDefEq U Γ0 A A' (.sort u) → TelConvT E U (A' :: Γ0) tel tel' → TelConvT E U Γ0 (A :: tel) (A' :: tel')

/-- One entry moved across a conversion of its binder type. -/
theorem entry_conv {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {Γ0 : List VExpr} {A A' : VExpr}
    {u : VLevel} (hΓ : OnCtx Γ0 (E.IsType K.U)) (h : E.IsDefEq K.U Γ0 A A' (.sort u)) {σ : Subst} {ρ : SEnv}
    (hf : Fits K O Γ0 σ σ ρ) {t : VExpr} {x : List Tok} (ht : K.env.HasType K.U K.Γ t (A.subst σ))
    (hx : RealAtL K (Down K (Raw K O A σ ρ)) t (A.subst σ) x) :
    K.env.HasType K.U K.Γ t (A'.subst σ) ∧ RealAtL K (Down K (Raw K O A' σ ρ)) t (A'.subst σ) x := by
  have sA : Sound K O Γ0 A A' (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ h)
  have e : K.env.IsDefEq K.U K.Γ (A.subst σ) (A'.subst σ) (.sort u) :=
    subst_defeq henv hΓ₀ hf (h.mono hv.le)
  have ht' : K.env.HasType K.U K.Γ t (A'.subst σ) := .defeqDF e ht
  refine ⟨ht', (realAtL_iff x).2 fun b hb => ?_⟩
  exact RealAt.move (fun τ hτ => ((sA σ σ ρ hf).1 τ).1 hτ) (sA.symm.tyReal hf) (.inr (.one e)) ht' b
    ((realAtL_iff x).1 hx b hb)

theorem TelRaw.convS {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {tel : List VExpr} {σ σ' : Subst}
    {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)} (htel : TelRaw K O tel σ ρ es σ' ρ') :
    ∀ {Γ0 tel' : List VExpr}, TelConvS E K.U Γ0 tel tel' → OnCtx Γ0 (E.IsType K.U) → Fits K O Γ0 σ σ ρ →
    ∃ es', TelRaw K O tel' σ ρ es' σ' ρ' ∧ es'.map (·.2) = es.map (·.2) := by
  induction htel with
  | nil => intro Γ0 tel' hc _ _; cases hc; exact ⟨[], .nil, rfl⟩
  | @cons A _ _ _ _ _ _ _ _ ht hx _ ih =>
    intro Γ0 tel' hc hΓ hf
    cases hc with
    | @cons _ _ A' _ _ u h hc =>
      obtain ⟨ht', hx'⟩ := entry_conv henv hΓ₀ hE hv hΓ h hf ht hx
      have hA : E.HasType K.U Γ0 A (.sort u) := (IsDefEq.hasType h).1
      have sAA : Sound K O Γ0 A A (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hA)
      have hf' := Fits.cons' henv hΓ₀ hf (hA.mono hv.le) sAA ht ((realAtL_iff _).1 hx)
      obtain ⟨es', h1, h2⟩ := ih hc ⟨hΓ, u, hA⟩ hf'
      exact ⟨_, .cons ht' hx' h1, by simp [h2]⟩

theorem TelRaw.convT {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {tel : List VExpr} {σ σ' : Subst}
    {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)} (htel : TelRaw K O tel σ ρ es σ' ρ') :
    ∀ {Γ0 tel' : List VExpr}, TelConvT E K.U Γ0 tel tel' → OnCtx Γ0 (E.IsType K.U) → Fits K O Γ0 σ σ ρ →
    ∃ es', TelRaw K O tel' σ ρ es' σ' ρ' ∧ es'.map (·.2) = es.map (·.2) := by
  induction htel with
  | nil => intro Γ0 tel' hc _ _; cases hc; exact ⟨[], .nil, rfl⟩
  | cons ht hx _ ih =>
    intro Γ0 tel' hc hΓ hf
    cases hc with
    | @cons _ A A' _ _ u h hc =>
      obtain ⟨ht', hx'⟩ := entry_conv henv hΓ₀ hE hv hΓ h hf ht hx
      have hA : E.HasType K.U Γ0 A' (.sort u) := (IsDefEq.hasType h).2
      have sAA : Sound K O Γ0 A' A' (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hA)
      have hf' := Fits.cons' henv hΓ₀ hf (hA.mono hv.le) sAA ht' ((realAtL_iff _).1 hx')
      obtain ⟨es', h1, h2⟩ := ih hc ⟨hΓ, u, hA⟩ hf'
      exact ⟨_, .cons ht' hx' h1, by simp [h2]⟩

end Conv

/-! ## Telescopes entry by entry, and selections of them -/

section Select
variable {K : Base} {O : Oracle}

/-- `TelRaw` read position by position: entry `p` fits binder `p` under the entries before it. -/
def TelAt (K : Base) (O : Oracle) (tel : List VExpr) (σ : Subst) (ρ : SEnv)
    (es : List (VExpr × VExpr × List Tok)) : Prop :=
  es.length = tel.length ∧ ∀ p (hp : p < es.length) (hq : p < tel.length),
    (es[p]'hp).1 = (tel[p]'hq).subst (entσ σ (es.take p)) ∧
    K.env.HasType K.U K.Γ (es[p]'hp).2.1 ((tel[p]'hq).subst (entσ σ (es.take p))) ∧
    RealAtL K (Down K (Raw K O (tel[p]'hq) (entσ σ (es.take p)) (entρ ρ (es.take p))))
      (es[p]'hp).2.1 ((tel[p]'hq).subst (entσ σ (es.take p))) (es[p]'hp).2.2

theorem telAt_of_telRaw {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv}
    {es : List (VExpr × VExpr × List Tok)} (h : TelRaw K O tel σ ρ es σ' ρ') : TelAt K O tel σ ρ es := by
  induction h with
  | nil => exact ⟨rfl, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  | @cons A tel σ σ' ρ ρ' t x es ht hx _ ih =>
    refine ⟨by simp [ih.1], fun p hp hq => ?_⟩
    cases p with
    | zero => exact ⟨rfl, ht, hx⟩
    | succ p =>
      exact ih.2 p (by simpa using hp) (by simpa using hq)

theorem telRaw_of_telAt : ∀ {tel : List VExpr} {σ : Subst} {ρ : SEnv} {es : List (VExpr × VExpr × List Tok)},
    TelAt K O tel σ ρ es → TelRaw K O tel σ ρ es (entσ σ es) (entρ ρ es)
  | [], _, _, [], _ => .nil
  | [], _, _, _ :: _, h => absurd h.1 (by simp)
  | _ :: _, _, _, [], h => absurd h.1 (by simp)
  | A :: tel, σ, ρ, (D, t, x) :: es, ⟨hl, h⟩ => by
    obtain ⟨h1, h2, h3⟩ := h 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, entσ, entρ] at h1 h2 h3
    subst h1
    exact .cons h2 h3 (telRaw_of_telAt ⟨by simpa using hl, fun p hp hq => h (p + 1) (by simpa using hp)
      (by simpa using hq)⟩)

/-- Moving a term from under `d0` binders to under `es.length`, binder `L` going to `m L`, and reading it
under the entries `es` is reading the original under the selected entries. -/
theorem Raw_place_ent {d0 : Nat} {m : Nat → Nat} {e : VExpr} (he : e.ClosedN d0)
    {es : List (VExpr × VExpr × List Tok)} (hm : ∀ L < d0, m L < es.length) (σ : Subst) (ρ : SEnv) (τ : Tok) :
    Raw K O (Spec.place d0 m es.length e) (entσ σ es) (entρ ρ es) τ ↔
      Raw K O e (entσ σ ((List.range d0).map fun L => es[m L]!))
        (entρ ρ ((List.range d0).map fun L => es[m L]!)) τ := by
  have hre : Spec.place d0 m es.length e = e.subst (ren fun i => es.length - 1 - m (d0 - 1 - i)) := by
    have := remap_subst (fun i => es.length - 1 - m (d0 - 1 - i)) e 0 .id
    simp only [subst_id, Nat.not_lt_zero, if_false, Nat.sub_zero, Nat.add_zero] at this
    exact this
  rw [hre, Raw_ren]
  have key : ∀ i < d0, ∃ (h1 : es.length - 1 - (es.length - 1 - m (d0 - 1 - i)) < es.length)
      (h2 : i < ((List.range d0).map fun L => es[m L]!).length),
      (es.reverse[es.length - 1 - m (d0 - 1 - i)]'(by simp; omega)) =
        ((List.range d0).map fun L => es[m L]!).reverse[i]'(by simpa using h2) := by
    intro i hi
    have h1 := hm (d0 - 1 - i) (by omega)
    refine ⟨by omega, by simpa using hi, ?_⟩
    simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range]
    rw [getElem!_pos es _ h1]
    congr 1; omega
  have hσ : ∀ i < d0, entσ σ es (es.length - 1 - m (d0 - 1 - i)) =
      entσ σ ((List.range d0).map fun L => es[m L]!) i := by
    intro i hi
    obtain ⟨_, h2, h3⟩ := key i hi
    have h1 := hm (d0 - 1 - i) (by omega)
    rw [entσ_apply, dif_pos (by omega), entσ_apply, dif_pos (by simpa using h2), h3]
  have hρ : ∀ i < d0, entρ ρ es (es.length - 1 - m (d0 - 1 - i)) =
      entρ ρ ((List.range d0).map fun L => es[m L]!) i := by
    intro i hi
    obtain ⟨_, h2, h3⟩ := key i hi
    have h1 := hm (d0 - 1 - i) (by omega)
    rw [entρ_apply, dif_pos (by omega), entρ_apply, dif_pos (by simpa using h2), h3]
  exact ⟨Raw_closed he hσ hρ τ, Raw_closed he (fun i hi => (hσ i hi).symm) (fun i hi => (hρ i hi).symm) τ⟩

/-- A telescope whose binder `m k` is binder `k` of `tel'` placed: the selected entries fit `tel'`. -/
theorem TelAt.select {tel tel' : List VExpr} {σ : Subst} {ρ : SEnv} {es : List (VExpr × VExpr × List Tok)}
    (h : TelAt K O tel σ ρ es) (m : Nat → Nat) (hm : ∀ k < tel'.length, m k < tel.length)
    (hmono : ∀ L k, L < k → k < tel'.length → m L < m k)
    (hpl : ∀ k (hk : k < tel'.length), (tel'[k]'hk).ClosedN k ∧
      tel[m k]! = Spec.place k m (m k) (tel'[k]'hk)) :
    TelAt K O tel' σ ρ ((List.range tel'.length).map fun k => es[m k]!) := by
  refine ⟨by simp, fun k hk hk' => ?_⟩
  have hmk := hm k hk'
  have hes : m k < es.length := h.1 ▸ hmk
  obtain ⟨hcl, hpk⟩ := hpl k hk'
  obtain ⟨h1, h2, h3⟩ := h.2 (m k) hes hmk
  have htk : (es.take (m k)).length = m k := by simp; omega
  have hsel : (((List.range tel'.length).map fun k => es[m k]!).take k) =
      (List.range k).map fun L => (es.take (m k))[m L]! := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    have hi : i < k := by simpa using h2
    have hL := hmono i k hi hk'
    rw [getElem!_pos es _ (by omega), getElem!_pos (es.take (m k)) _ (by simp; omega), List.getElem_take]
  have hml : ∀ L < k, m L < (es.take (m k)).length := fun L hL => by rw [htk]; exact hmono L k hL hk'
  have hpk' : tel[m k]! = Spec.place k m (es.take (m k)).length (tel'[k]'hk') := by rw [htk]; exact hpk
  have hsub : (tel[m k]'hmk).subst (entσ σ (es.take (m k))) =
      (tel'[k]'hk').subst (entσ σ ((List.range k).map fun L => (es.take (m k))[m L]!)) := by
    rw [← getElem!_pos tel _ hmk, hpk']
    exact place_entσ hcl hml σ
  have hget : (((List.range tel'.length).map fun k => es[m k]!)[k]'hk) = es[m k]'hes := by
    simp only [List.getElem_map, List.getElem_range]; exact getElem!_pos es _ hes
  rw [hget, hsel]
  refine ⟨h1.trans hsub, hsub ▸ h2, ?_⟩
  rw [← hsub]
  refine RealAtL.mono (fun τ hτ => Down.mono (fun τ' h' => ?_) hτ) _ h3
  rw [← getElem!_pos tel _ hmk, hpk'] at h'
  exact (Raw_place_ent (O := O) (K := K) hcl hml σ ρ τ').1 h'

end Select

end Glued
end VEnv
end Lean4Lean
