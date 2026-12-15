import Sgcheck.U.GluedIotaBwd
import Sgcheck.U.GluedFwd
import Sgcheck.U.NestedProp

/-! # ι rules of nested blocks (M0), over a presentation of the rule

A restored ι rule keeps the translated block's shape (`NestedProp.restoredIota_eq`) but its constructor is read
through the user type or a container, so `iota_fwd` and `iota_bwd_core`, which take an `SBlock`, are restated over a
`RuleP`: the data those proofs read of a rule. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Spec Lean4Lean.VEnv.Infer

/-- One ι rule of a recursor: the shared binders (`pre` of them), the constructor's field binders (`nf`), the index
arguments (`nidx`) and the constructor application (`ctorC` at levels `ctorLs`, parameter arguments `introPar`, then
the fields), the right side. `mot` is the motive's variable among the shared binders. -/
structure RuleP where
  recC : Name
  uvars : Nat
  pre : Nat
  nf : Nat
  nidx : Nat
  preTel : List VExpr
  fs : List VExpr
  recIdx : List VExpr
  recMaj : VExpr
  mot : Nat
  idx : List VExpr
  introPar : List VExpr
  ctorI : Name
  ctorC : Name
  ctorLs : List VLevel
  rhs : VExpr

namespace RuleP
variable (p : RuleP)

def tel : List VExpr := p.preTel ++ p.fs
/-- The depth of the rule's body. -/
def D : Nat := p.pre + p.nf
def intro : VExpr := appN (.const p.ctorC p.ctorLs) (p.introPar ++ Spec.vars (p.pre + p.nf) p.pre p.nf)
def args : List VExpr := Spec.vars (p.pre + p.nf) 0 p.pre ++ p.idx ++ [p.intro]
def lb : VExpr := appN (.const p.recC (VLevel.params p.uvars)) p.args
def res : VExpr := .app (appN (Spec.var (p.pre + p.nf) p.mot) p.idx) p.intro
def recTel : List VExpr := p.preTel ++ p.recIdx ++ [p.recMaj]
def recRes : VExpr :=
  .app (appN (Spec.var (p.pre + p.nidx + 1) p.mot) (Spec.vars (p.pre + p.nidx + 1) p.pre p.nidx))
    (Spec.var (p.pre + p.nidx + 1) (p.pre + p.nidx))
/-- The rule as a declared equation. -/
def df : VDefEq :=
  { uvars := p.uvars, lhs := lamTelE p.tel p.lb, rhs := lamTelE p.tel p.rhs, type := Soulgem.forallTel p.tel p.res }

/-- The rule's shape facts. -/
structure Wf : Prop where
  mot : p.mot < p.pre
  preLen : p.preTel.length = p.pre
  fsLen : p.fs.length = p.nf
  idxLen : p.idx.length = p.nidx
  recIdxLen : p.recIdx.length = p.nidx

theorem tel_length (h : p.Wf) : p.tel.length = p.pre + p.nf := by simp [tel, h.preLen, h.fsLen]
theorem recTel_length (h : p.Wf) : p.recTel.length = p.pre + p.nidx + 1 := by
  simp [recTel, h.preLen, h.recIdxLen]; omega
theorem args_length (h : p.Wf) : p.args.length = p.pre + p.nidx + 1 := by
  simp [args, Spec.vars, h.idxLen]; omega

/-- The rule's result type is the recursor's result type at the recursor's arguments. -/
theorem res_eq (h : p.Wf) (ls : List VLevel) :
    p.res.instL ls = (p.recRes.instL ls).subst (tσ .id (p.args.map (VExpr.instL ls))) := by
  have hm := h.mot
  have hil := h.idxLen
  have hl : (p.args.map (VExpr.instL ls)).length = p.pre + p.nidx + 1 := by
    rw [List.length_map]; exact p.args_length h
  have hv : ∀ L (h : L < (p.args.map (VExpr.instL ls)).length),
      (Spec.var (p.pre + p.nidx + 1) L).subst (tσ .id (p.args.map (VExpr.instL ls))) =
        (p.args.map (VExpr.instL ls))[L] := by
    intro L h; rw [← hl]; exact var_tσ _ h
  have r : p.recRes.instL ls = .app (appN (Spec.var (p.pre + p.nidx + 1) p.mot)
      (Spec.vars (p.pre + p.nidx + 1) p.pre p.nidx)) (Spec.var (p.pre + p.nidx + 1) (p.pre + p.nidx)) := by
    simp only [recRes]; rw [app_instL, instL_appN, vars_instL]; rfl
  have i : p.res.instL ls = .app (appN (Spec.var (p.pre + p.nf) p.mot) (p.idx.map (VExpr.instL ls)))
      (p.intro.instL ls) := by
    simp only [res]; rw [app_instL, instL_appN]; rfl
  rw [r, i, subst_app, subst_appN]
  congr 1
  · congr 1
    · rw [hv _ (by omega)]
      simp only [args, List.map_append, List.getElem_map]
      rw [List.getElem_append_left (by simp [Spec.vars, hil]; omega),
        List.getElem_append_left (by simp [Spec.vars]; omega)]
      simp [Spec.vars, Spec.var]
      rfl
    · apply List.ext_getElem (by simp [Spec.vars, hil])
      intro j h1 h2
      have hj : j < p.nidx := by
        have := h1; simp only [List.length_map, hil] at this; exact this
      simp only [List.getElem_map, Spec.vars, List.getElem_range]
      rw [hv _ (by rw [hl]; omega)]
      simp only [args, List.map_append, List.getElem_map]
      rw [List.getElem_append_left (by simp [Spec.vars, hil]; omega),
        List.getElem_append_right (by simp [Spec.vars])]
      simp [Spec.vars]
  · rw [hv _ (by omega)]
    simp only [args, List.map_append, List.getElem_map]
    rw [List.getElem_append_right (by simp [Spec.vars, hil])]
    simp [Spec.vars, hil]

end RuleP

/-- The constructor row (`ctorRow`) of a constructor with `np` parameters and `nf` fields at levels `ls`. -/
def ctorRowG (I c : Name) (np nf : Nat) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ esP esF, τ = lamN (esP ++ esF) (mkChain esF (.cnil I c ls)) ∧ esP.length = np ∧ esF.length = nf

/-- The M0 row of a recursor with rules `ps` (one per constructor): when the major entails the chain of a
constructor's field entries `fE`, it observes the rule's right side at the shared entries and `fE`. -/
def recRowP (K : Base) (ps : List RuleP) (O : Oracle) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ p ∈ ps, ∃ (esPre esIdx : List (VExpr × VExpr × List Tok)) (maj : VExpr × VExpr × List Tok)
    (fE : List (VExpr × VExpr × List Tok)) (y : Tok) (σ' : Subst) (ρ' : SEnv),
    τ = lamN (esPre ++ esIdx ++ [maj]) y ∧ esPre.length = p.pre ∧ esIdx.length = p.nidx ∧
    TelRaw K O (p.tel.map (VExpr.instL ls)) .id ρnil (esPre ++ fE) σ' ρ' ∧
    Ent K maj.2.2 (mkChain fE (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))) ∧
    Raw K O (p.rhs.instL ls) σ' ρ' y

theorem recRowP_mono (K : Base) (ps : List RuleP) {O O' : Oracle} (hO : ∀ c ls τ, O c ls τ → O' c ls τ)
    {ls : List VLevel} {τ : Tok} : recRowP K ps O ls τ → recRowP K ps O' ls τ :=
  fun ⟨p, hp, esPre, esIdx, maj, fE, y, σ', ρ', h1, h2, h3, h4, h5, h6⟩ =>
    ⟨p, hp, esPre, esIdx, maj, fE, y, σ', ρ', h1, h2, h3, h4.monoO hO, h5, Raw_monoO hO _ _ _ _ h6⟩

section IotaFwdP
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The end of forward ι (`iota_fwd_tail`). -/
theorem iota_fwd_tailP {p : RuleP} {envC : VEnv} (hC : envC.Ordered)
    (hvC : Valid K (rowO K P) envC) {res : VExpr}
    (hTr : TelTyped envC p.uvars [] p.tel p.rhs res)
    {ls ls0 : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hls0 : ∀ l ∈ ls0, l.WF K.U)
    (e0 : List.Forall₂ (· ≈ ·) ls0 ls)
    {es es2 : List (VExpr × VExpr × List Tok)} {σ' σ'' : Subst} {ρ' ρ'' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (htel2 : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls0)) .id ρnil es2 σ'' ρ'')
    (hrel : List.Forall₂ (RelP K) es2 es)
    (hy0 : Raw K (rowO K P) (p.rhs.instL ls0) σ'' ρ'' y) :
    Obs K (rowO K P) (p.rhs.instL ls) σ' ρ' y := by
  obtain ⟨es0, htel0, hsame⟩ := TelRaw.lvl henv hΓ₀ hC hvC (U' := p.uvars) (res := res) hls hls0
    (Γ0 := []) (lvs_symm e0) htel trivial (TelTyped.isType hC hTr trivial) (fits_nil _ _ _)
  have hrel' := forall₂_transfer (S := RelP K) (fun x e e' he h => by unfold RelP at h ⊢; rw [he]; exact h)
    hrel hsame
  obtain ⟨hf, hρ2⟩ := TelRaw.fits2P henv hΓ₀ hC hvC (res := res.instL ls0) (Γ0 := []) htel0 htel2 hrel' trivial
    (TelTyped.isType hC (hTr.instL hls0) trivial) (fits_nil _ _ _) (fun _ _ h => h.elim)
  have hy1 := Raw_mono henv hΓ₀ _ σ'' ρ'' ρ' hρ2 y hy0
  have hctxC : OnCtx (p.tel.reverse ++ []) (envC.IsType p.uvars) := TelTyped.ctx hTr trivial
  have e := IsDefEq.instL_r hC hctxC hls0 hls e0 (TelTyped.body hTr)
  have s := sound henv hΓ₀ hvC (IsDefEq.strong hC (hctxC.instL hls0) e)
  rw [List.map_append, List.map_reverse] at s
  exact ((s σ'' σ' ρ' hf.swap).1 y).1 hy1

/-- Forward ι (M0): a token of the left side at the rule's telescope arguments is one of the right side's. The
recursor's row matched some constructor; the major's chain fixes it, and the row's arguments fit the rule's, up to the
level change the row allows. -/
theorem iota_fwdP (hP : P.Mono) {p : RuleP} (hp : p.Wf) {ps : List RuleP} (hmem : p ∈ ps)
    (hnd : (ps.map (·.ctorC)).Nodup) (hsame : ∀ p' ∈ ps, p'.pre = p.pre ∧ p'.nidx = p.nidx)
    (hCq : ∀ O ls, P O p.ctorC ls = ctorRowG p.ctorI p.ctorC p.introPar.length p.nf ls)
    (hR : ∀ O ls, P O p.recC ls = recRowP K ps O ls)
    {envC : VEnv} (hC : envC.Ordered) (hvC : Valid K (rowO K P) envC)
    {res : VExpr} (hTr : TelTyped envC p.uvars [] p.tel p.rhs res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = p.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hy : Raw K (rowO K P) (p.lb.instL ls) σ' ρ' y) :
    Obs K (rowO K P) (p.rhs.instL ls) σ' ρ' y := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have hlb : p.lb.instL ls = appN (.const p.recC ls)
      ((Spec.vars es.length 0 p.pre ++ p.idx.map (VExpr.instL ls)) ++ [p.intro.instL ls]) := by
    show (appN (.const p.recC (VLevel.params p.uvars))
      (Spec.vars (p.pre + p.nf) 0 p.pre ++ p.idx ++ [p.intro])).instL ls = _
    rw [appN_snoc, hesl]
    show VExpr.app (VExpr.instL ls (appN _ _)) _ = _
    rw [instL_appN, List.map_append, vars_instL]
    show VExpr.app (appN (.const _ ((VLevel.params p.uvars).map (VLevel.inst ls))) _) _ = _
    rw [VLevel.inst_map_id hlen, appN_snoc]
  rw [hlb] at hy
  obtain ⟨es', hf, hF⟩ := (raw_appN _ _ _).1 hy
  obtain ⟨⟨ls0, hls0, e0, hp0⟩, -⟩ := (rowO_fix hP _ _ _).1 hf
  rw [hR] at hp0
  obtain ⟨p', hp', esPre, esIdx, maj, fE, y0, σ'', ρ'', heq, hlP, hlI, htel2, hent, hy0⟩ := hp0
  obtain ⟨hpre', hnid'⟩ := hsame p' hp'
  obtain ⟨rfl, rfl⟩ := lamN_inj heq (by
    rw [forall₂_len hF]; simp [Spec.vars, hlP, hlI, hpre', hnid', hp.idxLen])
  obtain ⟨hF1, hFm⟩ := forall₂_append_split hF (by simp [Spec.vars, hlP, hlI, hpre', hnid', hp.idxLen])
  obtain ⟨hFpre, -⟩ := forall₂_append_split hF1 (by simp [Spec.vars, hlP, hpre'])
  cases hFm with
  | cons hmaj _ =>
    -- the row arguments against the telescope's
    have e1 : ∀ L (h : L < es.length), (Spec.var es.length L).subst σ' = (es[L]'h).2.1 := fun L h => by
      rw [hσ]; exact var_entσ h _
    have e2 : ∀ L (h : L < es.length), Raw K (rowO K P) (Spec.var es.length L) σ' ρ' = (· ∈ (es[L]'h).2.2) :=
      fun L h => by rw [hρ]; exact var_entρ h _
    have esplit : es = (es.drop 0).take p.pre ++ (es.drop p.pre).take p.nf := by
      have h1 : (es.drop p.pre).take p.nf = es.drop p.pre :=
        List.take_of_length_le (by rw [List.length_drop]; omega)
      rw [List.drop_zero, h1, List.take_append_drop]
    have hrelP : ∀ {esPre fE : List (VExpr × VExpr × List Tok)},
        List.Forall₂ (RelP K) esPre ((es.drop 0).take p.pre) →
        List.Forall₂ (RelP K) fE ((es.drop p.pre).take p.nf) →
        List.Forall₂ (RelP K) (esPre ++ fE) es := fun h1 h2 => by
      have := forall₂_append_intro h1 h2
      rwa [← esplit] at this
    -- the major's chain fixes the constructor and its fields
    obtain ⟨X, hX, hXe⟩ := Down.ent henv hΓ₀ hmaj.2 hent
    have hintro : p.intro.instL ls = appN (.const p.ctorC (p.ctorLs.map (VLevel.inst ls)))
        (p.introPar.map (VExpr.instL ls) ++ Spec.vars es.length p.pre p.nf) := by
      show (appN _ _).instL ls = _
      rw [instL_appN, List.map_append, vars_instL, hesl]; rfl
    have hmem' : ∀ z ∈ X, ChainOf (fun e a => TmEq K e.1 e.2.1 (a.subst σ') ∧
        ∀ b ∈ e.2.2, Down K (Raw K (rowO K P) a σ' ρ') b)
        (fun z => ∃ L, z = .cnil p.ctorI p.ctorC L)
        (Spec.vars es.length p.pre p.nf) z := by
      intro z hz
      have h := hX z hz
      rw [hintro] at h
      obtain ⟨es2, hf2, hF2⟩ := (raw_appN _ _ _).1 h
      obtain ⟨⟨L0, -, -, hp2⟩, -⟩ := (rowO_fix hP _ _ _).1 hf2
      rw [hCq] at hp2
      obtain ⟨esP, esF, heq2, hlP2, hlF2⟩ := hp2
      obtain ⟨rfl, rfl⟩ := lamN_inj heq2 (by rw [forall₂_len hF2]; simp [Spec.vars, hlP2, hlF2])
      obtain ⟨-, hF2'⟩ := forall₂_append_split hF2 (by simp [Spec.vars, hlP2])
      exact ⟨esF, _, rfl, ⟨L0, rfl⟩, hF2'⟩
    obtain ⟨⟨_, -, ⟨L', hz⟩⟩, hfields⟩ := ent_chain_inv henv hΓ₀ (fun e a h => h.2)
      (fun z ⟨L, hz⟩ D t x r h => by rw [hz] at h; exact nomatch h) fE _ X hmem' hXe
    simp only [Tok.cnil.injEq] at hz
    obtain rfl : p' = p := eq_of_mem_nodup_map hnd hp' hmem hz.2.1
    have hS1 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
        esPre ((es.drop 0).take p'.pre) :=
      forall₂_vars es p'.pre 0 esPre (by omega) (fun x i h _ hr => by
        rw [e1 _ h] at hr; rw [e2 _ h] at hr; exact hr) hFpre
    have hS2 : List.Forall₂ (fun e2 e => TmEq K e2.1 e2.2.1 e.2.1 ∧ ∀ b ∈ e2.2.2, Down K (· ∈ e.2.2) b)
        fE ((es.drop p'.pre).take p'.nf) :=
      forall₂_vars es p'.nf p'.pre fE (by omega) (fun x i h _ hr => by
        obtain ⟨⟨e', ⟨hr1, -⟩, hTy, hTm⟩, hx⟩ := hr
        rw [e1 _ h] at hr1; dsimp only at hx; rw [e2 _ h] at hx
        exact ⟨hTm.trans (TmEq.conv hTy.symm hr1), hx⟩) hfields
    exact iota_fwd_tailP henv hΓ₀ hC hvC hTr hls hls0 e0 htel htel2
      (hrelP (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS1)
        (forall₂_imp (fun _ _ h => ⟨.inl h.1, h.2⟩) hS2)) hy0

end IotaFwdP

/-- The recursor's arguments after the shared ones: the index arguments and the constructor application. -/
def RuleP.asR (p : RuleP) (ls : List VLevel) : List VExpr := p.idx.map (VExpr.instL ls) ++ [p.intro.instL ls]

section IotaBwdP
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- Backward ι, the part both recursor rows share (`iota_bwd_core`): a raw token of the ι rule's right side at the
rule's telescope entries, realizable at the rule's result type, with a finite demand `D` on the recursor's index and
major arguments, gets entries `esR` for these arguments that make any recursor row at them a token of the left side.
`Rrow` is the recursor's row at the oracle. -/
theorem iota_bwd_coreP (hP : P.Mono) {p : RuleP} (hp : p.Wf) {Rrow : Oracle → List VLevel → Tok → Prop}
    (hR : ∀ O ls, P O p.recC ls = Rrow O ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcR : E.constants p.recC = some ⟨p.uvars, Soulgem.forallTel p.recTel p.recRes⟩)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = p.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hreal : RealAt K (Obs K (rowO K P) (p.res.instL ls) σ' ρ')
      ((p.lb.instL ls).subst σ') ((p.res.instL ls).subst σ') y)
    (D : Nat → List Tok)
    (hD : ∀ i, ∀ c ∈ D i, ∃ h : i < (p.asR ls).length,
      Raw K (rowO K P) ((p.asR ls)[(p.asR ls).length - 1 - i]'(by omega)) σ' ρ' c) :
    ∃ esR : List (VExpr × VExpr × List Tok), esR.length = (p.asR ls).length ∧
      entArgs esR = (p.asR ls).map (VExpr.subst · σ') ∧
      (∀ i, ∀ c ∈ D i, Down K (entρ (entρ ρnil (es.take p.pre)) esR i) c) ∧
      List.Forall₂ (fun e S => ∀ c ∈ e.2.2, S c) esR
        ((p.asR ls).map fun a => Raw K (rowO K P) a σ' ρ') ∧
      (∀ j (hj : j < esR.length) (hj' : j < (p.asR ls).length) (T : VExpr),
        E.HasType K.U (p.tel.map (VExpr.instL ls)).reverse ((p.asR ls)[j]) T →
        TyEq K K.Γ (T.subst σ') (esR[j]).1) ∧
      (∀ j (hj : j < esR.length), K.env.HasType K.U K.Γ (esR[j]).2.1 (esR[j]).1 ∧
        ∃ hjR : j < (p.recIdx ++ [p.recMaj]).length, (esR[j]).1 =
          (((p.recIdx ++ [p.recMaj])[j]'hjR).instL ls).subst
            (entσ (entσ .id (es.take p.pre)) (esR.take j))) ∧
      (Rrow (rowO K P) ls (lamN (es.take p.pre ++ esR) y) →
        Raw K (rowO K P) (p.lb.instL ls) σ' ρ' y) := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  obtain ⟨hσ, hρ⟩ := TelRaw.ent htel
  have hcRK : K.env.constants p.recC = some ⟨p.uvars, Soulgem.forallTel p.recTel p.recRes⟩ := hv.le.constants hcR
  -- names for the pieces
  let tI := p.tel.map (VExpr.instL ls)
  let R := (p.recIdx ++ [p.recMaj]).map (VExpr.instL ls)
  let asR := p.asR ls
  let V := Spec.vars es.length 0 p.pre
  let θ := tσ .id V
  have hRl : R.length = p.nidx + 1 := by simp [R, hp.recIdxLen]
  have hasRl : asR.length = p.nidx + 1 := by simp [asR, RuleP.asR, hp.idxLen]
  -- the left side is the recursor's spine
  have hVl : V.length = p.pre := by simp [V, Spec.vars]
  have hlb : p.lb.instL ls = appN (.const p.recC ls) (V ++ asR) := by
    show (appN (.const p.recC (VLevel.params p.uvars))
      (Spec.vars (p.pre + p.nf) 0 p.pre ++ p.idx ++ [p.intro])).instL ls = _
    have hV : V = Spec.vars (p.pre + p.nf) 0 p.pre := by simp only [V, hesl]
    rw [appN_snoc, hV]
    show VExpr.app (VExpr.instL ls (appN _ _)) _ = _
    rw [instL_appN, List.map_append, vars_instL]
    show VExpr.app (appN (.const _ ((VLevel.params p.uvars).map (VLevel.inst ls))) _) _ = _
    show _ = appN _ (_ ++ (p.idx.map (VExpr.instL ls) ++ [p.intro.instL ls]))
    rw [VLevel.inst_map_id hlen, ← List.append_assoc, appN_snoc]
  -- the recursor's telescope is the shared one, then `R`
  have hrecTel : p.recTel.map (VExpr.instL ls) = (p.preTel.map (VExpr.instL ls)) ++ R := by
    simp [RuleP.recTel, R, List.map_append, List.append_assoc]
  have hpl : (p.preTel.map (VExpr.instL ls)).length = p.pre := by simp [hp.preLen]
  -- the ι context and its fit
  have hTTl := hTT.instL hls
  have hΓf : OnCtx tI.reverse (E.IsType K.U) ∧ Fits K (rowO K P) tI.reverse σ' σ' ρ' := by
    have hTy := TelTyped.isType hE hTTl trivial
    have := TelRaw.fitsR henv hΓ₀ hE hv htel (Γ0 := []) trivial hTy (fits_nil _ _ _)
    simpa using this
  -- the shared entries
  have htel' : TelRaw K (rowO K P) (p.preTel.map (VExpr.instL ls) ++ (p.fs.map (VExpr.instL ls)))
      .id ρnil es σ' ρ' := by
    rw [← List.map_append]; exact htel
  obtain ⟨σp, ρp, h1, -⟩ := TelRaw.split htel'
  rw [hpl] at h1
  obtain ⟨hσp, hρp⟩ := TelRaw.ent h1
  -- the recursor's type, closed, as a telescope
  have hrtype : (Soulgem.forallTel p.recTel p.recRes).instL ls =
      Soulgem.forallTel (p.recTel.map (VExpr.instL ls)) (p.recRes.instL ls) := by
    rw [instL_forallTel]
  have hc0 : (Soulgem.forallTel (p.recTel.map (VExpr.instL ls)) (p.recRes.instL ls)).ClosedN 0 := by
    rw [← hrtype]; exact (hE.closedC hcR).instL
  have hrtl : (p.recTel.map (VExpr.instL ls)).length = p.pre + R.length := by
    rw [hrecTel, List.length_append, hpl]
  have hspine : ∀ a (ha : a < asR.length) (hb : a < R.length), (R[a]'hb).ClosedN (p.pre + a) ∧
      E.HasType K.U tI.reverse (asR[a]'ha) ((R[a]'hb).subst (tσ θ (asR.take a))) := by
    intro a ha hb
    have hRa : (p.recTel.map (VExpr.instL ls))[p.pre + a]'(by omega) = R[a]'hb := by
      simp only [hrecTel]
      rw [List.getElem_append_right (by rw [hpl]; omega)]
      congr 1; omega
    refine ⟨?_, ?_⟩
    · have := (forallTel_closed _ _ 0 hc0).1 (p.pre + a) (by omega)
      rw [hRa, Nat.zero_add] at this; exact this
    · have hbody : E.HasType K.U tI.reverse (appN (.const p.recC ls) (V ++ asR)) (p.res.instL ls) := by
        rw [← hlb]; have := TelTyped.body hTTl; simpa [tI] using this
      have hconst : E.HasType K.U tI.reverse (.const p.recC ls)
          ((Soulgem.forallTel (p.recTel.map (VExpr.instL ls)) (p.recRes.instL ls)).subst .id) := by
        rw [subst_id, ← hrtype]; exact HasType.const hcR hls hlen
      have := hasType_appN_inv hI hE hΓf.1 (V ++ asR) _ _ _ .id (by simp [hrtl, hVl, hRl, hasRl]) hbody hconst
        (p.pre + a) (by simp [hVl]; omega) (by omega)
      have e1 : (V ++ asR)[p.pre + a]'(by simp [hVl]; omega) = asR[a]'ha := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      have e2 : (V ++ asR).take (p.pre + a) = V ++ asR.take a := by
        rw [List.take_append, List.take_of_length_le (by omega)]; congr 2; omega
      rw [e1, hRa, e2, tσ_append] at this
      exact this
  have hθσ : ∀ i < p.pre, (θ i).subst σ' = σp i := by
    intro i hi
    rw [hσ, hσp]
    exact (pre_agree (K := K) (O := rowO K P) (by omega) hi).1
  have hθρ : ∀ i < p.pre, Raw K (rowO K P) (θ i) σ' ρ' = ρp i := by
    intro i hi
    rw [hσ, hρ, hρp]
    exact (pre_agree (by omega) hi).2
  have hideal := telIdeal_of_typed henv hΓ₀ hE hv hΓf.1 hΓf.2 R asR p.pre θ σp ρp
    (by rw [hRl, hasRl]) hθσ hθρ hspine
  -- the demand: `y` stays realizable at the recursor's result type, and `D` is met
  let SsR := asR.map fun a => Raw K (rowO K P) a σ' ρ'
  let ρI := idealρ ρp SsR
  let σR := tσ σp (asR.map (VExpr.subst · σ'))
  have hargs : p.args.map (VExpr.instL ls) = V ++ asR := by
    simp only [RuleP.args, List.map_append, vars_instL, V, asR, RuleP.asR, List.append_assoc, hesl]; rfl
  have hresC : (p.recRes.instL ls).ClosedN (p.pre + R.length) := by
    have := (forallTel_closed _ _ 0 hc0).2; rwa [hrtl, Nat.zero_add] at this
  have hagree : ∀ i < p.pre + R.length,
      (tσ .id (V ++ asR) i).subst σ' = σR i ∧ Raw K (rowO K P) (tσ .id (V ++ asR) i) σ' ρ' = ρI i := fun i hi =>
    tσ_append_agree (fun i h => hθσ i (by omega)) (fun i h => hθρ i (by omega)) (by omega)
  have hres : (p.res.instL ls).subst σ' = (p.recRes.instL ls).subst σR := by
    rw [p.res_eq hp ls, hargs, subst_subst]
    exact subst_congr_closed hresC fun i hi => (hagree i hi).1
  have hreal1 : RealAt K (Down K (Raw K (rowO K P) (p.recRes.instL ls) σR ρI))
      ((p.lb.instL ls).subst σ') ((p.recRes.instL ls).subst σR) y := by
    rw [← hres]
    refine RealAt.mono (fun τ hτ => Down.mono (fun τ' h' => ?_) hτ) y hreal
    rw [p.res_eq hp ls, hargs, Raw_subst] at h'
    exact Raw_closed hresC (fun i hi => (hagree i hi).1) (fun i hi => (hagree i hi).2) τ' h'
  obtain ⟨L, hL, hrL⟩ := RealAt.finite y hreal1
  obtain ⟨F', hF', hLF⟩ := cont_list henv hΓ₀ (fun τ hτ => Raw_cont henv hΓ₀ _ σR ρI τ hτ) L hL
  let F : Nat → List Tok := fun i => F' i ++ D i
  have hFd : ∀ i, ∀ c ∈ F i, ρI i c := by
    intro i c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hF' i c hc
    · obtain ⟨hi, hr⟩ := hD i c hc
      have hi' : i < SsR.length := by simp only [SsR, List.length_map]; exact hi
      have : ρI i = Raw K (rowO K P) (asR[asR.length - 1 - i]'(by omega)) σ' ρ' := by
        simp only [ρI, idealρ_apply, SsR, List.getElem_reverse, List.getElem_map, List.length_map]
        exact dif_pos hi
      rw [this]; exact hr
  obtain ⟨G, hG, H⟩ := telRaw_cover henv hΓ₀ hideal F hFd
  obtain ⟨esR, σR', ρR, htelR, hts, hSs, hFR⟩ := H ρp (fun i c hc => Down.self (hG i c hc))
  obtain ⟨hσR, hρR⟩ := TelRaw.ent htelR
  rw [entσ_eq_tσ, hts] at hσR
  subst hσR
  have hRlen : esR.length = R.length := TelRaw.length_eq htelR
  -- the recursor's whole telescope
  have htelF : TelRaw K (rowO K P) (p.recTel.map (VExpr.instL ls)) .id ρnil (es.take p.pre ++ esR) σR ρR := by
    rw [hrecTel]; exact TelRaw.append h1 htelR
  have hargsF : entArgs (es.take p.pre ++ esR) = (V ++ asR).map (VExpr.subst · σ') := by
    rw [entArgs, List.map_append, List.map_append]
    congr 1
    · refine List.ext_getElem (by simp [hVl]; omega) fun i h h' => ?_
      simp only [List.getElem_map, List.getElem_take]
      have hi : i < p.pre := by simp at h; omega
      simp only [V, Spec.vars, List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [hσ, var_entσ (by omega)]
  -- the token stays realizable at the recursor's result type in the entries' final environment
  have hyR : RealAt K (Obs K (rowO K P) (p.recRes.instL ls) σR ρR)
      (appN (.const p.recC ls) (entArgs (es.take p.pre ++ esR))) ((p.recRes.instL ls).subst σR) y := by
    have hm : (p.lb.instL ls).subst σ' = appN (.const p.recC ls) (entArgs (es.take p.pre ++ esR)) := by
      rw [hlb, subst_appN, hargsF]; rfl
    rw [← hm]
    refine RealAt.mono (fun τ hτ => ?_) y hrL
    exact Obs_mono henv hΓ₀ (fun i c hc => hFR i c (List.mem_append_left _ hc)) (hLF τ hτ)
  obtain ⟨u, hu⟩ := hE.constWF hcR
  have hT' : E.IsDefEq K.U [] (Soulgem.forallTel (p.recTel.map (VExpr.instL ls)) (p.recRes.instL ls))
      (Soulgem.forallTel (p.recTel.map (VExpr.instL ls)) (p.recRes.instL ls)) (.sort (u.inst ls)) := by
    have := hu.instL hls; rw [hrtype] at this; exact this
  have hm' : K.env.HasType K.U K.Γ (.const p.recC ls)
      (Soulgem.forallTel (p.recTel.map (VExpr.instL ls)) (p.recRes.instL ls)) := by
    rw [← hrtype]; exact HasType.const hcRK hls hlen
  have hrow := real_lamN_closed henv hΓ₀ hE hv hT' hm' htelF hyR
  have hasRl' : esR.length = asR.length := by rw [hRlen, hRl, hasRl]
  refine ⟨esR, hasRl', hts, fun i c hc => ?_, hSs, fun j hj hj' T hT => ?_, fun j hj => ?_, fun hrr => ?_⟩
  · rw [← hρp, ← hρR]; exact hFR i c (List.mem_append_right _ hc)
  · -- the type of an index argument: any type the rule's context gives it is the entry's, up to conversion
    have hspj := (hspine j hj' (by omega)).2
    obtain ⟨u, hd⟩ := hI.uniq hE hΓf.1 hT hspj
    have hd' := subst_defeq henv hΓ₀ hΓf.2 (hd.mono hv.le)
    have hcl := (hspine j hj' (by omega)).1
    have hent := TelRaw.entry_type htelR j hj (by omega)
    have hag : ∀ i < p.pre + j, (tσ θ (asR.take j) i).subst σ' = entσ σp (esR.take j) i := by
      intro i hi
      have := (tσ_append_agree (K := K) (O := rowO K P) (V := V) (as := asR.take j) (σ' := σ') (σp := σp) (ρ' := ρ')
        (ρp := ρp) (fun i h => hθσ i (by omega)) (fun i h => hθρ i (by omega)) (i := i)
        (by simp [hVl]; omega)).1
      rw [tσ_append] at this
      have ht : entArgs (esR.take j) = (asR.map (VExpr.subst · σ')).take j := by
        rw [← hts]; simp [entArgs, List.map_take]
      show (tσ (tσ .id V) (asR.take j) i).subst σ' = _
      rw [this, entσ_eq_tσ, ht, List.map_take]
    have hA : ((R[j]'(by omega)).subst (tσ θ (asR.take j))).subst σ' =
        (R[j]'(by omega)).subst (entσ σp (esR.take j)) := by
      rw [subst_subst]; exact subst_congr_closed hcl hag
    rw [hA] at hd'
    rw [hent]
    exact .inr (.one hd')
  · have hjR : j < (p.recIdx ++ [p.recMaj]).length := by
      have := hRlen; simp only [R, List.length_map] at this; omega
    refine ⟨Soulgem.Spec.SBlock.TelRaw.entry_typed htelR j hj, hjR, ?_⟩
    have h := TelRaw.entry_type htelR j hj (by omega)
    rw [h, hσp]
    simp only [R, List.getElem_map]
  · have hrowO : rowO K P p.recC ls (lamN (es.take p.pre ++ esR) y) := by
      rw [rowO_fix hP]
      refine ⟨⟨ls, hls, lvs_refl ls, ?_⟩, _, hcRK, ?_⟩
      · rw [hR]; exact hrr
      · show RealAt K (Obs K _ ((Soulgem.forallTel p.recTel p.recRes).instL ls) .id _) _
          ((Soulgem.forallTel p.recTel p.recRes).instL ls) _
        rw [hrtype]; exact hrow
    -- the left side's raw token
    rw [hlb]
    refine (raw_appN _ _ _).2 ⟨es.take p.pre ++ esR, hrowO, forall₂_append_intro ?_ ?_⟩
    · refine forall₂_of_get (by simp [hVl]; omega) fun i h h' => ?_
      have hi : i < p.pre := by simp at h; omega
      have ha : V[i]'h' = Spec.var es.length i := by simp [V, Spec.vars]
      rw [ha]
      exact var_ent_read hσ hρ (by omega) (by rw [List.getElem_take])
    · refine forall₂_of_get (by rw [hRlen, hRl, hasRl]) fun i h h' => ?_
      have ht := List.getElem_of_eq hts (by simpa [entArgs] using h)
      simp only [entArgs, List.getElem_map] at ht
      have hs := forall₂_getElem hSs i h (by simpa [SsR] using h')
      simp only [List.getElem_map] at hs
      exact ⟨Or.inl ht, fun c hc => Down.self (hs c hc)⟩

/-- Backward ι (M0), from the constructor chain of the rule's field entries (`hchain`). -/
theorem iota_bwdP (hP : P.Mono) {p : RuleP} (hp : p.Wf) {ps : List RuleP} (hmem : p ∈ ps)
    (hR : ∀ O ls, P O p.recC ls = recRowP K ps O ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcR : E.constants p.recC = some ⟨p.uvars, Soulgem.forallTel p.recTel p.recRes⟩)
    (hTT : TelTyped E p.uvars [] p.tel p.lb p.res)
    {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = p.uvars)
    {es : List (VExpr × VExpr × List Tok)} {σ' : Subst} {ρ' : SEnv} {y : Tok}
    (htel : TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ')
    (hch : Obs K (rowO K P) (p.intro.instL ls) σ' ρ'
      (mkChain (es.drop p.pre) (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))))
    (hy : Raw K (rowO K P) (p.rhs.instL ls) σ' ρ' y)
    (hreal : RealAt K (Obs K (rowO K P) (p.res.instL ls) σ' ρ')
      ((p.lb.instL ls).subst σ') ((p.res.instL ls).subst σ') y) :
    Raw K (rowO K P) (p.lb.instL ls) σ' ρ' y := by
  have hesl : es.length = p.pre + p.nf := by
    rw [TelRaw.length_eq htel, List.length_map]; exact p.tel_length hp
  have hAl : (p.asR ls).length = p.nidx + 1 := by simp [RuleP.asR, hp.idxLen]
  let chain := mkChain (es.drop p.pre) (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))
  obtain ⟨xs, hxs, hxe⟩ := hch
  obtain ⟨esR, hlenR, hts, hFR, hSs, -, -, hclose⟩ := iota_bwd_coreP henv hΓ₀ hP hp hR hE hI hv hcR hTT hls hlen
    htel hreal (fun i => if i = 0 then xs else []) (by
      intro i c hc
      by_cases h0 : i = 0
      · subst h0
        refine ⟨by omega, ?_⟩
        have := hxs c (by simpa using hc)
        simpa [RuleP.asR] using this
      · simp [h0] at hc)
  refine hclose ⟨p, hmem, ?_⟩
  have hne : esR ≠ [] := by intro h; rw [h] at hlenR; simp at hlenR; omega
  have hlast : esR = esR.dropLast ++ [esR.getLast hne] := (List.dropLast_concat_getLast hne).symm
  have hEnt : Ent K (esR.getLast hne).2.2 chain := by
    refine Ent.trans henv hΓ₀ (fun b hb => ?_) hxe
    obtain ⟨x, hx, he⟩ := hFR 0 b (by simpa using hb)
    refine Ent.weaken (fun c hc => ?_) he
    have := hx c hc
    rw [entρ_apply, dif_pos (by omega)] at this
    simpa [List.getElem_reverse, List.getLast_eq_getElem] using this
  refine ⟨es.take p.pre, esR.dropLast, esR.getLast hne, es.drop p.pre, y, σ', ρ', ?_, ?_, ?_, ?_, hEnt, hy⟩
  · rw [List.append_assoc, ← hlast]
  · simp [hp.preLen]; omega
  · simp [hlenR, hAl]
  · rw [List.take_append_drop]; exact htel

end IotaBwdP

section IotaSoundP
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- A nested rule's soundness (M0), from its presentation, the rows of its recursor and constructor, and the chain of
its constructor application (`hchain`). -/
theorem iota_soundP (hP : P.Mono) {p : RuleP} (hp : p.Wf) {ps : List RuleP} (hmem : p ∈ ps)
    (hnd : (ps.map (·.ctorC)).Nodup) (hsame : ∀ p' ∈ ps, p'.pre = p.pre ∧ p'.nidx = p.nidx)
    (hCq : ∀ O ls, P O p.ctorC ls = ctorRowG p.ctorI p.ctorC p.introPar.length p.nf ls)
    (hR : ∀ O ls, P O p.recC ls = recRowP K ps O ls)
    {E : VEnv} (hE : E.Ordered) (hI : E.InjChain) (hv : Valid K (rowO K P) E)
    (hcR : E.constants p.recC = some ⟨p.uvars, Soulgem.forallTel p.recTel p.recRes⟩)
    (hchain : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) → ls.length = p.uvars →
      ∀ {es σ' ρ'}, TelRaw K (rowO K P) (p.tel.map (VExpr.instL ls)) .id ρnil es σ' ρ' →
        Obs K (rowO K P) (p.intro.instL ls) σ' ρ'
          (mkChain (es.drop p.pre) (.cnil p.ctorI p.ctorC (p.ctorLs.map (VLevel.inst ls)))))
    (hEK : E ≤ K.env) (hwf : p.df.WF E) (hdf : K.env.defeqs p.df) :
    DefeqSound K (rowO K P) p.df := by
  have hL : TelTyped E p.uvars [] p.tel p.lb p.res := telTyped_of_hasType hI hE trivial hwf.1
  have hRt : TelTyped E p.uvars [] p.tel p.rhs p.res := telTyped_of_hasType hI hE trivial hwf.2
  intro E' hE' hv' hle' hwf' ls' hls' hlen'
  refine defeqSound_tel (O := rowO K P) (tel := p.tel) (lb := p.lb) (rb := p.rhs) (res := p.res)
    henv hΓ₀ ⟨rfl, rfl, rfl⟩ hdf (TelTyped.mono hEK hL) ?_ ?_ hE' hv' hle' hwf' hls' hlen'
  · intro ls hls hlen es σ' ρ' y htel hy
    exact iota_fwdP henv hΓ₀ hP hp hmem hnd hsame hCq hR hE hv hRt hls hlen htel hy
  · intro ls hls hlen es σ' ρ' y htel hy hreal
    exact Down.self (iota_bwdP henv hΓ₀ hP hp hmem hR hE hI hv hcR hL hls hlen htel
      (hchain hls hlen htel) hy hreal)

end IotaSoundP

end Glued
end VEnv
#print axioms Lean4Lean.VEnv.Glued.iota_soundP
end Lean4Lean
