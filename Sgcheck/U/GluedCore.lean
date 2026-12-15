import Sgcheck.U.GluedRows
import Soulgem.CoreDecls
import Soulgem.CoreModel
import Sgcheck.U.Infer

/-! # Core rows (blueprint layer 5c)

The rows of the core constants every `CheckEnvK` environment starts from (`baseU`), and soundness of their
four ι equations. Eq.rec, Iff.rec and Quot.lift pass their minor premise's observation through; Quot and
Quot.mk build the head and constructor chain the Quot.lift row reads; every other core constant has no rows.
Each equation is checked in one direction from the left side's row and in the other by building the row
token from the right side's observation, which passes the row filter because the right side is realizable
at the equation's type (`real_lamN_inv`). -/

namespace Lean4Lean.VEnv.EtaTyped
open Lean4Lean VExpr Soulgem Lean4Lean.VEnv.Infer Lean4Lean.VEnv.Glued

/-- Arguments `ts` typed one after another against the binders of `tel`, `σ` the substitution so far. -/
inductive TelArgs (E : VEnv) (U : Nat) (Γ : List VExpr) :
    List VExpr → Subst → List VExpr → Subst → Prop where
  | nil {σ : Subst} : TelArgs E U Γ [] σ [] σ
  | cons {A : VExpr} {tel : List VExpr} {σ σ' : Subst} {t : VExpr} {ts : List VExpr} :
      E.HasType U Γ t (A.subst σ) → TelArgs E U Γ tel (σ.cons t) ts σ' →
      TelArgs E U Γ (A :: tel) σ (t :: ts) σ'

variable {E : VEnv} {U : Nat} {Γ : List VExpr}

theorem hasType_appN_tel {f res : VExpr} {tel : List VExpr} {σ σ' : Subst} {ts : List VExpr}
    (htel : TelArgs E U Γ tel σ ts σ') :
    E.HasType U Γ f ((forallTel tel res).subst σ) → E.HasType U Γ (appN f ts) (res.subst σ') := by
  induction htel generalizing f with
  | nil => exact id
  | @cons A tel σ σ' t ts ht _ ih =>
    intro hf
    have h := IsDefEq.appDF hf ht
    rw [inst_subst_lift] at h
    exact ih h

theorem defeq_appN_tel {f f' res : VExpr} {tel : List VExpr} {σ σ' : Subst} {ts : List VExpr}
    (htel : TelArgs E U Γ tel σ ts σ') :
    E.IsDefEq U Γ f f' ((forallTel tel res).subst σ) →
    E.IsDefEq U Γ (appN f ts) (appN f' ts) (res.subst σ') := by
  induction htel generalizing f f' with
  | nil => exact id
  | @cons A tel σ σ' t ts ht _ ih =>
    intro hf
    have h := IsDefEq.appDF hf ht
    rw [inst_subst_lift] at h
    exact ih h

variable (henv : E.Ordered)
include henv

theorem beta_substW {σ : Subst} {A M B t : VExpr} {u : VLevel} {Γ0 : List VExpr}
    (hΓ : OnCtx Γ (E.IsType U))
    (W : Ctx.SubstEq E U Γ σ σ Γ0) (hA : E.HasType U Γ0 A (.sort u))
    (hM : E.HasType U (A :: Γ0) M B) (ht : E.HasType U Γ t (A.subst σ)) :
    E.IsDefEq U Γ (M.subst (σ.cons t)) (.app ((VExpr.lam A M).subst σ) t) (B.subst (σ.cons t)) := by
  have eA := hA.substDF henv W.wf hΓ W
  have W' := W.lift henv hA
  have c2 : OnCtx (A.subst σ :: Γ) (E.IsType U) := by
    unfold OnCtx; exact ⟨hΓ, _, eA.hasType.1⟩
  have hβ := IsDefEq.beta (hM.substDF henv W'.wf c2 W') ht
  rw [inst_subst_lift, inst_subst_lift] at hβ
  exact hβ.symm

/-- A λ-telescope applied to its arguments β-reduces to its substituted body. -/
theorem beta_tel {b res : VExpr} {tel Γ0 : List VExpr} {σ σ' : Subst} {ts : List VExpr}
    (hΓ : OnCtx Γ (E.IsType U)) (htel : TelArgs E U Γ tel σ ts σ') :
    Ctx.SubstEq E U Γ σ σ Γ0 → TelTyped E U Γ0 tel b res →
    E.IsDefEq U Γ (appN ((lamTelE tel b).subst σ) ts) (b.subst σ') (res.subst σ') := by
  induction htel generalizing Γ0 with
  | nil => exact fun W hb => (show E.HasType U Γ0 b res from hb).substDF henv W.wf hΓ W
  | @cons A tel σ σ' t ts ht _ ih =>
    intro W hT
    obtain ⟨⟨u, hA⟩, hT⟩ := hT
    have β := beta_substW henv hΓ W hA hT.hasType ht
    exact (defeq_appN_tel ‹_› β.symm).trans (ih (.cons W hA ht) hT)

end Lean4Lean.VEnv.EtaTyped

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Core Lean4Lean.VEnv.Infer

/-- The empty semantic environment, which the row filter and closed terms use. -/
abbrev ρnil : SEnv := fun _ _ => False

theorem instL_lamTelE (ls : List VLevel) : ∀ (tel : List VExpr) (b : VExpr),
    (lamTelE tel b).instL ls = lamTelE (tel.map (VExpr.instL ls)) (b.instL ls)
  | [], _ => rfl
  | A :: tel, b => congrArg (VExpr.lam (A.instL ls)) (instL_lamTelE ls tel b)

theorem instL_forallTel (ls : List VLevel) : ∀ (tel : List VExpr) (b : VExpr),
    (forallTel tel b).instL ls = forallTel (tel.map (VExpr.instL ls)) (b.instL ls)
  | [], _ => rfl
  | A :: tel, b => congrArg (VExpr.forallE (A.instL ls)) (instL_forallTel ls tel b)

theorem lamN_inj : ∀ {es es' : List (VExpr × VExpr × List Tok)} {y y' : Tok},
    lamN es y = lamN es' y' → es.length = es'.length → es = es' ∧ y = y'
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | [], _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, hl => by simp at hl
  | (D, t, x) :: es, (D', t', x') :: es', _, _, h, hl => by
    simp only [lamN, Tok.lam.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := lamN_inj h (Nat.succ.inj hl)
    exact ⟨rfl, rfl⟩

theorem TelRaw.append {K : Base} {O : Oracle} {tel1 tel2 : List VExpr} {σ σ' σ'' : Subst}
    {ρ ρ' ρ'' : SEnv} {es1 es2 : List (VExpr × VExpr × List Tok)} (h1 : TelRaw K O tel1 σ ρ es1 σ' ρ')
    (h2 : TelRaw K O tel2 σ' ρ' es2 σ'' ρ'') : TelRaw K O (tel1 ++ tel2) σ ρ (es1 ++ es2) σ'' ρ'' := by
  induction h1 with
  | nil => exact h2
  | cons ht hx _ ih => exact .cons ht hx (ih h2)

/-- The typing part of a `TelRaw` is a `TelArgs` over the entries' terms. -/
theorem TelRaw.toArgs {K : Base} {O : Oracle} {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv}
    {es : List (VExpr × VExpr × List Tok)} (h : TelRaw K O tel σ ρ es σ' ρ') :
    EtaTyped.TelArgs K.env K.U K.Γ tel σ (entArgs es) σ' := by
  induction h with
  | nil => exact .nil
  | cons ht _ _ ih => exact .cons ht ih

/-- Arguments typed along a telescope type an application spine. -/
theorem hasType_appN_tel {K : Base} {O : Oracle} {f res : VExpr} {tel : List VExpr} {σ σ' : Subst}
    {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)} (htel : TelRaw K O tel σ ρ es σ' ρ') :
    K.env.HasType K.U K.Γ f ((forallTel tel res).subst σ) →
    K.env.HasType K.U K.Γ (appN f (es.map (·.2.1))) (res.subst σ') :=
  EtaTyped.hasType_appN_tel htel.toArgs


/-- A constant's typing in the form `hasType_appN_tel` takes. -/
theorem hasType_const_tel {K : Base} {c : Name} {ci : VConstant} {ls : List VLevel} {tel : List VExpr}
    {res : VExpr} (hc : K.env.constants c = some ci) (hty : ci.type = forallTel tel res)
    (hls : ∀ l ∈ ls, l.WF K.U) (hlen : ls.length = ci.uvars) :
    K.env.HasType K.U K.Γ (.const c ls) ((forallTel (tel.map (VExpr.instL ls)) (res.instL ls)).subst .id) := by
  rw [subst_id, ← instL_forallTel, ← hty]
  exact .constDF hc hls hls hlen (lvs_refl ls)

/-- Defeq functions applied to the arguments of a telescope. -/
theorem defeq_appN_tel {K : Base} {O : Oracle} {f f' res : VExpr} {tel : List VExpr} {σ σ' : Subst}
    {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)} (htel : TelRaw K O tel σ ρ es σ' ρ') :
    K.env.IsDefEq K.U K.Γ f f' ((forallTel tel res).subst σ) →
    K.env.IsDefEq K.U K.Γ (appN f (entArgs es)) (appN f' (entArgs es)) (res.subst σ') :=
  EtaTyped.defeq_appN_tel htel.toArgs


/-- `real_lamN` for a closed telescope. -/
theorem real_lamN_id {K : Base} {O : Oracle} {res m : VExpr} {y : Tok} {tel : List VExpr} {σ' : Subst}
    {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)} (htel : TelRaw K O tel .id ρ es σ' ρ')
    (h : RealAt K (Obs K O res σ' ρ') (appN m (entArgs es)) (res.subst σ') y) :
    RealAt K (Obs K O (forallTel tel res) .id ρ) m (forallTel tel res) (lamN es y) := by
  have := real_lamN (m := m) htel h
  rwa [subst_id] at this

section Inv
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The converse of `real_lamN`: a curried token realizable for a typed `m` at a telescope type is, applied to
the arguments it records, realizable at the result. -/
theorem real_lamN_inv {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {res : VExpr} {y : Tok}
    {tel Γ0 : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)}
    (htel : TelRaw K O tel σ ρ es σ' ρ') : ∀ {m : VExpr},
    OnCtx Γ0 (E.IsType K.U) → E.IsType K.U Γ0 (forallTel tel res) → Fits K O Γ0 σ σ ρ →
    K.env.HasType K.U K.Γ m ((forallTel tel res).subst σ) →
    RealAt K (Obs K O (forallTel tel res) σ ρ) m ((forallTel tel res).subst σ) (lamN es y) →
    RealAt K (Obs K O res σ' ρ') (appN m (entArgs es)) (res.subst σ') y := by
  induction htel generalizing Γ0 with
  | nil => exact fun _ _ _ _ h => h
  | @cons A tel σ σ' ρ ρ' t x es ht hx _ ih =>
    intro m hΓ hT hf hm h
    obtain ⟨⟨u, hA⟩, ⟨v, hB⟩⟩ := IsType.forallE_inv hE hT
    have hAK : K.env.HasType K.U Γ0 A (.sort u) := hA.mono hv.le
    have hBK : K.env.HasType K.U (A :: Γ0) (forallTel tel res) (.sort v) := hB.mono hv.le
    have hΓ' : OnCtx (A :: Γ0) (E.IsType K.U) := ⟨hΓ, u, hA⟩
    have sA : Sound K O Γ0 A A (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hA)
    have sB : Sound K O (A :: Γ0) (forallTel tel res) (forallTel tel res) (.sort v) :=
      sound henv hΓ₀ hv (IsDefEq.strong hE hΓ' hB)
    have hxr : ∀ b ∈ x, RealAt K (Obs K O A σ ρ) t (A.subst σ) b := (realAtL_iff x).1 hx
    have hf' : Fits K O (A :: Γ0) (σ.cons t) (σ.cons t) (ρ.cons (· ∈ x)) :=
      Fits.cons' henv hΓ₀ hf hAK sA ht hxr
    have hmt : K.env.HasType K.U K.Γ (.app m t) ((forallTel tel res).subst (σ.cons t)) := by
      have := IsDefEq.appDF hm ht; rwa [inst_subst_lift] at this
    refine ih hΓ' ⟨v, hB⟩ hf' hmt ?_
    unfold lamN RealAt at h
    obtain ⟨_, C, h2⟩ := h
    obtain ⟨y0, hy0⟩ := RealAt.nonempty _ h2
    obtain ⟨t0, _, _, eD0, et0, eC0, _, _, ht0, _, _⟩ := obs_pi_cod hy0
    have e0 : K.env.IsDefEq K.U K.Γ t0 t (A.subst σ) := (tm_defeq et0 ht0 eD0).symm
    have W : Ctx.SubstEq K.env K.U K.Γ (σ.cons t0) (σ.cons t) (A :: Γ0) := .cons hf.sub12 hAK e0
    have eB := hBK.substDF henv W.wf hΓ₀ W
    refine RealAt.move (fun y' hy' => ?_) (sB.tyReal hf') (eC0.trans (.inr (.one eB))) hmt _ h2
    obtain ⟨t', x', y'', eD, et, _, hx', le, ht', _, hy''⟩ := obs_pi_cod hy'
    have e : K.env.IsDefEq K.U K.Γ t t' (A.subst σ) := tm_defeq et ht' eD
    have hf2 : Fits K O (A :: Γ0) (σ.cons t') (σ.cons t) (ρ.cons (· ∈ x)) :=
      (Fits.cons' henv hΓ₀ hf hAK sA e hxr).swap
    have H : ∀ i b, (ρ.cons (· ∈ x')) i b → Down K ((ρ.cons (· ∈ x)) i) b := fun i b hb =>
      match i, hb with
      | 0, hb => ⟨x, fun _ h => h, hx' b hb⟩
      | _ + 1, hb => Down.self hb
    have hD := Down.down henv hΓ₀ (Down.mono (fun b hb => Raw_mono henv hΓ₀ _ _ _ _ H b hb) hy'')
    have hO : Obs K O (forallTel tel res) (σ.cons t') (ρ.cons (· ∈ x)) y' := Down.of_le henv hΓ₀ le hD
    exact ((sB _ _ _ hf2).1 y').1 hO

/-- The context a telescope's arguments reach, with its fit. -/
theorem TelRaw.fits {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {res : VExpr}
    {tel Γ0 : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)}
    (htel : TelRaw K O tel σ ρ es σ' ρ') :
    OnCtx Γ0 (E.IsType K.U) → E.IsType K.U Γ0 (forallTel tel res) → Fits K O Γ0 σ σ ρ →
    ∃ Γ1, OnCtx Γ1 (E.IsType K.U) ∧ E.IsType K.U Γ1 res ∧ Fits K O Γ1 σ' σ' ρ' := by
  induction htel generalizing Γ0 with
  | nil => exact fun hΓ hT hf => ⟨_, hΓ, hT, hf⟩
  | @cons A tel σ σ' ρ ρ' t x es ht hx _ ih =>
    intro hΓ hT hf
    obtain ⟨⟨u, hA⟩, ⟨v, hB⟩⟩ := IsType.forallE_inv hE hT
    have sA : Sound K O Γ0 A A (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hA)
    have hΓ' : OnCtx (A :: Γ0) (E.IsType K.U) := ⟨hΓ, u, hA⟩
    exact ih hΓ' ⟨v, hB⟩ (Fits.cons' henv hΓ₀ hf (hA.mono hv.le) sA ht ((realAtL_iff x).1 hx))

/-- β for a substituted abstraction, from a substitution into its context. -/
theorem beta_substW {Γ : List VExpr} {σ : Subst} {A M B t : VExpr} {u : VLevel}
    (W : Ctx.SubstEq K.env K.U K.Γ σ σ Γ) (hA : K.env.HasType K.U Γ A (.sort u))
    (hM : K.env.HasType K.U (A :: Γ) M B) (ht : K.env.HasType K.U K.Γ t (A.subst σ)) :
    K.env.IsDefEq K.U K.Γ (M.subst (σ.cons t)) (.app ((VExpr.lam A M).subst σ) t) (B.subst (σ.cons t)) :=
  EtaTyped.beta_substW henv hΓ₀ W hA hM ht


/-- A λ-telescope applied to the arguments a telescope records β-reduces to its substituted body. -/
theorem beta_tel {b res : VExpr} {tel Γ0 : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv}
    {es : List (VExpr × VExpr × List Tok)} (htel : TelRaw K O tel σ ρ es σ' ρ') :
    Ctx.SubstEq K.env K.U K.Γ σ σ Γ0 → TelTyped K.env K.U Γ0 tel b res →
    K.env.IsDefEq K.U K.Γ (appN ((lamTelE tel b).subst σ) (entArgs es)) (b.subst σ') (res.subst σ') :=
  EtaTyped.beta_tel henv hΓ₀ htel.toArgs


/-- A declared equation between two λ-telescopes over one telescope is sound once each body's observations
are entailed by the other's, the backward direction assuming the right body's token is realizable at the
result type. -/
theorem defeqSound_tel {df : VDefEq} {tel : List VExpr} {lb rb res : VExpr}
    (heq : df.lhs = lamTelE tel lb ∧ df.rhs = lamTelE tel rb ∧ df.type = forallTel tel res)
    (hdf : K.env.defeqs df) (hT : TelTyped K.env df.uvars [] tel lb res)
    (fwd : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) → ls.length = df.uvars →
      ∀ {es σ' ρ' y}, TelRaw K O (tel.map (VExpr.instL ls)) .id ρnil es σ' ρ' →
        Raw K O (lb.instL ls) σ' ρ' y → Obs K O (rb.instL ls) σ' ρ' y)
    (bwd : ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) → ls.length = df.uvars →
      ∀ {es σ' ρ' y}, TelRaw K O (tel.map (VExpr.instL ls)) .id ρnil es σ' ρ' →
        Raw K O (rb.instL ls) σ' ρ' y →
        RealAt K (Obs K O (res.instL ls) σ' ρ') ((lb.instL ls).subst σ') ((res.instL ls).subst σ') y →
        Obs K O (lb.instL ls) σ' ρ' y) :
    DefeqSound K O df := by
  intro E hE hv _ ⟨hl, hr⟩ ls hls hlen σ₁ σ₂ ρ
  obtain ⟨e1, e2, e3⟩ := heq
  have hcl := (IsDefEq.closedN hE hl trivial).instL (ls := ls)
  have hcr := (IsDefEq.closedN hE hr trivial).instL (ls := ls)
  refine eqv_of henv hΓ₀ (fun τ hτ => ?_) (fun τ hτ => ?_)
  · have hτ0 : Raw K O (df.lhs.instL ls) .id ρnil τ := Raw_closed0 hcl hτ
    rw [e1, instL_lamTelE] at hτ0
    obtain ⟨es, σ', ρ', y, rfl, htel, hy⟩ := (raw_lamTel _ _ _ _ _).1 hτ0
    refine Down.lamN es (fun y' hy' => ?_) (fwd hls hlen htel hy)
    have h : Raw K O (df.rhs.instL ls) .id ρnil (lamN es y') := by
      rw [e2, instL_lamTelE]; exact (raw_lamTel _ _ _ _ _).2 ⟨es, σ', ρ', y', rfl, htel, hy'⟩
    exact Raw_closed0 hcr h
  · have hτ0 : Raw K O (df.rhs.instL ls) .id ρnil τ := Raw_closed0 hcr hτ
    have hreal := real_closed henv hΓ₀ hE hv (hr.instL hls) .id ρnil τ hτ0
    rw [subst_id, subst_id] at hreal
    have hnil : OnCtx ([] : List VExpr) (E.IsType K.U) := trivial
    have hTT := IsDefEq.isType hE hnil (hr.instL hls)
    obtain ⟨w, hTy⟩ := hTT
    have eK : K.env.IsDefEq K.U K.Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls) :=
      IsDefEq.extra (Γ := K.Γ) hdf hls hlen
    have hreal2 := RealAt.conv τ (tyReal_closed henv hΓ₀ hE hv hTy .id ρnil) eK.symm hreal
    have hm := eK.hasType.1
    rw [e1, e3, instL_lamTelE, instL_forallTel] at hreal2 hm
    rw [e3, instL_forallTel] at hTy
    rw [e2, instL_lamTelE] at hτ0
    obtain ⟨es, σ', ρ', y, rfl, htel, hy⟩ := (raw_lamTel _ _ _ _ _).1 hτ0
    have hyr := real_lamN_inv henv hΓ₀ hE hv htel hnil ⟨w, hTy⟩ (fits_nil _ _ _)
      (by rw [subst_id]; exact hm) (by rw [subst_id]; exact hreal2)
    have hb := beta_tel henv hΓ₀ (b := lb.instL ls) (res := res.instL ls) (Γ0 := []) htel .nil (hT.instL hls)
    rw [subst_id] at hb
    obtain ⟨Γ1, hΓ1, ⟨w1, hres⟩, hf1⟩ := TelRaw.fits henv hΓ₀ hE hv htel hnil ⟨w, hTy⟩ (fits_nil _ _ _)
    have TR := Sound.tyReal (sound henv hΓ₀ hv (IsDefEq.strong hE hΓ1 hres)) hf1
    refine Down.lamN es (fun y' hy' => ?_) (bwd hls hlen htel hy (RealAt.conv y TR hb hyr))
    have h : Raw K O (df.lhs.instL ls) .id ρnil (lamN es y') := by
      rw [e1, instL_lamTelE]; exact (raw_lamTel _ _ _ _ _).2 ⟨es, σ', ρ', y', rfl, htel, hy'⟩
    exact Raw_closed0 hcl h

end Inv

/-! ## Proofs and function tokens -/

theorem nil_of_ent_nil {K : Base} : {x : List Tok} → (∀ b ∈ x, Ent K [] b) → x = []
  | [], _ => rfl
  | b :: _, h => absurd (h b (.head _)) (Ent.nil_false _)

/-- A function token entailed by a list: some function token of the list at a converting argument. -/
theorem Ent.lam_pick {K : Base} {L : List Tok} {D t : VExpr} {x : List Tok} {y : Tok}
    (h : Ent K L (.lam D t x y)) :
    ∃ D' t' x' y', .lam D' t' x' y' ∈ L ∧ TyEq K K.Γ D D' ∧ TmEq K D t t' := by
  cases h with
  | lam hj e =>
    cases hj with
    | nil => exact absurd e (Ent.nil_false _)
    | cons hm e1 e2 _ _ => exact ⟨_, _, _, _, hm, e1, e2⟩

/-- Inversion of entailment of a constructor-field token: some chain of `x` has the same field, and the
target's field observations lie below the joined fields of such chains. -/
theorem Ent.carg_inv {K : Base} {x : List Tok} {D t : VExpr} {xin : List Tok} {r : Tok}
    (h : Ent K x (.carg D t xin r)) (P : Tok → Prop)
    (H : ∀ D' t' x' r', .carg D' t' x' r' ∈ x → TyEq K K.Γ D D' → TmEq K D t t' → ∀ b ∈ x', P b) :
    (∃ D' t' x' r', .carg D' t' x' r' ∈ x ∧ TyEq K K.Γ D D' ∧ TmEq K D t t') ∧
      ∃ X, (∀ b ∈ X, P b) ∧ ∀ b ∈ xin, Ent K X b := by
  cases h with
  | carg hj e1 e2 =>
    refine ⟨?_, _, ?_, e1⟩
    · cases hj with
      | nil => exact absurd e2 (Ent.nil_false _)
      | cons hm f1 f2 _ => exact ⟨_, _, _, _, hm, f1, f2⟩
    · clear e1 e2
      induction hj with
      | nil => intro b hb; exact (List.not_mem_nil hb).elim
      | cons hm f1 f2 _ ih =>
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact H _ _ _ _ hm f1 f2 b hb
        · exact ih H b hb

/-- Tokens realizable at `Prop` stay so below a list (no function token is). -/
theorem RealAt.down_prop {K : Base} {x : List Tok} {τ : Tok} (h : Ent K x τ)
    (H : ∀ b ∈ x, ∃ m T, RealAt K (Univ .zero) m T b) : ∃ m T, RealAt K (Univ .zero) m T τ := by
  cases τ
  case lam D t xin y =>
    obtain ⟨_, _, _, _, hb, _, _⟩ := h.lam_pick
    obtain ⟨_, _, h⟩ := H _ hb
    unfold RealAt at h; obtain ⟨_, _, h⟩ := h
    obtain ⟨_, ⟨_, h, _⟩⟩ := RealAt.nonempty _ h; cases h
  case carg D t xin r =>
    cases h with
    | carg hj _ hr =>
      cases hj with
      | nil => exact absurd hr (Ent.nil_false r)
      | cons hb =>
        obtain ⟨_, _, h⟩ := H _ hb
        unfold RealAt at h; obtain ⟨_, _, _, _, ⟨_, h, _⟩⟩ := ChainOK.ind _ h.1; cases h
  all_goals
    obtain ⟨b, hb, e⟩ := h.pick (by intro _ _ _ _ h; cases h) (by intro _ _ _ _ h; cases h)
    obtain ⟨m, T, hu⟩ := H b hb
    exact ⟨m, T, RealAt.down_univ _ e (Ent.single hu) .refl⟩

theorem real_univ_of_sort {K : Base} {O : Oracle} {l : VLevel} {σ : Subst} {ρ : SEnv} {m T : VExpr}
    {x : List Tok} (hx : RealAtL K (Down K (Raw K O (.sort l) σ ρ)) m T x) :
    ∀ b ∈ x, RealAt K (Univ l) m T b :=
  fun b hb => RealAt.mono (fun _ hz => obs_sort.1 hz) b ((realAtL_iff x).1 hx b hb)

/-- A function token realizable at a two-argument Π-type: its second argument has the second domain's
class at a typed first argument. -/
theorem real_lam2_dom {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
    {A1 A2 B m T : VExpr} {σ : Subst} {ρ : SEnv} {D1 t1 D2 t2 : VExpr} {x1 x2 : List Tok} {y : Tok}
    (h : RealAt K (Obs K O (.forallE A1 (.forallE A2 B)) σ ρ) m T (.lam D1 t1 x1 (.lam D2 t2 x2 y))) :
    ∃ t1', K.env.HasType K.U K.Γ t1' (A1.subst σ) ∧ TyEq K K.Γ D2 (A2.subst (σ.cons t1')) ∧
      ∃ t2', TmEq K D2 t2 t2' ∧ K.env.HasType K.U K.Γ t2' (A2.subst (σ.cons t1')) := by
  unfold RealAt at h
  obtain ⟨_, C, h2⟩ := h
  unfold RealAt at h2
  obtain ⟨_, C2, h3⟩ := h2
  obtain ⟨w, hw⟩ := RealAt.nonempty y h3
  obtain ⟨t1', x', y₁, _, _, _, _, le, ht1', _, hy₁⟩ := obs_pi_cod hw
  obtain ⟨t', _, _, e1, e2, _, _, _, ht', _, _⟩ := obs_pi_cod (Down.of_le henv hΓ₀ le hy₁)
  exact ⟨t1', ht1', e1, t', e2, ht'⟩

/-- A function token realizable at a three-argument Π-type: its first argument converts to a typed
`t1'`, and its third argument's type has the third domain's class at `t1'` and some typed second argument. -/
theorem real_lam3_dom {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
    {A1 A2 A3 B m T : VExpr} {σ : Subst} {ρ : SEnv}
    {D1 t1 D2 t2 D3 t3 : VExpr} {x1 x2 x3 : List Tok} {y : Tok}
    (h : RealAt K (Obs K O (.forallE A1 (.forallE A2 (.forallE A3 B))) σ ρ) m T
      (.lam D1 t1 x1 (.lam D2 t2 x2 (.lam D3 t3 x3 y)))) :
    ∃ t1', TyEq K K.Γ D1 (A1.subst σ) ∧ TmEq K D1 t1 t1' ∧ K.env.HasType K.U K.Γ t1' (A1.subst σ) ∧
      ∃ t2', TyEq K K.Γ D3 (A3.subst ((σ.cons t1').cons t2')) := by
  unfold RealAt at h
  obtain ⟨_, C, h2⟩ := h
  unfold RealAt at h2
  obtain ⟨_, C2, h3⟩ := h2
  unfold RealAt at h3
  obtain ⟨_, C3, h4⟩ := h3
  obtain ⟨w, hw⟩ := RealAt.nonempty y h4
  obtain ⟨t1', x', y₁, eD1, et1, _, _, le, ht1', _, hy₁⟩ := obs_pi_cod hw
  obtain ⟨t2', _, y₂, _, _, _, _, le2, _, _, hy₂⟩ := obs_pi_cod (Down.of_le henv hΓ₀ le hy₁)
  obtain ⟨_, _, _, e1, _⟩ := obs_pi_cod (Down.of_le henv hΓ₀ le2 hy₂)
  exact ⟨t1', eD1, et1, ht1', t2', e1⟩

/-- A function token's codomain observation at `Sort 0` is realizable at `Prop`. -/
theorem real_lam_prop {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
    {X m T : VExpr} {σ : Subst} {ρ : SEnv} {D t : VExpr}
    {x : List Tok} {y : Tok} (h : RealAt K (Obs K O (.forallE X (.sort .zero)) σ ρ) m T (.lam D t x y)) :
    ∃ m' T', RealAt K (Univ .zero) m' T' y := by
  unfold RealAt at h
  obtain ⟨_, C, h2⟩ := h
  refine ⟨_, _, RealAt.mono (fun z hz => ?_) y h2⟩
  obtain ⟨_, _, y₁, _, _, _, _, le, _, _, hy₁⟩ := obs_pi_cod hz
  exact obs_sort.1 (Down.of_le henv hΓ₀ le hy₁)

section Irrel
variable {K : Base} {O : Oracle} (henv : K.env.Ordered)
include henv

theorem arrow_prop {a b : VExpr} (ha : K.env.HasType K.U K.Γ a (.sort .zero))
    (hb : K.env.HasType K.U K.Γ b (.sort .zero)) :
    K.env.HasType K.U K.Γ (.forallE a b.lift) (.sort .zero) :=
  .defeqDF (.sortDF (l := .imax .zero .zero) (l' := .zero) ⟨trivial, trivial⟩ trivial (VLevel.imax_eq_zero.2 lv_refl))
    (.forallEDF ha (hb.weak henv))

omit henv in
/-- Two proofs of one proposition share their class. -/
theorem tmEq_irrel {D t t' tp P : VExpr} (eD : TyEq K K.Γ D P) (et : TmEq K D t t')
    (ht' : K.env.HasType K.U K.Γ t' P) (htp : K.env.HasType K.U K.Γ tp P)
    (hP : K.env.HasType K.U K.Γ P (.sort .zero)) : TmEq K D t tp :=
  .inr (eD.symm.defeq ((tm_defeq et ht' eD).trans (.proofIrrel hP ht' htp)))

end Irrel

/-- Nothing is realizable at an arrow between propositions. -/
theorem not_real_arrow_prop {K : Base} {O : Oracle} {σ : Subst} {ρ : SEnv} {X Y m T : VExpr}
    (hX : ∀ b, Raw K O X σ ρ b → RealAt K (Univ .zero) (X.subst σ) (.sort .zero) b)
    (hY : ∀ (t : VExpr) (x : List Tok) (y : Tok), Raw K O Y.lift (σ.cons t) (ρ.cons (· ∈ x)) y →
      RealAt K (Univ .zero) (Y.subst σ) (.sort .zero) y)
    (b : Tok) : ¬RealAt K (Obs K O (.forallE X Y.lift) σ ρ) m T b := by
  have top : Univ .zero (.sort .zero) := ⟨_, rfl, lv_refl⟩
  refine RealAt.prop_empty b (fun τ ⟨L, hL, le⟩ => RealAt.down_prop le fun c hc =>
    ⟨(VExpr.forallE X Y.lift).subst σ, .sort .zero, ?_⟩)
  rcases hL c hc with rfl | ⟨b', rfl, ⟨L', hL', e'⟩⟩ | ⟨t, x, y, rfl, ht, _, ⟨L', hL', e'⟩⟩
  · unfold RealAt; exact ⟨_, top⟩
  · unfold RealAt; exact ⟨⟨_, top⟩, _, RealAt.down_univ b' e' (fun c hc => hX c (hL' c hc)) .refl⟩
  · unfold RealAt
    refine ⟨_, top, .zero, fun e => e, ⟨_, .inl rfl⟩, ht, ?_, ?_⟩
    · intro f f' s hff hs
      have h := IsDefEq.appDF hff hs
      rw [inst_subst_lift, lift_subst_cons] at h
      rw [lift_subst_cons]
      exact h
    · rw [lift_subst_cons]; exact RealAt.down_univ y e' (fun c hc => hY t x c (hL' c hc)) .refl

/-! ## Core rows -/

/-- Eq.rec passes its minor premise (the fourth argument) through. -/
def EqRecRow (K : Base) (τ : Tok) : Prop :=
  ∃ (e1 e2 e3 e5 e6 : VExpr × VExpr × List Tok) (D t : VExpr) (x : List Tok) (y : Tok),
    τ = lamN [e1, e2, e3, (D, t, x), e5, e6] y ∧ Ent K x y

/-- Iff.rec passes its minor premise through, applied to two proofs (observed as nothing). -/
def IffRecRow (K : Base) (τ : Tok) : Prop :=
  ∃ (e1 e2 e3 e5 : VExpr × VExpr × List Tok) (D t : VExpr) (x : List Tok) (D1 t1 D2 t2 : VExpr) (y : Tok),
    τ = lamN [e1, e2, e3, (D, t, x), e5] y ∧ Ent K x (.lam D1 t1 [] (.lam D2 t2 [] y))

/-- `Quot α r` observes its head at the level of `α`, with its arguments, and the type of `Quot.mk`'s one
field: `α`, observed as `α` is. -/
def QuotRow (K : Base) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ (e1 e2 : VExpr × VExpr × List Tok) (u : VLevel), ls = [u] ∧
    (τ = lamN [e1, e2] (.ind `Quot u [(e1.1, e1.2.1), (e2.1, e2.2.1)]) ∨
      ∃ y, Ent K e1.2.2 y ∧ τ = lamN [e1, e2] (.fty (.cnil `Quot `Quot.mk [u]) e1.2.1 y))

/-- `Quot.mk α r a` is the constructor chain of its one field `a` (`α` and `r` are parameters). -/
def QuotMkRow (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ (D1 t1 D2 t2 D3 t3 : VExpr) (x1 x2 x3 : List Tok) (u : VLevel), ls = [u] ∧
    τ = lamN [(D1, t1, x1), (D2, t2, x2), (D3, t3, x3)] (.carg D3 t3 x3 (.cnil `Quot `Quot.mk [u]))

/-- `Quot.lift α r β f h q` applies `f`'s observation to the element `a, xa` that `q` carries: read from a
`Quot.mk` chain `q` entails, or, when `α` is a proposition, any `a : α` observed as nothing. -/
def QuotLiftRow (K : Base) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ (e1 e2 e3 e5 : VExpr × VExpr × List Tok) (Df tf Dq tq a : VExpr) (xf xq xa : List Tok) (y : Tok),
    τ = lamN [e1, e2, e3, (Df, tf, xf), e5, (Dq, tq, xq)] y ∧
    ((∃ (D3 : VExpr) (ls' : List VLevel), Ent K xq (.carg D3 a xa (.cnil `Quot `Quot.mk ls'))) ∨
      (∃ u v, ls = [u, v] ∧ u ≈ .zero ∧ xa = [])) ∧
    ∃ D t x, Ent K xf (.lam D t x y) ∧ TmEq K D t a ∧ ∀ b ∈ x, Ent K xa b

/-- The core constant names: none of them has a delta row. -/
def coreNames : List Name :=
  [`Eq, `Eq.refl, `Eq.rec, `Iff, `Iff.intro, `Iff.rec, `Nonempty, `Nonempty.intro, `Nonempty.rec,
    `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `propext, `Classical.choice, `Quot.sound]

def coreRow (K : Base) (c : Name) (ls : List VLevel) (τ : Tok) : Prop :=
  if c = `Eq.rec then EqRecRow K τ
  else if c = `Iff.rec then IffRecRow K τ
  else if c = `Quot then QuotRow K ls τ
  else if c = `Quot.mk then QuotMkRow ls τ
  else if c = `Quot.lift then QuotLiftRow K ls τ
  else False

theorem coreRow_empty {K : Base} {c : Name} (h : c ∉ [`Eq.rec, `Iff.rec, `Quot, `Quot.mk, `Quot.lift])
    {ls : List VLevel} {τ : Tok} : ¬coreRow K c ls τ := by
  intro hc
  unfold coreRow at hc
  by_cases h1 : c = `Eq.rec
  · exact h (by simp [h1])
  rw [if_neg h1] at hc
  by_cases h2 : c = `Iff.rec
  · exact h (by simp [h2])
  rw [if_neg h2] at hc
  by_cases h3 : c = `Quot
  · exact h (by simp [h3])
  rw [if_neg h3] at hc
  by_cases h4 : c = `Quot.mk
  · exact h (by simp [h4])
  rw [if_neg h4] at hc
  by_cases h5 : c = `Quot.lift
  · exact h (by simp [h5])
  rw [if_neg h5] at hc
  exact hc

/-- Rows of a base environment: core rows, and delta rows for everything else. -/
def baseRows (K : Base) : RowKind := fun O c ls τ => coreRow K c ls τ ∨ deltaRows K O c ls τ

theorem baseRows_mono (K : Base) : (baseRows K).Mono :=
  fun O O' hO c ls τ h => h.imp id (deltaRows_mono K O O' hO c ls τ)

/-- What 5c assumes of the environment: core constants carry no delta rows, and the core declarations. -/
structure CoreEnv (env : VEnv) : Prop where
  noDelta : ∀ df, env.defeqs df → ∀ c, DeltaRow df c → c ∉ coreNames
  consts : ∀ c ci, lookupC coreConsts c = some ci → env.constants c = some ci

section CoreDecl
variable {env : VEnv} (hK : CoreEnv env)
include hK
theorem CoreEnv.eqRec : ∃ ci, env.constants `Eq.rec = some ci ∧ ci.uvars = 2 ∧ ci.type = Eq_rec_ty :=
  ⟨_, hK.consts _ _ rfl, rfl, rfl⟩
theorem CoreEnv.eqRefl : ∃ ci, env.constants `Eq.refl = some ci ∧ ci.uvars = 1 ∧ ci.type = Eq_refl_ty :=
  ⟨_, hK.consts _ _ rfl, rfl, rfl⟩
theorem CoreEnv.iffRec : ∃ ci, env.constants `Iff.rec = some ci ∧ ci.uvars = 1 ∧ ci.type = Iff_rec_ty :=
  ⟨_, hK.consts _ _ rfl, rfl, rfl⟩
theorem CoreEnv.iffIntro : ∃ ci, env.constants `Iff.intro = some ci ∧ ci.uvars = 0 ∧ ci.type = Iff_intro_ty :=
  ⟨_, hK.consts _ _ rfl, rfl, rfl⟩
theorem CoreEnv.quot : ∃ ci, env.constants `Quot = some ci ∧ ci.uvars = 1 ∧ ci.type = quotConst.type :=
  ⟨_, hK.consts _ _ rfl, rfl, rfl⟩
theorem CoreEnv.quotMk : ∃ ci, env.constants `Quot.mk = some ci ∧ ci.uvars = 1 ∧ ci.type = quotMkConst.type :=
  ⟨_, hK.consts _ _ rfl, rfl, rfl⟩
theorem CoreEnv.quotLift :
    ∃ ci, env.constants `Quot.lift = some ci ∧ ci.uvars = 2 ∧ ci.type = quotLiftConst.type :=
  ⟨_, hK.consts _ _ rfl, rfl, rfl⟩
end CoreDecl

section Core
variable {K : Base} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hK : CoreEnv K.env)
    {P : RowKind} (hP : P.Mono) (hPc : ∀ O c ls, c ∈ coreNames → P O c ls = baseRows K O c ls)
include henv hΓ₀ hK hP hPc

omit henv hΓ₀ in
/-- A core constant whose core row is empty has no rows. -/
theorem rowO_core_empty {c : Name} (hc : c ∈ coreNames) (hrow : ∀ ls τ, ¬coreRow K c ls τ)
    {ls : List VLevel} {τ : Tok} : ¬rowO K P c ls τ := by
  intro h
  obtain ⟨⟨_, _, _, hp⟩, _⟩ := (rowO_fix hP _ _ _).1 h
  rw [hPc _ _ _ hc] at hp
  rcases hp with hp | ⟨df, hd, hdr, _⟩
  · exact hrow _ _ hp
  · exact hK.noDelta df hd c hdr hc

omit henv hΓ₀ in
theorem raw_appN_core_empty {c : Name} (hc : c ∈ coreNames) (hrow : ∀ ls τ, ¬coreRow K c ls τ)
    {ls : List VLevel} {as : List VExpr} {σ : Subst} {ρ : SEnv} {y : Tok} :
    ¬Raw K (rowO K P) (appN (.const c ls) as) σ ρ y := fun h =>
  let ⟨_, hf, _⟩ := (raw_appN as _ y).1 h
  rowO_core_empty hK hP hPc hc hrow hf

omit henv hΓ₀ hK hP hPc in
theorem eqRefl_empty : ∀ ls τ, ¬coreRow K `Eq.refl ls τ := fun _ _ => coreRow_empty (by decide)

theorem eqRec_sound (hd : K.env.defeqs Eq_rec_iota0) : DefeqSound K (rowO K P) Eq_rec_iota0 := by
  refine defeqSound_tel henv hΓ₀ Eq_rec_iota0_eq hd (telTyped_of_infer hK.consts (by decide +kernel)) ?_ ?_
  · intro ls hls hlen es σ' ρ' y htel hy
    obtain ⟨u, v, rfl⟩ : ∃ u v, ls = [u, v] := match ls, hlen with | [u, v], _ => ⟨u, v, rfl⟩
    simp only [Eq_rec_iota0_tel, List.map_cons, List.map_nil] at htel
    rcases htel with _ | ⟨-, -, _ | ⟨-, -, _ | ⟨-, -, _ | ⟨-, -, _ | _⟩⟩⟩⟩
    rw [show Eq_rec_iota0_lhsb.instL [u, v] = appN (.const `Eq.rec [u, v]) [.bvar 3, .bvar 2, .bvar 1,
      .bvar 0, .bvar 2, appN (.const `Eq.refl [v]) [.bvar 3, .bvar 2]] from rfl] at hy
    obtain ⟨es', hf, hF⟩ := (raw_appN _ _ _).1 hy
    rcases hF with _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨⟨-, h4⟩, _ | ⟨-, _ | ⟨-, _ | _⟩⟩⟩⟩⟩⟩
    obtain ⟨⟨_, _, _, hp⟩, _⟩ := (rowO_fix hP _ _ _).1 hf
    rw [hPc _ _ _ (by decide)] at hp
    rcases hp with hp | ⟨df, hd, hdr, _⟩
    · rw [coreRow, if_pos rfl] at hp
      obtain ⟨_, _, _, _, _, D, t, x, y'', heq, hxy⟩ := hp
      obtain ⟨hes, rfl⟩ := lamN_inj heq rfl
      simp only [List.cons.injEq] at hes
      obtain ⟨-, -, -, rfl, -, -⟩ := hes
      exact Down.ent henv hΓ₀ h4 hxy
    · exact (hK.noDelta df hd _ hdr (by decide)).elim
  · intro ls hls hlen es σ' ρ' y htel hy hreal
    obtain ⟨u, v, rfl⟩ : ∃ u v, ls = [u, v] := match ls, hlen with | [u, v], _ => ⟨u, v, rfl⟩
    have hlsv : ∀ l ∈ [v], l.WF K.U := fun l hl => hls l (by simp at hl; simp [hl])
    simp only [Eq_rec_iota0_tel, List.map_cons, List.map_nil] at htel
    have htel0 := htel
    rcases htel with _ | ⟨ht1, hx1, _ | ⟨ht2, hx2, _ | ⟨ht3, hx3, _ | ⟨ht4, hx4, _ | _⟩⟩⟩⟩
    rename_i t1 x1 t2 x2 t3 x3 t4 x4
    obtain ⟨ciR, hcR, huR, htyR⟩ := hK.eqRec
    obtain ⟨ciF, hcF, huF, htyF⟩ := hK.eqRefl
    -- the reflexivity proof `Eq.refl t1 t2` and its type
    have hreflT : TelRaw K (rowO K P) (Eq_refl_tel.map (VExpr.instL [v])) .id ρnil
        [(_, t1, []), (_, t2, [])] _ _ := .cons ht1 trivial (.cons ht2 trivial .nil)
    have hrefl := hasType_appN_tel (res := Eq_refl_res.instL [v]) hreflT
      (hasType_const_tel hcF htyF hlsv (by rw [huF]; rfl))
    let refl := appN (.const `Eq.refl [v]) [t1, t2]
    -- the row token, realizable at Eq.rec's type
    have htelR := TelRaw.append htel0 (.cons (A := (VExpr.bvar 3).instL [u, v]) (t := t2) ht2 hx2
      (.cons (A := (VExpr.app (.app (.app (.const `Eq [.param 1]) (.bvar 4)) (.bvar 3)) (.bvar 0)).instL
        [u, v]) (t := refl) (x := []) hrefl trivial .nil))
    have htelR' : TelRaw K (rowO K P) (Eq_rec_tel.map (VExpr.instL [u, v])) .id ρnil _ _ _ :=
      htelR
    have hreal' := real_lamN_id (res := Eq_rec_res.instL [u, v]) (m := .const `Eq.rec [u, v]) htelR'
      (RealAt.mono (fun z hz => by
      refine Down.mono (fun z hz => ?_) hz
      rw [show Eq_rec_iota0_res.instL [u, v] = appN (.bvar 1) [.bvar 2,
        appN (.const `Eq.refl [v]) [.bvar 3, .bvar 2]] from rfl] at hz
      obtain ⟨es2, hf2, hF2⟩ := (raw_appN _ _ _).1 hz
      rcases hF2 with _ | ⟨⟨h1t, h1x⟩, _ | ⟨⟨h2t, h2x⟩, _ | _⟩⟩
      refine (raw_appN [.bvar 1, .bvar 0] (.bvar 3) z).2 ⟨_, hf2, .cons ⟨h1t, h1x⟩ (.cons ⟨h2t,
        fun b hb => ?_⟩ .nil)⟩
      obtain ⟨_, hb'⟩ := Down.nonempty (h2x b hb)
      exact (raw_appN_core_empty hK hP hPc (by decide) eqRefl_empty hb').elim) y hreal)
    rw [← instL_forallTel, ← Eq_rec_ty_eq, ← htyR] at hreal'
    have hrow := (rowO_fix hP `Eq.rec [u, v] _).2 ⟨⟨[u, v], hls, lvs_refl _, hPc _ `Eq.rec _ (by decide) ▸ .inl (by
      rw [coreRow, if_pos rfl]
      exact ⟨_, _, _, _, _, _, _, _, _, rfl, Ent.mem y hy⟩)⟩, ciR, hcR, hreal'⟩
    refine Down.self ?_
    rw [show Eq_rec_iota0_lhsb.instL [u, v] = appN (.const `Eq.rec [u, v]) [.bvar 3, .bvar 2, .bvar 1,
      .bvar 0, .bvar 2, appN (.const `Eq.refl [v]) [.bvar 3, .bvar 2]] from rfl]
    exact (raw_appN _ _ _).2 ⟨_, hrow, .cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
      fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
      fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
      fun b hb => (List.not_mem_nil hb).elim⟩ .nil)))))⟩

omit henv hΓ₀ hK hP hPc in
theorem iffIntro_empty : ∀ ls τ, ¬coreRow K `Iff.intro ls τ := fun _ _ => coreRow_empty (by decide)

theorem iffRec_sound (hd : K.env.defeqs Iff_rec_iota0) : DefeqSound K (rowO K P) Iff_rec_iota0 := by
  refine defeqSound_tel henv hΓ₀ Iff_rec_iota0_eq hd (telTyped_of_infer hK.consts (by decide +kernel)) ?_ ?_
  · intro ls hls hlen es σ' ρ' y htel hy
    obtain ⟨u, rfl⟩ : ∃ u, ls = [u] := match ls, hlen with | [u], _ => ⟨u, rfl⟩
    simp only [Iff_rec_iota0_tel, List.map_cons, List.map_nil] at htel
    rcases htel with _ | ⟨ht1, hx1, _ | ⟨ht2, hx2, _ | ⟨ht3, hx3, _ | ⟨ht4, hx4, _ | ⟨ht5, hx5,
      _ | ⟨ht6, hx6, _ | _⟩⟩⟩⟩⟩⟩
    rename_i ta xa tb xb tm xm ti xi tp xp tq xq
    rw [show Iff_rec_iota0_lhsb.instL [u] = appN (.const `Iff.rec [u]) [.bvar 5, .bvar 4, .bvar 3,
      .bvar 2, appN (.const `Iff.intro []) [.bvar 5, .bvar 4, .bvar 1, .bvar 0]] from rfl] at hy
    obtain ⟨es', hf, hF⟩ := (raw_appN _ _ _).1 hy
    rcases hF with _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨⟨-, h4⟩, _ | ⟨-, _ | _⟩⟩⟩⟩⟩
    obtain ⟨⟨_, _, _, hp⟩, _⟩ := (rowO_fix hP _ _ _).1 hf
    rw [hPc _ _ _ (by decide)] at hp
    rcases hp with hp | ⟨df, hd, hdr, _⟩
    · rw [coreRow, if_neg (by decide), if_pos rfl] at hp
      obtain ⟨_, _, _, _, D, t, x, D1, t1, D2, t2, y₁, heq, hxy⟩ := hp
      obtain ⟨hes, rfl⟩ := lamN_inj heq rfl
      simp only [List.cons.injEq] at hes
      obtain ⟨-, -, -, rfl, -⟩ := hes
      obtain ⟨L, hL, hE⟩ := Down.ent henv hΓ₀ h4 hxy
      cases hE with
      | lam hj1 hE2 =>
        cases hE2 with
        | lam hj2 hE3 =>
          refine ⟨_, fun z hz => ?_, hE3⟩
          obtain ⟨D2', t2', x2', hm2, -, -, ex2⟩ := hj2.mem z hz
          obtain ⟨D1', t1', x1', hm1, -, -, ex1⟩ := hj1.mem _ hm2
          obtain rfl := nil_of_ent_nil ex1
          obtain rfl := nil_of_ent_nil ex2
          have hm' := hL _ hm1
          have hr := (realAtL_iff xi).1 hx4 _ hm'
          obtain ⟨eD1', t1'', et1', ht1''⟩ := real_lam_dom hr
          obtain ⟨_, _, eD2', t2'', et2', ht2''⟩ := real_lam2_dom henv hΓ₀ hr
          refine (raw_appN [.bvar 1, .bvar 0] (.bvar 2) z).2 ⟨[(D1', t1', []), (D2', t2', [])], hm',
            .cons ⟨?_, fun b hb => nomatch hb⟩ (.cons ⟨?_, fun b hb => nomatch hb⟩ .nil)⟩
          · exact tmEq_irrel eD1' et1' ht1'' ht5 (arrow_prop henv ht1 ht2)
          · exact tmEq_irrel eD2' et2' ht2'' ht6 (arrow_prop henv ht2 ht1)
    · exact (hK.noDelta df hd _ hdr (by decide)).elim
  · intro ls hls hlen es σ' ρ' y htel hy hreal
    obtain ⟨u, rfl⟩ : ∃ u, ls = [u] := match ls, hlen with | [u], _ => ⟨u, rfl⟩
    simp only [Iff_rec_iota0_tel, List.map_cons, List.map_nil] at htel
    rcases htel with _ | ⟨ht1, hx1, _ | ⟨ht2, hx2, _ | ⟨ht3, hx3, _ | ⟨ht4, hx4, _ | ⟨ht5, hx5,
      _ | ⟨ht6, hx6, _ | _⟩⟩⟩⟩⟩⟩
    rename_i ta xa tb xb tm xm ti xi tp xp tq xq
    obtain ⟨ciR, hcR, huR, htyR⟩ := hK.iffRec
    obtain ⟨ciI, hcI, huI, htyI⟩ := hK.iffIntro
    have ha := real_univ_of_sort hx1
    have hb := real_univ_of_sort hx2
    -- the proofs `mp`, `mpr` are observed as nothing
    have hxp : xp = [] := by
      cases xp with
      | nil => rfl
      | cons b _ =>
        refine absurd ((realAtL_iff _).1 hx5 b (.head _))
          (not_real_arrow_prop (X := .bvar 3) (Y := .bvar 2) ?_ ?_ b)
        · exact fun b' hb' => ha b' hb'
        · exact fun _ _ y hy => hb y hy
    have hxq : xq = [] := by
      cases xq with
      | nil => rfl
      | cons b _ =>
        refine absurd ((realAtL_iff _).1 hx6 b (.head _))
          (not_real_arrow_prop (X := .bvar 3) (Y := .bvar 4) ?_ ?_ b)
        · exact fun b' hb' => hb b' hb'
        · exact fun _ _ y hy => ha y hy
    subst hxp hxq
    rw [show Iff_rec_iota0_rhsb.instL [u] = appN (.bvar 2) [.bvar 1, .bvar 0] from rfl] at hy
    obtain ⟨es2, hf2, hF2⟩ := (raw_appN _ _ _).1 hy
    rcases hF2 with _ | ⟨⟨-, hxs1⟩, _ | ⟨⟨-, hxs2⟩, _ | _⟩⟩
    rename_i e1 e2
    obtain ⟨D, t, xs⟩ := e1
    obtain ⟨D', t', xs'⟩ := e2
    obtain rfl : xs = [] := by
      cases xs with
      | nil => rfl
      | cons b _ => obtain ⟨_, h⟩ := Down.nonempty (hxs1 b (.head _)); exact nomatch h
    obtain rfl : xs' = [] := by
      cases xs' with
      | nil => rfl
      | cons b _ => obtain ⟨_, h⟩ := Down.nonempty (hxs2 b (.head _)); exact nomatch h
    -- the major premise `Iff.intro a b mp mpr` and its type
    have hintroT : TelRaw K (rowO K P) (Iff_intro_tel.map (VExpr.instL [])) .id ρnil
        [(_, ta, []), (_, tb, []), (_, tp, []), (_, tq, [])] _ _ :=
      .cons ht1 trivial (.cons ht2 trivial (.cons ht5 trivial (.cons ht6 trivial .nil)))
    have hintro := hasType_appN_tel (res := Iff_intro_res.instL []) hintroT
      (hasType_const_tel hcI htyI (fun _ h => nomatch h) (by rw [huI]; rfl))
    let iffI := appN (.const `Iff.intro []) [ta, tb, tp, tq]
    have htelR : TelRaw K (rowO K P) (Iff_rec_tel.map (VExpr.instL [u])) .id ρnil _ _ _ :=
      .cons ht1 hx1 (.cons ht2 hx2 (.cons ht3 hx3 (.cons ht4 hx4 (.cons (t := iffI) (x := []) hintro
        trivial .nil))))
    have hreal' := real_lamN_id (res := Iff_rec_res.instL [u]) (m := .const `Iff.rec [u]) htelR
      (RealAt.mono (fun z hz => by
      refine Down.mono (fun z hz => ?_) hz
      rw [show Iff_rec_iota0_res.instL [u] = appN (.bvar 3) [appN (.const `Iff.intro [])
        [.bvar 5, .bvar 4, .bvar 1, .bvar 0]] from rfl] at hz
      obtain ⟨es3, hf3, hF3⟩ := (raw_appN _ _ _).1 hz
      rcases hF3 with _ | ⟨⟨h1t, h1x⟩, _ | _⟩
      refine (raw_appN [.bvar 0] (.bvar 2) z).2 ⟨_, hf3, .cons ⟨h1t, fun b hb => ?_⟩ .nil⟩
      obtain ⟨_, hb'⟩ := Down.nonempty (h1x b hb)
      exact (raw_appN_core_empty hK hP hPc (by decide) iffIntro_empty hb').elim) y hreal)
    rw [← instL_forallTel, ← Iff_rec_ty_eq, ← htyR] at hreal'
    have hrow := (rowO_fix hP `Iff.rec [u] _).2 ⟨⟨[u], hls, lvs_refl _, hPc _ `Iff.rec _ (by decide) ▸ .inl (by
      rw [coreRow, if_neg (by decide), if_pos rfl]
      exact ⟨_, _, _, _, _, _, _, D, t, D', t', _, rfl, Ent.mem _ hf2⟩)⟩,
      ciR, hcR, hreal'⟩
    refine Down.self ?_
    rw [show Iff_rec_iota0_lhsb.instL [u] = appN (.const `Iff.rec [u]) [.bvar 5, .bvar 4, .bvar 3,
      .bvar 2, appN (.const `Iff.intro []) [.bvar 5, .bvar 4, .bvar 1, .bvar 0]] from rfl]
    exact (raw_appN _ _ _).2 ⟨_, hrow, .cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
      fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
      fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => (List.not_mem_nil hb).elim⟩ .nil))))⟩

theorem nonemptyRec_sound (hd : K.env.defeqs Nonempty_rec_iota0) :
    DefeqSound K (rowO K P) Nonempty_rec_iota0 := by
  refine defeqSound_tel henv hΓ₀ Nonempty_rec_iota0_eq hd (telTyped_of_infer hK.consts (by decide +kernel))
    ?_ ?_
  · intro ls _ hlen es σ' ρ' y _ hy
    obtain ⟨u, rfl⟩ : ∃ u, ls = [u] := match ls, hlen with | [u], _ => ⟨u, rfl⟩
    rw [show Nonempty_rec_iota0_lhsb.instL [u] = appN (.const `Nonempty.rec [u]) [.bvar 3, .bvar 2,
      .bvar 1, appN (.const `Nonempty.intro [u]) [.bvar 3, .bvar 0]] from rfl] at hy
    exact (raw_appN_core_empty hK hP hPc (by decide) (fun _ _ => coreRow_empty (by decide)) hy).elim
  · intro ls hls hlen es σ' ρ' y htel hy hreal
    obtain ⟨u, rfl⟩ : ∃ u, ls = [u] := match ls, hlen with | [u], _ => ⟨u, rfl⟩
    simp only [Nonempty_rec_iota0_tel, List.map_cons, List.map_nil] at htel
    rcases htel with _ | ⟨ht1, hx1, _ | ⟨ht2, hx2, _ | ⟨ht3, hx3, _ | ⟨ht4, hx4, _ | _⟩⟩⟩⟩
    rename_i tα xα tm xm tf xf ta xa
    -- the result is a proposition, so nothing is realizable at it
    refine (RealAt.prop_empty y (fun τ ⟨L, hL, le⟩ => RealAt.down_prop le fun τ' hτ' => ?_) hreal).elim
    replace hτ' := hL τ' hτ'
    rw [show Nonempty_rec_iota0_res.instL [u] = .app (.bvar 2) (appN (.const `Nonempty.intro [u])
      [.bvar 3, .bvar 0]) from rfl] at hτ'
    obtain ⟨D, t, x, hm, _, _⟩ := raw_app_iff.1 hτ'
    exact real_lam_prop henv hΓ₀ ((realAtL_iff xm).1 hx2 _ hm)

omit henv hΓ₀ hK hP hPc in
/-- Tokens realizable at a type in a universe equivalent to `Prop`'s: none. -/
theorem nil_of_real_prop {u : VLevel} (hu : u ≈ .zero) {X mα Tα m T : VExpr} {σ : Subst} {ρ : SEnv}
    {xα x : List Tok} (hα : ∀ b ∈ xα, RealAt K (Univ u) mα Tα b)
    (hX : ∀ b, Raw K (rowO K P) X σ ρ b ↔ b ∈ xα)
    (hx : RealAtL K (Down K (Raw K (rowO K P) X σ ρ)) m T x) : x = [] := by
  cases x with
  | nil => rfl
  | cons b _ =>
    refine absurd ((realAtL_iff _).1 hx b (.head _))
      (RealAt.prop_empty b fun τ ⟨L, hL, le⟩ => ⟨mα, Tα, ?_⟩)
    exact RealAt.mono (fun z hz => (univ_congr hu z).1 hz) τ
      (RealAt.down_univ τ le (fun c hc => hα c ((hX c).1 (hL c hc))) .refl)

theorem quotLift_sound (hd : K.env.defeqs quotDefEq) (hηQ : ¬K.etaT `Quot) :
    DefeqSound K (rowO K P) quotDefEq := by
  refine defeqSound_tel henv hΓ₀ quotDefEq_eq hd (telTyped_of_infer hK.consts (by decide +kernel)) ?_ ?_
  · intro ls hls hlen es σ' ρ' y htel hy
    obtain ⟨u, v, rfl⟩ : ∃ u v, ls = [u, v] := match ls, hlen with | [u, v], _ => ⟨u, v, rfl⟩
    simp only [quotIotaTel, List.map_cons, List.map_nil] at htel
    rcases htel with _ | ⟨ht1, hx1, _ | ⟨ht2, hx2, _ | ⟨ht3, hx3, _ | ⟨ht4, hx4, _ | ⟨ht5, hx5,
      _ | ⟨ht6, hx6, _ | _⟩⟩⟩⟩⟩⟩
    rename_i tα xα tr xr tβ xβ tf xf' th xh ta xa'
    have ht1' : K.env.HasType K.U K.Γ tα (.sort u) := ht1
    have ht6' : K.env.HasType K.U K.Γ ta tα := ht6
    rw [show quotIotaL.instL [u, v] = appN (.const `Quot.lift [u, v]) [.bvar 5, .bvar 4, .bvar 3,
      .bvar 2, .bvar 1, appN (.const `Quot.mk [u]) [.bvar 5, .bvar 4, .bvar 0]] from rfl] at hy
    obtain ⟨es', hf, hF⟩ := (raw_appN _ _ _).1 hy
    rcases hF with _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨⟨-, h4⟩, _ | ⟨-, _ | ⟨⟨-, h6⟩, _ | _⟩⟩⟩⟩⟩⟩
    obtain ⟨⟨ls', _, hlv, hp⟩, _⟩ := (rowO_fix hP _ _ _).1 hf
    rw [hPc _ _ _ (by decide)] at hp
    replace hp := hp.resolve_right fun ⟨df, hd, hdr, _⟩ => hK.noDelta df hd _ hdr (by decide)
    rw [coreRow, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_pos rfl] at hp
    obtain ⟨_, _, _, _, Df, tf0, Dq, tq0, a, xf, xq, xa, y₀, heq, hq, D, t, x, hfx, hta, hxa⟩ := hp
    obtain ⟨hes, rfl⟩ := lamN_inj heq rfl
    simp only [List.cons.injEq] at hes
    obtain ⟨-, -, -, rfl, -, rfl, -⟩ := hes
    -- the minor premise `f`'s token, its realizability and its domain
    have hfo := Down.ent henv hΓ₀ h4 hfx
    obtain ⟨L, hL, hE⟩ := hfo
    obtain ⟨D', t', x', y'', hm, eD, et⟩ := hE.lam_pick
    have hr := (realAtL_iff xf').1 hx4 _ (hL _ hm)
    obtain ⟨eD', t'', et', ht''⟩ := real_lam_dom hr
    have eDα : TyEq K K.Γ D tα := eD.trans eD'
    have ht''' : K.env.HasType K.U K.Γ t'' tα := ht''
    have etf : TmEq K D t t'' := et.trans (et'.conv eD.symm)
    rw [show (VExpr.app (.bvar 2) (.bvar 0)).instL [u, v] = .app (.bvar 2) (.bvar 0) from rfl]
    rcases hq with ⟨D3, ls', hch⟩ | ⟨u', v', rfl, hu', rfl⟩
    · -- `q` is a join of `Quot.mk` chains: read their one field
      obtain ⟨L5, hL5, hE5⟩ := Down.ent henv hΓ₀ h6 hch
      have hmem : ∀ D' t' x' r', .carg D' t' x' r' ∈ L5 → TyEq K K.Γ D' tα ∧
          TmEq K D' t' ta ∧ ∀ b ∈ x', Down K (· ∈ xa') b := by
        intro D' t' x' r' hm
        obtain ⟨es'', hmk, hF2⟩ := (raw_appN _ _ _).1 (hL5 _ hm)
        rcases hF2 with _ | ⟨⟨et1q, -⟩, _ | ⟨-, _ | ⟨⟨et3q, hx3q⟩, _ | _⟩⟩⟩
        obtain ⟨⟨_, _, _, hpm⟩, ci, hci, hrealmk⟩ := (rowO_fix hP _ _ _).1 hmk
        rw [hPc _ _ _ (by decide)] at hpm
        replace hpm := hpm.resolve_right fun ⟨df, hd, hdr, _⟩ => hK.noDelta df hd _ hdr (by decide)
        rw [coreRow, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl] at hpm
        obtain ⟨D1, t1, D2, t2, D3, t3, x1, x2, x3, u', -, heqm⟩ := hpm
        obtain ⟨hesm, hyq⟩ := lamN_inj heqm rfl
        simp only [List.cons.injEq] at hesm
        obtain ⟨rfl, rfl, rfl, -⟩ := hesm
        injection hyq with h1 h2 h3
        subst h1 h2 h3
        obtain ⟨ciM, hcM, -, htyM⟩ := hK.quotMk
        obtain rfl : ci = ciM := Option.some.inj (hci.symm.trans hcM)
        rw [htyM, quotMk_ty] at hrealmk
        obtain ⟨t1', eD1, et1, ht1'', t2', eD3⟩ := real_lam3_dom henv hΓ₀ hrealmk
        have eD1' : TyEq K K.Γ D1 (.sort u) := eD1
        have ht1''' : K.env.HasType K.U K.Γ t1' (.sort u) := ht1''
        have hα : K.env.IsDefEq K.U K.Γ t1' tα (.sort u) :=
          (tm_defeq et1 ht1''' eD1').symm.trans (tm_defeq et1q ht1' eD1')
        exact ⟨TyEq.trans (Γ := K.Γ) eD3 (.inr (.one hα)), et3q, hx3q⟩
      obtain ⟨⟨D', t', x', r', hm, eD, et⟩, X, hX, hxX⟩ := Ent.carg_inv hE5
        (fun b => Down K (· ∈ xa') b)
        fun D' t' x' r' hm _ _ => (hmem D' t' x' r' hm).2.2
      obtain ⟨eD'α, et', -⟩ := hmem D' t' x' r' hm
      have eD3α : TyEq K K.Γ D3 tα := eD.trans eD'α
      have e3 : TmEq K D3 a ta := et.trans (et'.conv eD.symm)
      refine Raw_app_intro (f := .bvar 2) (a := .bvar 0) henv hΓ₀ ⟨L, hL, hE⟩
        (hta.trans (e3.conv (eD3α.trans eDα.symm))) fun b hb => ?_
      exact Down.ent henv hΓ₀ (fun c hc => Down.ent henv hΓ₀ hX (hxX c hc)) (hxa b hb)
    · -- `α` is a proposition: any typed argument will do
      rcases hlv with _ | ⟨hu, _⟩
      obtain rfl := nil_of_ent_nil hxa
      have hu0 : u ≈ .zero := lv_trans (lv_symm hu) hu'
      have hP : K.env.HasType K.U K.Γ tα (.sort .zero) :=
        .defeqDF (.sortDF (hls u (by simp)) trivial hu0) ht1'
      exact Raw_app_intro (f := .bvar 2) (a := .bvar 0) henv hΓ₀ ⟨L, hL, hE⟩
        (tmEq_irrel eDα etf ht''' ht6' hP) fun b hb => nomatch hb
  · intro ls hls hlen es σ' ρ' y htel hy hreal
    obtain ⟨u, v, rfl⟩ : ∃ u v, ls = [u, v] := match ls, hlen with | [u, v], _ => ⟨u, v, rfl⟩
    have hlsu : ∀ l ∈ [u], l.WF K.U := fun l hl => hls l (by simp at hl; simp [hl])
    simp only [quotIotaTel, List.map_cons, List.map_nil] at htel
    rcases htel with _ | ⟨ht1, hx1, _ | ⟨ht2, hx2, _ | ⟨ht3, hx3, _ | ⟨ht4, hx4, _ | ⟨ht5, hx5,
      _ | ⟨ht6, hx6, _ | _⟩⟩⟩⟩⟩⟩
    rename_i tα xα tr xr tβ xβ tf xf' th xh ta xa'
    obtain ⟨ciL, hcL, huL, htyL⟩ := hK.quotLift
    obtain ⟨ciM, hcM, huM, htyM⟩ := hK.quotMk
    obtain ⟨ciQ, hcQ, huQ, htyQ⟩ := hK.quot
    rw [show (VExpr.app (.bvar 2) (.bvar 0)).instL [u, v] = .app (.bvar 2) (.bvar 0) from rfl] at hy
    obtain ⟨D, t, x, hfm, hta, hxa⟩ := raw_app_iff.1 hy
    -- `Quot α r` observes its head
    have hQT : TelRaw K (rowO K P) (quotTel.map (VExpr.instL [u])) .id ρnil
        [(_, tα, xα), (_, tr, xr)] _ _ := .cons ht1 hx1 (.cons ht2 hx2 .nil)
    have hrealQ := real_lamN_id (res := (VExpr.sort (.param 0)).instL [u]) (m := .const `Quot [u]) hQT
      (y := .ind `Quot u [((VExpr.sort (.param 0)).instL [u] |>.subst .id, tα),
        ((relTy.instL [u]).subst (Subst.id.cons tα), tr)])
      (by unfold RealAt; exact ⟨u, obs_sort.2 ⟨u, rfl, lv_refl⟩, lv_refl⟩)
    rw [← instL_forallTel, ← quot_ty, ← htyQ] at hrealQ
    have hQrow := (rowO_fix hP `Quot [u] _).2 ⟨⟨[u], hlsu, lvs_refl _, hPc _ `Quot _ (by decide) ▸ .inl (by
      rw [coreRow, if_neg (by decide), if_neg (by decide), if_pos rfl]
      exact ⟨_, _, u, rfl, .inl rfl⟩)⟩, ciQ, hcQ, hrealQ⟩
    have hind : ∀ {σ : Subst} {ρ : SEnv} (A R : VExpr), A.subst σ = tα → R.subst σ = tr →
        (∀ b ∈ xα, Down K (Raw K (rowO K P) A σ ρ) b) →
        (∀ b ∈ xr, Down K (Raw K (rowO K P) R σ ρ) b) →
        Obs K (rowO K P) (.app (.app (.const `Quot [u]) A) R) σ ρ
          (.ind `Quot u [((VExpr.sort (.param 0)).instL [u] |>.subst .id, tα),
            ((relTy.instL [u]).subst (Subst.id.cons tα), tr)]) :=
      fun A R hA hR hxA hxR => Down.self ((raw_appN [A, R] (.const `Quot [u]) _).2
        ⟨_, hQrow, .cons ⟨.inl hA.symm, hxA⟩ (.cons ⟨.inl hR.symm, hxR⟩ .nil)⟩)
    -- `Quot α r` observes the type of `Quot.mk`'s field as `α`'s observations
    have hfty : ∀ {σ : Subst} {ρ : SEnv} (A R : VExpr), A.subst σ = tα → R.subst σ = tr →
        (∀ b ∈ xα, Down K (Raw K (rowO K P) A σ ρ) b) →
        (∀ b ∈ xr, Down K (Raw K (rowO K P) R σ ρ) b) → ∀ y, Ent K xα y →
        Obs K (rowO K P) (.app (.app (.const `Quot [u]) A) R) σ ρ
          (.fty (.cnil `Quot `Quot.mk [u]) tα y) := by
      intro σ ρ A R hA hR hxA hxR y hy
      have hrealF := real_lamN_id (res := (VExpr.sort (.param 0)).instL [u]) (m := .const `Quot [u]) hQT
        (y := .fty (.cnil `Quot `Quot.mk [u]) tα y) (by
          unfold RealAt
          exact ⟨⟨u, obs_sort.2 ⟨u, rfl, lv_refl⟩⟩, u, RealAt.down_univ y hy (real_univ_of_sort hx1) .refl⟩)
      rw [← instL_forallTel, ← quot_ty, ← htyQ] at hrealF
      have hrow := (rowO_fix hP `Quot [u] _).2 ⟨⟨[u], hlsu, lvs_refl _, hPc _ `Quot _ (by decide) ▸ .inl (by
        rw [coreRow, if_neg (by decide), if_neg (by decide), if_pos rfl]
        exact ⟨_, _, u, rfl, .inr ⟨y, hy, rfl⟩⟩)⟩, ciQ, hcQ, hrealF⟩
      exact Down.self ((raw_appN [A, R] (.const `Quot [u]) _).2
        ⟨_, hrow, .cons ⟨.inl hA.symm, hxA⟩ (.cons ⟨.inl hR.symm, hxR⟩ .nil)⟩)
    -- the `Quot.mk α r a` chain: its one field
    let ch : Tok := .carg (((VExpr.bvar 1).instL [u]).subst ((Subst.id.cons tα).cons tr)) ta xa'
      (.cnil `Quot `Quot.mk [u])
    by_cases hu0 : u ≈ .zero
    · -- `α` is a proposition: `a` and the chain carry nothing
      have hxa0 : xa' = [] := nil_of_real_prop hu0 (real_univ_of_sort hx1) (fun _ => Iff.rfl) hx6
      subst hxa0
      obtain rfl : x = [] := by
        cases x with
        | nil => rfl
        | cons b _ => obtain ⟨_, h⟩ := Down.nonempty (hxa b (.head _)); exact nomatch h
      have hmkT : TelRaw K (rowO K P) (quotMkTel.map (VExpr.instL [u])) .id ρnil
          [(_, tα, xα), (_, tr, xr), (_, ta, [])] _ _ := .cons ht1 hx1 (.cons ht2 hx2 (.cons ht6 hx6 .nil))
      have hmk := hasType_appN_tel (res := VExpr.instL [u]
        (.app (.app (.const `Quot [.param 0]) (.bvar 2)) (.bvar 1))) hmkT
        (hasType_const_tel hcM (htyM.trans quotMk_ty) hlsu (by rw [huM]; rfl))
      have hLT : TelRaw K (rowO K P) (quotLiftTel.map (VExpr.instL [u, v])) .id ρnil
          [(_, tα, xα), (_, tr, xr), (_, tβ, xβ), (_, tf, xf'), (_, th, xh), (_, _, [])] _ _ :=
        .cons ht1 hx1 (.cons ht2 hx2 (.cons ht3 hx3 (.cons ht4 hx4 (.cons ht5 hx5
          (.cons hmk trivial .nil)))))
      have hrealL := real_lamN_id (res := (VExpr.bvar 3).instL [u, v]) (m := .const `Quot.lift [u, v]) hLT hreal
      rw [← instL_forallTel, ← quotLift_ty, ← htyL] at hrealL
      have hLrow := (rowO_fix hP `Quot.lift [u, v] _).2 ⟨⟨[u, v], hls, lvs_refl _, hPc _ `Quot.lift _ (by decide) ▸ .inl (by
        rw [coreRow, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_pos rfl]
        exact ⟨_, _, _, _, _, _, _, _, ta, _, _, [], y, rfl, .inr ⟨u, v, rfl, hu0, rfl⟩, D, t, [],
          Ent.mem _ hfm, hta, fun b hb => nomatch hb⟩)⟩, ciL, hcL, hrealL⟩
      refine Down.self ?_
      rw [show quotIotaL.instL [u, v] = appN (.const `Quot.lift [u, v]) [.bvar 5, .bvar 4, .bvar 3,
        .bvar 2, .bvar 1, appN (.const `Quot.mk [u]) [.bvar 5, .bvar 4, .bvar 0]] from rfl]
      exact (raw_appN _ _ _).2 ⟨_, hLrow, .cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
        fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
        fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
        fun b hb => nomatch hb⟩ .nil)))))⟩
    · -- `α` is not a proposition: `q` observes the chain of its field
      have hmkT : TelRaw K (rowO K P) (quotMkTel.map (VExpr.instL [u])) .id ρnil
          [(_, tα, xα), (_, tr, xr), (_, ta, xa')] _ _ := .cons ht1 hx1 (.cons ht2 hx2 (.cons ht6 hx6 .nil))
      have hmk := hasType_appN_tel (res := VExpr.instL [u]
        (.app (.app (.const `Quot [.param 0]) (.bvar 2)) (.bvar 1))) hmkT
        (hasType_const_tel hcM (htyM.trans quotMk_ty) hlsu (by rw [huM]; rfl))
      have hchreal : ∀ {σ : Subst} {ρ : SEnv} (A R : VExpr), A.subst σ = tα → R.subst σ = tr →
          (∀ b ∈ xα, Down K (Raw K (rowO K P) A σ ρ) b) →
          (∀ b ∈ xr, Down K (Raw K (rowO K P) R σ ρ) b) →
          RealAt K (Obs K (rowO K P) (.app (.app (.const `Quot [u]) A) R) σ ρ)
            (appN (.const `Quot.mk [u]) [tα, tr, ta]) (.app (.app (.const `Quot [u]) tα) tr) ch := by
        intro σ ρ A R hA hR hxA hxR
        unfold RealAt
        refine ⟨?_, RealAtL.mono (fun y hy => ?_) xa' hx6, by unfold RealCh; trivial⟩
        · unfold ChainOK
          refine ⟨u, _, ciM, .app (.app (.const `Quot [u]) tα) tr, [tα, tr], hu0, hind A R hA hR hxA hxR, hcM,
            ?_, rfl, .cons (.inl rfl) (.cons (.inl rfl) .nil), ?_, fun h => absurd h hηQ, ?_⟩
          · unfold chainArgs; rw [htyM]; rfl
          · unfold chainArgs; rw [htyM]; exact hmk
          · intro k hk
            obtain rfl : k = 0 := by simp [Tok.chain] at hk; omega
            refine ⟨ht6, _, ?B, ?p, .inl rfl⟩
            case p =>
              show piInst (ciM.type.instL [u]) .id _ = _
              rw [htyM]; rfl
        · obtain ⟨L, hL, e⟩ := hy
          exact hfty A R hA hR hxA hxR y (Ent.weaken hL e)
      have hrealM := real_lamN_id (m := .const `Quot.mk [u]) (res := VExpr.instL [u]
        (.app (.app (.const `Quot [.param 0]) (.bvar 2)) (.bvar 1))) hmkT
        (hchreal (.bvar 2) (.bvar 1) rfl rfl (fun b hb => Down.self hb) (fun b hb => Down.self hb))
      rw [← instL_forallTel, ← quotMk_ty, ← htyM] at hrealM
      have hMrow := (rowO_fix hP `Quot.mk [u] _).2 ⟨⟨[u], hlsu, lvs_refl _, hPc _ `Quot.mk _ (by decide) ▸ .inl (by
        rw [coreRow, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
        exact ⟨_, _, _, _, _, _, _, _, _, u, rfl, rfl⟩)⟩, ciM, hcM, hrealM⟩
      have hLT : TelRaw K (rowO K P) (quotLiftTel.map (VExpr.instL [u, v])) .id ρnil
          [(_, tα, xα), (_, tr, xr), (_, tβ, xβ), (_, tf, xf'), (_, th, xh), (_, _, [ch])] _ _ :=
        .cons ht1 hx1 (.cons ht2 hx2 (.cons ht3 hx3 (.cons ht4 hx4 (.cons ht5 hx5
          (.cons hmk ⟨hchreal (.bvar 4) (.bvar 3) rfl rfl (fun b hb => Down.self hb)
            (fun b hb => Down.self hb), trivial⟩ .nil)))))
      have hrealL := real_lamN_id (res := (VExpr.bvar 3).instL [u, v]) (m := .const `Quot.lift [u, v]) hLT hreal
      rw [← instL_forallTel, ← quotLift_ty, ← htyL] at hrealL
      have hLrow := (rowO_fix hP `Quot.lift [u, v] _).2 ⟨⟨[u, v], hls, lvs_refl _, hPc _ `Quot.lift _ (by decide) ▸ .inl (by
        rw [coreRow, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
          if_pos rfl]
        exact ⟨_, _, _, _, _, _, _, _, ta, _, _, xa', y, rfl,
          .inl ⟨_, _, Ent.mem _ (List.mem_singleton_self _)⟩, D, t, x,
          Ent.mem _ hfm, hta,
          fun b hb => let ⟨_, hL, e⟩ := hxa b hb; Ent.weaken hL e⟩)⟩, ciL, hcL, hrealL⟩
      refine Down.self ?_
      rw [show quotIotaL.instL [u, v] = appN (.const `Quot.lift [u, v]) [.bvar 5, .bvar 4, .bvar 3,
        .bvar 2, .bvar 1, appN (.const `Quot.mk [u]) [.bvar 5, .bvar 4, .bvar 0]] from rfl]
      refine (raw_appN _ _ _).2 ⟨_, hLrow, .cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
        fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
        fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl,
        fun b hb => ?_⟩ .nil)))))⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact Down.self ((raw_appN _ _ _).2 ⟨_, hMrow, .cons ⟨.inl rfl, fun b hb => Down.self hb⟩
        (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ (.cons ⟨.inl rfl, fun b hb => Down.self hb⟩ .nil))⟩)

end Core

/-- At a constant that is not a core name, the base rows are its delta rows. -/
theorem baseRows_delta {K : Base} {c : Name} (hnc : c ∉ coreNames) (O : Oracle) :
    baseRows K O c = deltaRows K O c := by
  funext ls τ
  exact propext (or_iff_right (coreRow_empty fun h => hnc (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    simp only [coreNames, List.mem_cons, List.mem_nil_iff, or_false]
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp)))

/-- The four core equations are sound for rows that agree with the base rows at the core names. -/
theorem coreRule_sound {K : Base} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
    (hK : CoreEnv K.env) {P : RowKind} (hP : P.Mono)
    (hPc : ∀ O c ls, c ∈ coreNames → P O c ls = baseRows K O c ls) (hηQ : ¬K.etaT `Quot) {df : VDefEq}
    (h : df ∈ coreDefeqs) (hd : K.env.defeqs df) : DefeqSound K (rowO K P) df := by
  simp only [coreDefeqs, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact eqRec_sound henv hΓ₀ hK hP hPc hd
  · exact iffRec_sound henv hΓ₀ hK hP hPc hd
  · exact nonemptyRec_sound henv hΓ₀ hK hP hPc hd
  · exact quotLift_sound henv hΓ₀ hK hP hPc hd hηQ

/-- 5c: chain inversion for every ordered environment whose declared defeqs are the four core ι
equations and unique δ rows of non-core constants typed at their declared type. -/
theorem injChain_of_core {env : VEnv} (henv : env.Ordered) (hcore : CoreEnv env)
    (hdf : ∀ df, env.defeqs df → df ∈ coreDefeqs ∨ ∃ c ci, DeltaRow df c ∧ env.constants c = some ci ∧
      ci.type = df.type ∧ ∀ df', env.defeqs df' → DeltaRow df' c → df' = df) :
    env.InjChain := by
  refine injChain_of_rows (fun _ => False) henv baseRows baseRows_mono fun {U Γ} hΓ df hd => ?_
  rcases hdf df hd with h | ⟨c, ci, hrow, hc, hty, huniq⟩
  · exact coreRule_sound (K := ⟨env, U, Γ, fun _ => False⟩) henv hΓ hcore (baseRows_mono _)
      (fun _ _ _ _ => rfl) id h hd
  · exact deltaSound (K := ⟨env, U, Γ, fun _ => False⟩) henv hΓ (baseRows_mono _) hrow hd hc hty
      (baseRows_delta (hcore.noDelta df hd c hrow)) huniq


/-- The core environment meets 5c's hypotheses: so chain inversion holds for `baseU` once it is shown
ordered (c34's `checkEnvK_ordered` covers every `CheckEnvK` environment, `baseU` first). -/
theorem coreEnv_coreEnv : CoreEnv coreEnv where
  noDelta df h c hc := by
    simp only [coreEnv, coreDefeqs, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> cases hc
  consts _ _ h := h

theorem injChain_coreEnv (h : coreEnv.Ordered) : coreEnv.InjChain :=
  injChain_of_core h coreEnv_coreEnv fun _ h => .inl h

end Glued
end VEnv
end Lean4Lean
