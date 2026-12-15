import Sgcheck.U.Glued

/-! # Oracles built from rows (blueprint layer 5)

A constant's rows are given by a row kind `P` at some well-formed level list equivalent to the requested one,
filtered by realizability at the constant's declared type (the blueprint's positive filter). The filter makes
every constant realizable at its type by construction, and the level closure makes rows stable under level
equivalence once the type is typed in a valid prefix. So every constant step of an `Ordered` environment keeps
the oracle valid with no work per constant (`valid_rowO`), and what remains is each declared defeq
(`DefeqSound`). Delta rows are the first instance (`deltaSound`). -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem

/-! ## Spines and telescopes -/

/-- A curried observation: one function token per entry `(D, t, x)`. -/
def lamN : List (VExpr × VExpr × List Tok) → Tok → Tok
  | [], y => y
  | (D, t, x) :: es, y => .lam D t x (lamN es y)

/-- The entries `es` are arguments a λ-telescope over `tel` accepts under `σ, ρ`: each typed at its domain, its
observations realizable there. The telescope then sits at `σ', ρ'`. -/
inductive TelRaw (K : Base) (O : Oracle) :
    List VExpr → Subst → SEnv → List (VExpr × VExpr × List Tok) → Subst → SEnv → Prop where
  | nil {σ : Subst} {ρ : SEnv} : TelRaw K O [] σ ρ [] σ ρ
  | cons {A : VExpr} {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv} {t : VExpr} {x : List Tok}
      {es : List (VExpr × VExpr × List Tok)} :
      K.env.HasType K.U K.Γ t (A.subst σ) → RealAtL K (Down K (Raw K O A σ ρ)) t (A.subst σ) x →
      TelRaw K O tel (σ.cons t) (ρ.cons (· ∈ x)) es σ' ρ' →
      TelRaw K O (A :: tel) σ ρ ((A.subst σ, t, x) :: es) σ' ρ'

section Spine
variable {K : Base} {O : Oracle}

theorem raw_appN {σ : Subst} {ρ : SEnv} : ∀ (as : List VExpr) (f : VExpr) (y : Tok),
    Raw K O (appN f as) σ ρ y ↔ ∃ es : List (VExpr × VExpr × List Tok), Raw K O f σ ρ (lamN es y) ∧
      List.Forall₂ (fun e a => TmEq K e.1 e.2.1 (a.subst σ) ∧ ∀ b ∈ e.2.2, Down K (Raw K O a σ ρ) b) es as
  | [], f, y => ⟨fun h => ⟨[], h, .nil⟩, fun ⟨es, h, h2⟩ => by cases h2; exact h⟩
  | a :: as, f, y => by
    show Raw K O (appN (.app f a) as) σ ρ y ↔ _
    rw [raw_appN as (.app f a) y]
    constructor
    · rintro ⟨es, hf, h2⟩
      obtain ⟨D, t, x, hf, ht, hx⟩ := raw_app_iff.1 hf
      exact ⟨(D, t, x) :: es, hf, .cons ⟨ht, hx⟩ h2⟩
    · rintro ⟨_ | ⟨⟨D, t, x⟩, es⟩, hf, h2⟩
      · cases h2
      · cases h2 with
        | cons h1 h2 => exact ⟨es, raw_app_iff.2 ⟨D, t, x, hf, h1.1, h1.2⟩, h2⟩

theorem raw_lamTel : ∀ (tel : List VExpr) (b : VExpr) (σ : Subst) (ρ : SEnv) (τ : Tok),
    Raw K O (lamTelE tel b) σ ρ τ ↔
      ∃ es σ' ρ' y, τ = lamN es y ∧ TelRaw K O tel σ ρ es σ' ρ' ∧ Raw K O b σ' ρ' y
  | [], b, σ, ρ, τ => by
    refine ⟨fun h => ⟨[], σ, ρ, τ, rfl, .nil, h⟩, fun ⟨es, σ', ρ', y, e, ht, h⟩ => ?_⟩
    cases ht; subst e; exact h
  | A :: tel, b, σ, ρ, τ => by
    show Raw K O (.lam A (lamTelE tel b)) σ ρ τ ↔ _
    rw [raw_lam_iff]
    constructor
    · rintro ⟨t, x, y, rfl, ht, hx, hy⟩
      obtain ⟨es, σ', ρ', y', rfl, htel, hb⟩ := (raw_lamTel tel b _ _ y).1 hy
      exact ⟨_ :: es, σ', ρ', y', rfl, .cons ht hx htel, hb⟩
    · rintro ⟨es, σ', ρ', y, rfl, htel, hb⟩
      cases htel with
      | cons ht hx htel =>
        exact ⟨_, _, _, rfl, ht, hx, (raw_lamTel tel b _ _ _).2 ⟨_, _, _, _, rfl, htel, hb⟩⟩

/-- The arguments a telescope's entries carry. -/
def entArgs (es : List (VExpr × VExpr × List Tok)) : List VExpr := es.map (·.2.1)

/-- A curried token is realizable for `m` at a Π-telescope when its result is realizable for `m` applied to
the entries' arguments. -/
theorem real_lamN {res : VExpr} {y : Tok} : ∀ {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv}
    {es : List (VExpr × VExpr × List Tok)} {m : VExpr}, TelRaw K O tel σ ρ es σ' ρ' →
    RealAt K (Obs K O res σ' ρ') (appN m (entArgs es)) (res.subst σ') y →
    RealAt K (Obs K O (forallTel tel res) σ ρ) m ((forallTel tel res).subst σ) (lamN es y)
  | _, _, _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, _, m, .cons (t := t) (x := x) ht hx htel, h => by
    show RealAt K _ _ _ (.lam _ t x _)
    unfold RealAt
    exact ⟨RealAtL.mono (fun b hb => Down.self (raw_dom hb)) x hx, _,
      RealAt.mono (fun y' hy' => Down.self (raw_cod ht hx hy')) _
        (real_lamN (m := .app m t) htel h)⟩

/-- A curried token whose output lies below a set, as a join of curried tokens. -/
theorem Down.lamN {P Q : Tok → Prop} : ∀ (es : List (VExpr × VExpr × List Tok)) {y : Tok},
    (∀ y', Q y' → P (lamN es y')) → Down K Q y → Down K P (lamN es y)
  | [], _, H, h => Down.mono H h
  | (D, t, x) :: es, _, H, h =>
    Down.lam .refl (fun _ h'' => h'') (Down.lamN es (P := fun z => P (.lam D t x z)) H h)

end Spine

/-! ## Level lists -/

/-! ## Row oracles -/

/-- A row kind: the rows of each constant at each level list, given the oracle (rows may read other
constants). -/
abbrev RowKind := Oracle → Name → List VLevel → Tok → Prop

def RowKind.Mono (P : RowKind) : Prop :=
  ∀ O O' : Oracle, (∀ c ls τ, O c ls τ → O' c ls τ) → ∀ c ls τ, P O c ls τ → P O' c ls τ

/-- One round: `c`'s rows at `ls` are its `P`-rows at an equivalent well-formed level list, realizable at
`c`'s type. -/
def rowStep (K : Base) (P : RowKind) (O : Oracle) : Oracle := fun c ls τ =>
  (∃ ls', (∀ l ∈ ls', l.WF K.U) ∧ List.Forall₂ (· ≈ ·) ls' ls ∧ P O c ls' τ) ∧
  ∃ ci, K.env.constants c = some ci ∧
    RealAt K (Obs K O (ci.type.instL ls) .id (fun _ _ => False)) (.const c ls) (ci.type.instL ls) τ

def rowO (K : Base) (P : RowKind) : Oracle := lfpO (rowStep K P)

theorem rowO_fix {K : Base} {P : RowKind} (hP : P.Mono) (c : Name) (ls : List VLevel) (τ : Tok) :
    rowO K P c ls τ ↔ rowStep K P (rowO K P) c ls τ := by
  refine lfpO_fix (fun O O' hO c ls τ ⟨⟨ls', h1, h2, h3⟩, ci, h4, h5⟩ =>
    ⟨⟨ls', h1, h2, hP O O' hO c ls' τ h3⟩, ci, h4, RealAt.mono ?_ τ h5⟩) c ls τ
  exact fun τ' h => Down.mono (Raw_monoO hO _ _ _) h

/-- A declared defeq holds in the model at every valid ordered prefix that has it typed. -/
def DefeqSound (K : Base) (O : Oracle) (df : VDefEq) : Prop :=
  ∀ {E : VEnv}, E.Ordered → Valid K O E → E ≤ K.env → df.WF E →
    ∀ {ls : List VLevel}, (∀ l ∈ ls, l.WF K.U) → ls.length = df.uvars → ∀ σ₁ σ₂ ρ τ,
      Obs K O (df.lhs.instL ls) σ₁ ρ τ ↔ Obs K O (df.rhs.instL ls) σ₂ ρ τ

section Valid
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- A constant step keeps a row oracle valid: the new constant's row tokens are realizable at its type, and its
level-equivalent instances share their rows. -/
theorem Valid.addConst_rowO (hP : P.Mono) {E E' : VEnv} {n : Name} {ci : VConstant} (hE : E.Ordered)
    (hv : Valid K (rowO K P) E) (hci : ci.WF E) (hadd : E.addConst n ci = some E') (hle' : E' ≤ K.env) :
    Valid K (rowO K P) E' := by
  have hK : K.env.constants n = some ci := hle'.1 (addConst_self hadd)
  obtain ⟨u, hT⟩ := hci
  have hcl := IsDefEq.closedN hE hT trivial
  refine hv.addConst hadd hle' (fun _ _ σ ρ τ hτ => ?_) (fun hls hls' hlen heq τ hτ => ?_)
  · obtain ⟨_, ci', h1, h2⟩ := (rowO_fix hP _ _ τ).1 hτ
    rw [hK] at h1; cases h1
    rw [closed_subst hcl.instL]
    exact RealAt.mono (fun τ' ⟨L, h, le⟩ => ⟨L, fun b hb => Raw_closed0 hcl.instL (h b hb), le⟩) τ h2
  · obtain ⟨⟨ls0, h0, e0, hp⟩, ci', h1, h2⟩ := (rowO_fix hP _ _ τ).1 hτ
    rw [hK] at h1; cases h1
    have e := IsDefEq.instL_r (Γ := []) hE trivial hls hls' heq hT
    have eK := (e.mono ((addConst_le hadd).trans hle')).weak0 henv (Γ := K.Γ)
    refine Down.self ((rowO_fix hP _ _ τ).2 ⟨⟨ls0, h0, lvs_trans e0 heq, hp⟩, ci, hK, ?_⟩)
    exact RealAt.move (fun τ' h => (obs_closed henv hΓ₀ hE hv e .id .id _ τ').1 h)
      (tyReal_closed henv hΓ₀ hE hv (hT.instL hls') .id _) (.inr (.one eK))
      (IsDefEq.defeqDF eK (IsDefEq.constDF hK hls hls' hlen heq)) τ h2

/-- An ordered prefix of `K.env` whose declared defeqs are sound is valid for a row oracle. -/
theorem valid_rowO_le (hP : P.Mono) {E : VEnv} (hE : E.Ordered) (hle : E ≤ K.env)
    (hdf : ∀ df, E.defeqs df → DefeqSound K (rowO K P) df) : Valid K (rowO K P) E := by
  revert hle hdf
  induction hE with
  | empty => exact fun _ _ => Valid.empty
  | @const E n ci E' hE hci hadd ih =>
    intro hle hdf
    exact Valid.addConst_rowO henv hΓ₀ hP hE
      (ih ((addConst_le hadd).trans hle) fun df h => hdf df ((addConst_le hadd).2 h)) hci hadd hle
  | @defeq E df hE hdfw ih =>
    intro hle hdf
    have hv := ih (addDefEq_le.trans hle) fun df' h => hdf df' (addDefEq_le.2 h)
    exact hv.addDefEq hle (fun hls hlen σ₁ σ₂ ρ τ =>
      hdf df addDefEq_self hE hv (addDefEq_le.trans hle) hdfw hls hlen σ₁ σ₂ ρ τ)

/-- `K.env` is valid for a row oracle once its declared defeqs are sound. -/
theorem valid_rowO (hP : P.Mono) (hdf : ∀ df, K.env.defeqs df → DefeqSound K (rowO K P) df) :
    Valid K (rowO K P) K.env :=
  valid_rowO_le henv hΓ₀ hP henv .rfl hdf

end Valid

/-! ## Delta rows -/

/-- A constant observes the right sides of its delta rows in `K.env`. -/
def deltaRows (K : Base) : RowKind := fun O c ls τ =>
  ∃ df, K.env.defeqs df ∧ DeltaRow df c ∧ ls.length = df.uvars ∧
    Raw K O (df.rhs.instL ls) .id (fun _ _ => False) τ

theorem deltaRows_mono (K : Base) : (deltaRows K).Mono :=
  fun _ _ hO _ _ _ ⟨df, h1, h2, h3, h4⟩ => ⟨df, h1, h2, h3, Raw_monoO hO _ _ _ _ h4⟩

section Delta
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- A delta row is sound when `c`'s rows are exactly its delta rows, `df` is `c`'s only delta row, and `df`'s
type is `c`'s declared type. -/
theorem deltaSound (hP : P.Mono) {df : VDefEq} {c : Name} {ci : VConstant} (hrow : DeltaRow df c)
    (hK : K.env.defeqs df) (hc : K.env.constants c = some ci) (hty : ci.type = df.type)
    (hrows : ∀ O, P O c = deltaRows K O c)
    (huniq : ∀ df', K.env.defeqs df' → DeltaRow df' c → df' = df) : DefeqSound K (rowO K P) df := by
  intro E hE hv _ ⟨hl, hr⟩ ls hls hlen σ₁ σ₂ ρ τ
  have e1 : df.lhs.instL ls = .const c ls := by
    rw [hrow]; show VExpr.const c ((VLevel.params df.uvars).map (VLevel.inst ls)) = _
    rw [VLevel.inst_map_id hlen]
  rw [e1]
  have hcl := (IsDefEq.closedN hE hr trivial).instL (ls := ls)
  refine eqv_of henv hΓ₀ (fun τ hτ => ?_) (fun τ hτ => ?_) τ
  · obtain ⟨⟨ls0, h0, e0, hp⟩, _⟩ := (rowO_fix hP _ _ τ).1 hτ
    rw [hrows] at hp
    obtain ⟨df', h1, h2, h3, h4⟩ := hp
    obtain rfl := huniq df' h1 h2
    have e := IsDefEq.instL_r (Γ := []) hE trivial h0 hls e0 hr
    have hcl0 := (IsDefEq.closedN hE hr trivial).instL (ls := ls0)
    exact (obs_closed henv hΓ₀ hE hv e .id σ₂ ρ τ).1 (Down.self (Raw_closed0 hcl0 h4))
  · refine Down.self ((rowO_fix hP _ _ τ).2 ⟨⟨ls, hls, lvs_refl ls, ?_⟩, ci, hc, ?_⟩)
    · rw [hrows]; exact ⟨df, hK, hrow, hlen, Raw_closed0 hcl hτ⟩
    · rw [hty]
      have hrK : K.env.IsDefEq K.U K.Γ (.const c ls) (df.rhs.instL ls) (df.type.instL ls) := by
        have := IsDefEq.extra (Γ := K.Γ) hK hls hlen; rwa [e1] at this
      obtain ⟨u, hTy⟩ := IsDefEq.isType (Γ := []) hE trivial hr
      have r := real_closed henv hΓ₀ hE hv (hr.instL hls) .id (fun _ _ => False) τ (Raw_closed0 hcl hτ)
      rw [subst_id, subst_id] at r
      exact RealAt.conv τ (tyReal_closed henv hΓ₀ hE hv (hTy.instL hls) .id _) hrK.symm r

end Delta

open Glued in
/-- Chain inversion for an ordered environment whose declared defeqs are sound for a row oracle. -/
theorem injChain_of_rows {env : VEnv} (eta : Name → Prop) (henv : env.Ordered) (P : Base → RowKind)
    (hP : ∀ K, (P K).Mono)
    (hdf : ∀ {U : Nat} {Γ : List VExpr}, OnCtx Γ (env.IsType U) → ∀ df, env.defeqs df →
      DefeqSound ⟨env, U, Γ, eta⟩ (rowO ⟨env, U, Γ, eta⟩ (P ⟨env, U, Γ, eta⟩)) df) : env.InjChain :=
  injChain_of_valid eta henv fun hΓ => ⟨_, valid_rowO (K := ⟨_, _, _, _⟩) henv hΓ (hP _) (hdf hΓ)⟩

end Glued
end VEnv
end Lean4Lean
