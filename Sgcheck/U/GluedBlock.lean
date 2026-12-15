import Sgcheck.U.GluedCore

/-! # Block rows

Rows for the constants of an inductive block, read off the block's own rules. This file starts with the rule that
needs no row: a declared equation whose result type is a proposition is sound because no token is realizable at
a proposition, so both sides observe nothing. -/

namespace Lean4Lean
namespace VEnv
namespace Glued
open VExpr Soulgem Soulgem.Core Lean4Lean.VEnv.Infer

section PropRule
variable {K : Base} {O : Oracle} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))
include henv hΓ₀

/-- The context a telescope's arguments reach is the telescope itself, reversed, over the base context. -/
theorem TelRaw.fitsR {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {res : VExpr}
    {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)}
    (htel : TelRaw K O tel σ ρ es σ' ρ') : ∀ {Γ0 : List VExpr},
    OnCtx Γ0 (E.IsType K.U) → E.IsType K.U Γ0 (forallTel tel res) → Fits K O Γ0 σ σ ρ →
    OnCtx (tel.reverse ++ Γ0) (E.IsType K.U) ∧ Fits K O (tel.reverse ++ Γ0) σ' σ' ρ' := by
  induction htel with
  | nil => exact fun hΓ _ hf => ⟨hΓ, hf⟩
  | @cons A tel σ σ' ρ ρ' t x es ht hx _ ih =>
    intro Γ0 hΓ hT hf
    obtain ⟨⟨u, hA⟩, ⟨v, hB⟩⟩ := IsType.forallE_inv hE hT
    have sA : Sound K O Γ0 A A (.sort u) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hA)
    have hΓ' : OnCtx (A :: Γ0) (E.IsType K.U) := ⟨hΓ, u, hA⟩
    have := ih hΓ' ⟨v, hB⟩ (Fits.cons' henv hΓ₀ hf (hA.mono hv.le) sA ht ((realAtL_iff x).1 hx))
    rwa [List.reverse_cons, List.append_assoc]

/-- No token is realizable at a type that has type `Prop` in a context the substitution fits. -/
theorem not_real_prop {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) {Γ : List VExpr} {P m T : VExpr}
    {σ : Subst} {ρ : SEnv} (hΓ : OnCtx Γ (E.IsType K.U)) (hP : E.HasType K.U Γ P (.sort .zero))
    (hf : Fits K O Γ σ σ ρ) (τ : Tok) : ¬RealAt K (Obs K O P σ ρ) m T τ := by
  have sp : Sound K O Γ P P (.sort .zero) := sound henv hΓ₀ hv (IsDefEq.strong hE hΓ hP)
  refine RealAt.prop_empty τ (fun τ' ⟨L, hL, hle⟩ => ?_)
  exact ⟨_, _, RealAt.down_univ τ' hle (fun c hc => RealAt.mono (fun _ h => obs_sort.1 h) c
    ((sp σ σ ρ hf).2.1 c (hL c hc))) .refl⟩

omit henv hΓ₀ in
/-- An observation set with no raw token observes nothing. -/
theorem obs_empty {M : VExpr} {σ : Subst} {ρ : SEnv} (h : ∀ τ, ¬Raw K O M σ ρ τ) (τ : Tok) :
    ¬Obs K O M σ ρ τ := by
  rintro ⟨x, hx, he⟩
  have hx0 : x = [] := List.eq_nil_iff_forall_not_mem.2 fun b hb => h b (hx b hb)
  subst hx0
  exact absurd (nil_of_ent_nil (x := [τ]) fun b hb => by rw [List.mem_singleton.1 hb]; exact he)
    (List.cons_ne_nil _ _)

/-- The Prop rule: a declared equation between two λ-telescopes whose result type is a proposition is sound,
since neither side observes anything. The facts are at one prefix `E` (the rule's stage in a walk); what the rule
says does not depend on the prefix it is read at. -/
theorem propRule_sound {df : VDefEq} {tel : List VExpr} {lb rb res : VExpr}
    (heq : df.lhs = lamTelE tel lb ∧ df.rhs = lamTelE tel rb ∧ df.type = forallTel tel res)
    {E : VEnv} (hE : E.Ordered) (hv : Valid K O E) (hwf : df.WF E)
    (hprop : E.HasType df.uvars tel.reverse res (.sort .zero)) :
    DefeqSound K O df := by
  intro _ _ _ _ _ ls hls hlen σ₁ σ₂ ρ
  have hnil : OnCtx ([] : List VExpr) (E.IsType K.U) := trivial
  have hP : E.HasType K.U (tel.map (VExpr.instL ls)).reverse (res.instL ls) (.sort .zero) := by
    have := hprop.instL hls; rw [List.map_reverse] at this; exact this
  -- every raw token of a closed side is `lamN es y` with `y` realizable at the proposition `res`
  have none : ∀ {s b : VExpr}, s = lamTelE tel b → E.HasType df.uvars [] s df.type →
      ∀ τ, ¬Raw K O (s.instL ls) .id ρnil τ := by
    intro s b es hs τ hτ
    have hr := real_closed henv hΓ₀ hE hv (hs.instL hls) .id ρnil τ hτ
    rw [subst_id, subst_id] at hr
    obtain ⟨w, hTy⟩ := IsDefEq.isType hE hnil (hs.instL hls)
    rw [es, instL_lamTelE] at hτ hr
    rw [heq.2.2, instL_forallTel] at hr hTy
    obtain ⟨es', σ', ρ', y, rfl, htel, -⟩ := (raw_lamTel _ _ _ _ _).1 hτ
    have hm := (hs.instL hls)
    rw [es, heq.2.2, instL_lamTelE, instL_forallTel] at hm
    have hm' : K.env.HasType K.U K.Γ ((lamTelE (tel.map (VExpr.instL ls)) (b.instL ls)).subst .id)
        ((forallTel (tel.map (VExpr.instL ls)) (res.instL ls)).subst .id) := by
      rw [subst_id, subst_id]; exact (hm.mono hv.le).weak0 henv
    have hyr := real_lamN_inv henv hΓ₀ hE hv htel hnil ⟨w, hTy⟩ (fits_nil _ _ _) hm'
      (by rw [subst_id, subst_id]; exact hr)
    obtain ⟨hΓ1, hf1⟩ := TelRaw.fitsR henv hΓ₀ hE hv htel hnil ⟨w, hTy⟩ (fits_nil _ _ _)
    rw [List.append_nil] at hΓ1 hf1
    exact not_real_prop henv hΓ₀ hE hv hΓ1 hP hf1 y hyr
  have hl := none heq.1 hwf.1
  have hr := none heq.2.1 hwf.2
  have hcl := (IsDefEq.closedN hE hwf.1 trivial).instL (ls := ls)
  have hcr := (IsDefEq.closedN hE hwf.2 trivial).instL (ls := ls)
  intro τ
  exact ⟨fun h => (obs_empty (fun τ' h' => hl τ' (Raw_closed0 hcl h')) τ h).elim,
    fun h => (obs_empty (fun τ' h' => hr τ' (Raw_closed0 hcr h')) τ h).elim⟩

end PropRule

/-! ## Rows of a block

The rows of a block's constants are read off its normalized telescopes and its own ι rules. The type former
observes its head with its arguments and the types of its constructors' fields; a constructor observes the chain of
its fields; a recursor observes the right side of the ι rule whose constructor chain its major entails. -/

/-- The substitution a list of entries reaches from `σ` (as `TelRaw`). -/
def entσ : Subst → List (VExpr × VExpr × List Tok) → Subst
  | σ, [] => σ
  | σ, e :: es => entσ (σ.cons e.2.1) es

/-- The semantic environment a list of entries reaches from `ρ` (as `TelRaw`). -/
def entρ : SEnv → List (VExpr × VExpr × List Tok) → SEnv
  | ρ, [] => ρ
  | ρ, e :: es => entρ (ρ.cons (· ∈ e.2.2)) es

theorem TelRaw.ent {K : Base} {O : Oracle} {tel : List VExpr} {σ σ' : Subst} {ρ ρ' : SEnv}
    {es : List (VExpr × VExpr × List Tok)} (h : TelRaw K O tel σ ρ es σ' ρ') :
    σ' = entσ σ es ∧ ρ' = entρ ρ es := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ih

theorem TelRaw.monoO {K : Base} {O O' : Oracle} (hO : ∀ c ls τ, O c ls τ → O' c ls τ) {tel : List VExpr}
    {σ σ' : Subst} {ρ ρ' : SEnv} {es : List (VExpr × VExpr × List Tok)} (h : TelRaw K O tel σ ρ es σ' ρ') :
    TelRaw K O' tel σ ρ es σ' ρ' := by
  induction h with
  | nil => exact .nil
  | cons ht hx _ ih =>
    exact .cons ht (RealAtL.mono (fun τ hτ => Down.mono (Raw_monoO hO _ _ _) hτ) _ hx) ih

open Soulgem.Spec in
/-- `I ps` under `d` binders: the η block's type applied to its parameters. -/
def _root_.Soulgem.Spec.SBlock.Sd (b : SBlock) (d : Nat) : VExpr :=
  Soulgem.Spec.appN (.const (b.types[0]!).name (ownLevels b.uvars)) (Soulgem.Spec.vars d 0 b.nparams)

open Soulgem.Spec in
/-- The telescope of the ι rule of constructor `q` of member `d`: the shared binders, then the fields. -/
def iotaTel (b : SBlock) (d q : Nat) : List VExpr := b.preTel ++ (b.rulePieces d q).1

open Soulgem.Spec in
/-- The right side of that ι rule, under its telescope. -/
def iotaRhs (b : SBlock) (d q : Nat) : VExpr := (b.rulePieces d q).2.2.2.2

open Soulgem.Spec in
/-- Constructor `c` of member `j` at levels `ls` observes the chain of its field entries. -/
def ctorRow (b : SBlock) (j : Nat) (c : SCtor) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ esP esF, τ = lamN (esP ++ esF) (mkChain esF (.cnil (b.types[j]!).name c.name ls)) ∧
    esP.length = b.nparams ∧ esF.length = c.fields.length

open Soulgem.Spec in
/-- Member `j`'s type former at levels `ls` observes its head with its arguments, and the type of each
constructor's next field after a field prefix (`fty`), observed as that field type is. -/
def typeRow (K : Base) (b : SBlock) (j : Nat) (O : Oracle) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ esP esI e, τ = lamN (esP ++ esI) e ∧ esP.length = b.nparams ∧
    esI.length = (b.types[j]!).indices.length ∧
    (∃ (σ : Subst) (ρ : SEnv), TelRaw K O ((b.params ++ (b.types[j]!).indices).map (VExpr.instL ls)) .id ρnil
      (esP ++ esI) σ ρ) ∧
    (e = .ind (b.types[j]!).name (b.level.inst ls) ((esP ++ esI).map fun e => (e.1, e.2.1)) ∨
      ∃ c ∈ (b.types[j]!).ctors, ∃ k < c.fields.length, ∃ fE y, fE.length = k ∧
        e = .fty (mkChain fE (.cnil (b.types[j]!).name c.name ls))
          (((c.fields[k]!).ty.instL ls).subst (entσ .id (esP ++ fE))) y ∧
        Down K (Raw K O ((c.fields[k]!).ty.instL ls) (entσ .id (esP ++ fE)) (entρ ρnil (esP ++ fE))) y)

open Soulgem.Spec in
/-- The constructor of the ι rule `(d, q)`. -/
def iCtor (b : SBlock) (d q : Nat) : SCtor := (b.types[d]!).ctors[q]!

open Soulgem.Spec in
/-- Member `d`'s recursor at levels `ls`: when the major entails the chain of constructor `q` with field
entries `fE`, it observes the right side of `q`'s ι rule at the parameters, motives, minors and `fE`, these
entries arguments of the rule's telescope. -/
def recRowM0 (K : Base) (b : SBlock) (d : Nat) (O : Oracle) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ (esPre esIdx : List (VExpr × VExpr × List Tok)) (maj : VExpr × VExpr × List Tok) (q : Nat)
    (fE : List (VExpr × VExpr × List Tok)) (y : Tok) (σ' : Subst) (ρ' : SEnv),
    τ = lamN (esPre ++ esIdx ++ [maj]) y ∧
    esPre.length = b.pre ∧ esIdx.length = (b.types[d]!).indices.length ∧
    q < (b.types[d]!).ctors.length ∧
    TelRaw K O ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil (esPre ++ fE) σ' ρ' ∧
    Ent K maj.2.2 (mkChain fE (.cnil (b.types[d]!).name ((b.types[d]!).ctors[q]!).name
      (b.blockLevels.map (VLevel.inst ls)))) ∧
    Raw K O ((iotaRhs b d q).instL ls) σ' ρ' y

open Soulgem.Spec in
/-- A block whose level may be zero, whose member `d` has one constructor, each of whose
fields is a proposition or an index variable, reduces on any major (as `Eq.rec` does). A field that is an index
variable is tied to its index entry: same term, convertible types, tokens below the index entry's. -/
def M3Link (K : Base) (b : SBlock) (d q : Nat) (esIdx fE : List (VExpr × VExpr × List Tok)) : Prop :=
  b.level.isNeverZero = false ∧ (b.types[d]!).ctors.length = 1 ∧
  ∀ a < (iCtor b d q).fields.length, ((iCtor b d q).fields[a]!).sort.isAlwaysZero = true ∨
    ∃ j < esIdx.length, (iCtor b d q).idx[j]? =
        some (Spec.var (b.nparams + (iCtor b d q).fields.length) (b.nparams + a)) ∧
      (fE[a]!).2.1 = (esIdx[j]!).2.1 ∧ TyEq K K.Γ (fE[a]!).1 (esIdx[j]!).1 ∧
      ∀ t ∈ (fE[a]!).2.2, Down K (· ∈ (esIdx[j]!).2.2) t

open Soulgem.Spec in
/-- Member `d`'s recursor at levels `ls` for a block whose level may be zero: the same shape as `recRowM0`, with
`M3Link` in place of the major's chain. -/
def recRowM3 (K : Base) (b : SBlock) (d : Nat) (O : Oracle) (ls : List VLevel) (τ : Tok) : Prop :=
  ∃ (esPre esIdx : List (VExpr × VExpr × List Tok)) (maj : VExpr × VExpr × List Tok) (q : Nat)
    (fE : List (VExpr × VExpr × List Tok)) (y : Tok) (σ' : Subst) (ρ' : SEnv),
    τ = lamN (esPre ++ esIdx ++ [maj]) y ∧
    esPre.length = b.pre ∧ esIdx.length = (b.types[d]!).indices.length ∧
    q < (b.types[d]!).ctors.length ∧
    TelRaw K O ((iotaTel b d q).map (VExpr.instL ls)) .id ρnil (esPre ++ fE) σ' ρ' ∧
    M3Link K b d q esIdx fE ∧
    Raw K O ((iotaRhs b d q).instL ls) σ' ρ' y

open Soulgem.Spec in
/-- The projection of field `a` of an η block's constructor `c` as a function of the parameters and the major
(`Sd n :: params.reverse`). -/
def _root_.Soulgem.Spec.SBlock.projB (b : SBlock) (c : SCtor) (a : Nat) : VExpr :=
  b.projVM 0 c (b.nparams + 1) (Spec.var (b.nparams + 1) b.nparams) a

open Soulgem.Spec in
/-- The recursor of an η type, on a major whose field entries carry no tokens, observes the right
side of the ι rule at fields convertible to the projections of the major (as the η rule makes them). The major is a
term of the type former at the parameters, with no condition on its tokens. -/
def recRowM2 (K : Base) (b : SBlock) (d : Nat) (O : Oracle) (ls : List VLevel) (τ : Tok) : Prop :=
  d = 0 ∧ K.etaT (b.types[d]!).name ∧ ∃ c, b.etaCtor? = some c ∧
  ∃ (esPre esIdx : List (VExpr × VExpr × List Tok)) (maj : VExpr × VExpr × List Tok)
    (fE : List (VExpr × VExpr × List Tok)) (y : Tok) (σ' : Subst) (ρ' : SEnv),
    τ = lamN (esPre ++ esIdx ++ [maj]) y ∧
    esPre.length = b.pre ∧ esIdx.length = (b.types[d]!).indices.length ∧
    TelRaw K O ((iotaTel b d 0).map (VExpr.instL ls)) .id ρnil (esPre ++ fE) σ' ρ' ∧
    (∀ f ∈ fE, f.2.2 = []) ∧ K.env.HasType K.U K.Γ maj.2.1 maj.1 ∧
    TyEq K K.Γ maj.1 (((b.Sd b.nparams).instL (b.blockLevels.map (VLevel.inst ls))).subst
      (entσ .id (esPre.take b.nparams))) ∧
    (∀ a < c.fields.length, TmEq K (fE[a]!).1 (fE[a]!).2.1
      (((b.projB c a).instL (b.blockLevels.map (VLevel.inst ls))).subst
        ((entσ .id (esPre.take b.nparams)).cons maj.2.1))) ∧
    Raw K O ((iotaRhs b d 0).instL ls) σ' ρ' y

open Soulgem.Spec in
/-- Member `d`'s recursor at levels `ls`: `recRowM0`, the zero-level form or the η form. -/
def recRow (K : Base) (b : SBlock) (d : Nat) (O : Oracle) (ls : List VLevel) (τ : Tok) : Prop :=
  recRowM0 K b d O ls τ ∨ recRowM3 K b d O ls τ ∨ recRowM2 K b d O ls τ

open Soulgem.Spec in
/-- The rows of the tabled blocks `bs`. -/
def blockRows (K : Base) (bs : List SBlock) : RowKind := fun O c ls τ =>
  ∃ b ∈ bs, (∃ j < b.ntypes, c = (b.types[j]!).name ∧ typeRow K b j O ls τ) ∨
    (∃ j < b.ntypes, ∃ c' ∈ (b.types[j]!).ctors, c = c'.name ∧ ctorRow b j c' ls τ) ∨
    (∃ d < b.ntypes, c = b.recName d ∧ recRow K b d O ls τ)

open Soulgem.Spec in
theorem blockRows_mono (K : Base) (bs : List SBlock) : (blockRows K bs).Mono := by
  intro O O' hO c ls τ ⟨b, hb, h⟩
  refine ⟨b, hb, ?_⟩
  rcases h with ⟨j, hj, hc, esP, esI, e, h1, h2, h3, ⟨σT, ρT, hTel⟩, h4⟩ | h | ⟨d, hd, hc, h7⟩
  · refine .inl ⟨j, hj, hc, esP, esI, e, h1, h2, h3, ⟨σT, ρT, hTel.monoO hO⟩, ?_⟩
    rcases h4 with h4 | ⟨c', hc', k, hk, fE, y, h5, h6, h7⟩
    · exact .inl h4
    · exact .inr ⟨c', hc', k, hk, fE, y, h5, h6, Down.mono (Raw_monoO hO _ _ _) h7⟩
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨d, hd, hc, ?_⟩)
    rcases h7 with ⟨esPre, esIdx, maj, q, fE, y, σ', ρ', h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨esPre, esIdx, maj, q, fE, y, σ', ρ', h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨hd0, hηT, c, hc, esPre, esIdx, maj, fE, y, σ', ρ', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · exact .inl ⟨esPre, esIdx, maj, q, fE, y, σ', ρ', h1, h2, h3, h4, h5.monoO hO, h6, Raw_monoO hO _ _ _ _ h7⟩
    · exact .inr (.inl ⟨esPre, esIdx, maj, q, fE, y, σ', ρ', h1, h2, h3, h4, h5.monoO hO, h6,
        Raw_monoO hO _ _ _ _ h7⟩)
    · exact .inr (.inr ⟨hd0, hηT, c, hc, esPre, esIdx, maj, fE, y, σ', ρ', h1, h2, h3, h4.monoO hO, h5, h6, h7, h8,
        Raw_monoO hO _ _ _ _ h9⟩)

end Glued
end VEnv
end Lean4Lean
