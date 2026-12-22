module

public import Sgcheck.U.EtaL1
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # Structure η: the field tokens of one chain at the canonical entries -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

/-- The rule's data: a valid sub-environment with the block's η facts, the rule's levels and parameter entries. -/
structure RuleCtx (kp : Soulgem.Spec.KProfile) (K : Base) (O : Oracle) (E : VEnv) (b : SBlock) (c : SCtor) (ls : List VLevel)
    (esP : List (VExpr × VExpr × List Tok)) (σP : VExpr.Subst) (ρP : SEnv) : Prop where
  hKo : K.env.Ordered
  hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)
  hv : Valid K O E
  H : EtaEnv kp E b c
  hctx : CtxOK E b b.params.reverse b.nparams
  hls : ∀ l ∈ ls, l.WF K.U
  hlen : ls.length = b.uvars
  hTelP : TelRaw K O (b.params.map (VExpr.instL ls)) .id ρnil esP σP ρP

variable {K : Base} {O : Oracle} {E : VEnv} {b : SBlock} {c : SCtor} {ls : List VLevel}
  {esP : List (VExpr × VExpr × List Tok)} {σP : VExpr.Subst} {ρP : SEnv}

theorem RuleCtx.hesP {kp : Soulgem.Spec.KProfile} (R : RuleCtx kp K O E b c ls esP σP ρP) : esP.length = b.nparams := by
  rw [TelRaw.length_eq R.hTelP]; simp [nparams]

theorem RuleCtx.hσ {kp : Soulgem.Spec.KProfile} (R : RuleCtx kp K O E b c ls esP σP ρP) : σP = entσ .id esP := (TelRaw.ent R.hTelP).1

theorem RuleCtx.W0 {kp : Soulgem.Spec.KProfile} (R : RuleCtx kp K O E b c ls esP σP ρP) :
    Ctx.SubstEq K.env K.U K.Γ σP σP (b.params.reverse.map (VExpr.instL ls)) := by
  have := paramsSE R.hKo R.hΓ₀ R.hv.le R.H.toEtaBase R.hls R.hTelP b.nparams (Nat.le_refl _)
  rw [R.hσ]
  rwa [show b.params.take b.nparams = b.params from List.take_of_length_le (by simp [nparams]),
    show esP.take b.nparams = esP from List.take_of_length_le (by have := R.hesP; omega)] at this


theorem fty_rel {kp : Soulgem.Spec.KProfile} (R : RuleCtx kp K O E b c ls esP σP ρP) {Pt : Tok → Prop}
    (hPt : ∀ τ, Pt τ → Down K (TT K O b (b.types[0]!).name c.name ls (Spec.vars esP.length 0 b.nparams)
      (entσ .id esP) (entρ ρnil esP)) τ)
    {m : VExpr} {as : List (VExpr × VExpr)} {fE : List (VExpr × VExpr × List Tok)} {L : List VLevel}
    (hD : ChainData K E b c ls σP m as fE) {k : Nat} (hk : k < c.fields.length)
    {esC : List (VExpr × VExpr × List Tok)} {σC : VExpr.Subst} {ρC : SEnv}
    (hTelC : TelRaw K O (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) σP ρP esC σC ρC)
    (hC1 : esC.length = k)
    (hC2 : ∀ j (hj : j < esC.length), (esC[j]).1 = ((c.fields[j]!).ty.instL ls).subst
        (tσ σP (b.projms kp c ls (σP.cons m) j)) ∧ (esC[j]).2.1 = b.projm kp c ls (σP.cons m) j)
    (hC3 : ∀ j (hj : j < esC.length) (hj' : j < fE.length), ∀ u ∈ (fE[j]).2.2, u ∈ (esC[j]).2.2)
    {τ : Tok} (hτ : Pt (.fty (mkChain (fE.take k) (.cnil (b.types[0]!).name c.name L)) (fE[k]'(by rw [hD.hT]; exact hk)).1 τ)) :
    (∃ σ2, Fits K O ((b.fieldCtx c k).map (VExpr.instL ls)) σC σ2 ρC) ∧
      Down K (Raw K O (((c.fields[k]!).ty).instL ls) σC ρC) τ := by
  have hkf : k < fE.length := by rw [hD.hT]; exact hk
  obtain ⟨es', ls0, σ', ρ', fE', hwf0, hls0, hTel, hF, hlen, hFE, -, hd⟩ :=
    fty_data R.hKo R.hΓ₀ R.H.facts.ctors hPt hkf hτ
  have hrelP := paramsRelE R.hKo R.hΓ₀ R.hv.le R.H.toEtaBase R.hls hwf0 hls0 hTel R.hTelP
    hF R.hesP
  have hrelF := fields_relE R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls (blockLs_lsOf R.hlen) R.W0 hD (Nat.le_of_lt hk) hlen hFE hC1 hC2 hC3
  exact ⟨⟨_, (canon_fit R.hKo R.hΓ₀ R.H.ordered R.hv R.H.toEtaBase R.hls hk R.hTelP hTelC hrelP hrelF).1⟩,
    fty_trans R.hKo R.hΓ₀ R.H.ordered R.hv R.H.toEtaBase R.hls hk R.hTelP hTelC hwf0 hls0 hrelP hrelF hd⟩


theorem canon_σ {kp : Soulgem.Spec.KProfile} {m : VExpr} {k : Nat} {esC : List (VExpr × VExpr × List Tok)} {σC : VExpr.Subst} {ρC : SEnv}
    (hTelC : TelRaw K O (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) σP ρP esC σC ρC)
    (hC1 : esC.length = k)
    (hC2 : ∀ j (hj : j < esC.length), (esC[j]).2.1 = b.projm kp c ls (σP.cons m) j) :
    σC = tσ σP (b.projms kp c ls (σP.cons m) k) := by
  rw [(TelRaw.ent hTelC).1, entσ_eq_tσ]
  congr 1
  refine List.ext_getElem (by simp [entArgs, hC1, projms_length]) fun j h1 h2 => ?_
  simp only [entArgs, List.getElem_map, projms, List.getElem_range]
  exact hC2 j (by simpa [entArgs] using h1)

theorem chain_field_real {kp : Soulgem.Spec.KProfile} (R : RuleCtx kp K O E b c ls esP σP ρP) {Pt : Tok → Prop}
    (hPt : ∀ τ, Pt τ → Down K (TT K O b (b.types[0]!).name c.name ls (Spec.vars esP.length 0 b.nparams)
      (entσ .id esP) (entρ ρnil esP)) τ)
    {m : VExpr} {T : VExpr} {as : List (VExpr × VExpr)} {fE : List (VExpr × VExpr × List Tok)} {L : List VLevel}
    (hy : RealAt K Pt m T (mkChain fE (.cnil (b.types[0]!).name c.name L)))
    (hD : ChainData K E b c ls σP m as fE) {k : Nat} (hk : k < c.fields.length)
    {esC : List (VExpr × VExpr × List Tok)} {σC : VExpr.Subst} {ρC : SEnv}
    (hTelC : TelRaw K O (((c.fields.map (·.ty)).take k).map (VExpr.instL ls)) σP ρP esC σC ρC)
    (hC1 : esC.length = k)
    (hC2 : ∀ j (hj : j < esC.length), (esC[j]).1 = ((c.fields[j]!).ty.instL ls).subst
        (tσ σP (b.projms kp c ls (σP.cons m) j)) ∧ (esC[j]).2.1 = b.projm kp c ls (σP.cons m) j)
    (hC3 : ∀ j (hj : j < esC.length) (hj' : j < fE.length), ∀ u ∈ (fE[j]).2.2, u ∈ (esC[j]).2.2)
    {u : Tok} (hu : u ∈ (fE[k]'(by rw [hD.hT]; exact hk)).2.2) :
    RealAt K (Obs K O (((c.fields[k]!).ty).instL ls) σC ρC) (b.projm kp c ls (σP.cons m) k)
      ((((c.fields[k]!).ty).instL ls).subst σC) u := by
  have hkf : k < fE.length := by rw [hD.hT]; exact hk
  have hrf := real_field hy k hkf
  have hru := (realAtL_iff _).1 hrf u hu
  obtain ⟨τ0, hτ0⟩ := RealAt.nonempty u hru
  obtain ⟨⟨σ2, hfit⟩, -⟩ := fty_rel R hPt hD hk hTelC hC1 hC2 hC3 hτ0
  have hσC := canon_σ hTelC hC1 (fun j hj => (hC2 j hj).2)
  have hΓk : OnCtx ((b.fieldCtx c k).map (VExpr.instL ls)) (E.IsType K.U) :=
    (fieldCtx_ok R.H.toEtaBase k (Nat.le_of_lt hk)).instL R.hls
  have hA := ((R.H.hFt k hk).1).instL R.hls
  have sA : Sound K O ((b.fieldCtx c k).map (VExpr.instL ls)) ((c.fields[k]!).ty.instL ls)
      ((c.fields[k]!).ty.instL ls) (.sort _) :=
    sound R.hKo R.hΓ₀ R.hv (IsDefEq.strong R.H.ordered hΓk hA)
  have hrls := blockLs_lsOf (kp := kp) (b := b) R.hlen
  have hty := chain_ty R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hD k hk
  have hpc := projm_chain R.hKo R.hΓ₀ R.hv.le R.H R.hctx R.hls hrls R.W0 hD.hA (by simp [hD.hT]) hD.hsp hD.hmk
    hD.hseA k hk
  refine RealAt.move (Q := Obs K O (((c.fields[k]!).ty).instL ls) σC ρC) (fun τ hτ => ?_) (sA.tyReal hfit)
    (by rw [hσC]; exact hty) ?_ u hru
  · exact (fty_rel R hPt hD hk hTelC hC1 hC2 hC3 hτ).2
  · rw [hσC]; simpa [List.getElem_map] using hpc.symm

end SBlock
end Soulgem.Spec
