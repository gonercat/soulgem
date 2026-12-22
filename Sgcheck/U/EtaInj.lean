module

public import Sgcheck.U.EtaFwd
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # η blocks at entries given without an ι telescope (nested containers) -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor} {K : Base} {E : VEnv}

theorem iotaD {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) {es : List (VExpr × VExpr × List Tok)}
    (hes : es.length = b.nparams + 2 + c.fields.length)
    (W : Ctx.SubstEq K.env K.U K.Γ (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
      (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
      ((b.fieldCtx c c.fields.length).map (VExpr.instL (blockLs kp b ls)))) {a : Nat} (ha : a < c.fields.length) :
    K.env.IsDefEq K.U K.Γ
      (((b.projB kp c a).instL (blockLs kp b ls)).subst ((entσ .id (es.take b.nparams)).cons (b.mkA kp c ls es)))
      (es[b.nparams + 2 + a]'(by omega)).2.1
      ((((c.fields[a]!).ty).instL (blockLs kp b ls)).subst
        (entσ .id (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a))) := by
  have hlsB := blockLs_wf (b := b) (kp := kp) hls
  have h1 := projIota_K hKo hΓ₀ hle hlsB H hctx W ha
  rw [projVM_tau H hctx ls hes ha, tau_field hes ha] at h1
  have hconv := substK hKo hΓ₀ hle hlsB (H.hFt a ha).1 (projPair_K hKo hΓ₀ hle hlsB H hctx W (a := a) (by omega))
  rw [psiA_tau ls hes (by omega)] at hconv
  have eT := instL_subst_subst (blockLs kp b ls) (c.fields[a]!).ty
    (b.rhoH kp c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a)
    (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
  rw [eT] at h1
  exact .defeqDF hconv h1

theorem fieldTy_decl {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel}
    (hls : ∀ l ∈ ls, l.WF K.U) {es : List (VExpr × VExpr × List Tok)}
    (hes : es.length = b.nparams + 2 + c.fields.length)
    (W : Ctx.SubstEq K.env K.U K.Γ (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
      (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
      ((b.fieldCtx c c.fields.length).map (VExpr.instL (blockLs kp b ls)))) {a : Nat} (ha : a < c.fields.length) :
    ∃ u, K.env.IsDefEq K.U K.Γ
      ((((c.fields[a]!).ty.subst (b.rhoH kp c (b.nparams + 1) (var (b.nparams + 1) b.nparams) a)).instL
        (blockLs kp b ls)).subst ((entσ .id (es.take b.nparams)).cons (b.mkA kp c ls es)))
      ((((c.fields[a]!).ty).instL (blockLs kp b ls)).subst
        (entσ .id (es.take b.nparams ++ (es.drop (b.nparams + 2)).take a))) (.sort u) := by
  have hlsB := blockLs_wf (b := b) (kp := kp) hls
  have hconv := substK hKo hΓ₀ hle hlsB (H.hFt a ha).1 (projPair_K hKo hΓ₀ hle hlsB H hctx W (a := a) (by omega))
  rw [psiA_tau ls hes (by omega)] at hconv
  have eT := instL_subst_subst (blockLs kp b ls) (c.fields[a]!).ty
    (b.rhoH kp c (b.nparams + c.fields.length) (b.mkTm c b.nparams) a)
    (entσ .id (es.take b.nparams ++ es.drop (b.nparams + 2)))
  rw [← eT, ← fieldTy_tau H ls hctx hes ha] at hconv
  exact ⟨_, hconv⟩

theorem pairPrefix {kp : Soulgem.Spec.KProfile} (_hKo : K.env.Ordered) (_hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaBase kp E b c) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {es1 es2 : List (VExpr × VExpr × List Tok)} (h1 : es1.length = b.nparams + 2 + c.fields.length)
    (h2 : es2.length = b.nparams + 2 + c.fields.length)
    (Wp : Ctx.SubstEq K.env K.U K.Γ (entσ .id (es1.take b.nparams)) (entσ .id (es2.take b.nparams))
      ((b.fieldCtx c 0).map (VExpr.instL (blockLs kp b ls)))) :
    ∀ a (ha : a ≤ c.fields.length),
      (∀ k (hk : k < a), K.env.IsDefEq K.U K.Γ (es1[b.nparams + 2 + k]'(by omega)).2.1 (es2[b.nparams + 2 + k]'(by omega)).2.1
        ((((c.fields[k]!).ty).instL (blockLs kp b ls)).subst
          (entσ .id (es1.take b.nparams ++ (es1.drop (b.nparams + 2)).take k)))) →
      Ctx.SubstEq K.env K.U K.Γ (entσ .id (es1.take b.nparams ++ (es1.drop (b.nparams + 2)).take a))
        (entσ .id (es2.take b.nparams ++ (es2.drop (b.nparams + 2)).take a))
        ((b.fieldCtx c a).map (VExpr.instL (blockLs kp b ls))) := by
  have hlsB := blockLs_wf (b := b) (kp := kp) hls
  intro a
  induction a with
  | zero =>
    intro _ _
    simpa using Wp
  | succ a ih =>
    intro ha hFa
    have ha' : a < c.fields.length := by omega
    have hW := ih (by omega) (fun k hk => hFa k (by omega))
    have hesr : b.nparams + 2 + a < es1.length := by omega
    have hese : b.nparams + 2 + a < es2.length := by omega
    have e1 : ∀ (l : List (VExpr × VExpr × List Tok)) (hl : b.nparams + 2 + a < l.length),
        l.take b.nparams ++ (l.drop (b.nparams + 2)).take (a + 1) =
        (l.take b.nparams ++ (l.drop (b.nparams + 2)).take a) ++ [l[b.nparams + 2 + a]] := by
      intro l hl
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some, List.getElem_drop]
      simp
    rw [fieldCtx_succ b c ha', List.map_cons, e1 es1 hesr, e1 es2 hese, entσ_snoc, entσ_snoc]
    exact .cons (u := ((c.fields[a]!).sort).inst (blockLs kp b ls)) hW
      (((H.hFt a ha').1.instL hlsB).mono hle) (hFa a (by omega))

theorem ctor_inj {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {es1 es2 : List (VExpr × VExpr × List Tok)} (h1 : es1.length = b.nparams + 2 + c.fields.length)
    (h2 : es2.length = b.nparams + 2 + c.fields.length)
    (W1 : Ctx.SubstEq K.env K.U K.Γ (entσ .id (es1.take b.nparams ++ es1.drop (b.nparams + 2)))
      (entσ .id (es1.take b.nparams ++ es1.drop (b.nparams + 2)))
      ((b.fieldCtx c c.fields.length).map (VExpr.instL (blockLs kp b ls))))
    (W2 : Ctx.SubstEq K.env K.U K.Γ (entσ .id (es2.take b.nparams ++ es2.drop (b.nparams + 2)))
      (entσ .id (es2.take b.nparams ++ es2.drop (b.nparams + 2)))
      ((b.fieldCtx c c.fields.length).map (VExpr.instL (blockLs kp b ls))))
    (Wp : Ctx.SubstEq K.env K.U K.Γ (entσ .id (es1.take b.nparams)) (entσ .id (es2.take b.nparams))
      ((b.fieldCtx c 0).map (VExpr.instL (blockLs kp b ls))))
    (hmk : K.env.IsDefEq K.U K.Γ (b.mkA kp c ls es1) (b.mkA kp c ls es2)
      (((b.Sd b.nparams).instL (blockLs kp b ls)).subst (entσ .id (es1.take b.nparams)))) :
    ∀ a (ha : a < c.fields.length), K.env.IsDefEq K.U K.Γ (es1[b.nparams + 2 + a]'(by omega)).2.1
      (es2[b.nparams + 2 + a]'(by omega)).2.1
      ((((c.fields[a]!).ty).instL (blockLs kp b ls)).subst
        (entσ .id (es1.take b.nparams ++ (es1.drop (b.nparams + 2)).take a))) := by
  have hlsB := blockLs_wf (b := b) (kp := kp) hls
  obtain ⟨hcons, hz⟩ := ctxOK_cons H.toEtaBase hctx
  obtain ⟨uS, huS⟩ := hctx.2.2
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha
    have Wa := pairPrefix hKo hΓ₀ hle H.toEtaBase hls h1 h2 Wp a (by omega) (fun k hk => ih k hk (by omega))
    have W0 : Ctx.SubstEq K.env K.U K.Γ (entσ .id (es1.take b.nparams)) (entσ .id (es2.take b.nparams))
        (b.params.reverse.map (VExpr.instL (blockLs kp b ls))) := by
      simpa [fieldCtx, List.take_of_length_le (show b.params.length ≤ b.nparams by simp [nparams])] using Wp
    have Wm : Ctx.SubstEq K.env K.U K.Γ ((entσ .id (es1.take b.nparams)).cons (b.mkA kp c ls es1))
        ((entσ .id (es2.take b.nparams)).cons (b.mkA kp c ls es2))
        ((b.Sd b.nparams :: b.params.reverse).map (VExpr.instL (blockLs kp b ls))) :=
      .cons (u := uS.inst (blockLs kp b ls)) W0 ((huS.instL hlsB).mono hle) hmk
    have hty := projVM0_typedE H hcons.1 hcons.2.1 hz ha
    have hr1 := substK hKo hΓ₀ hle hlsB hty Wm
    obtain ⟨uT, hT⟩ := hty.isType H.ordered hcons.2.1
    rw [fieldAt_rhoH H.facts (Nat.le_succ _) _ ha] at hr1
    obtain ⟨u1, hc1⟩ := fieldTy_decl hKo hΓ₀ hle H hctx hls h1 W1 ha
    obtain ⟨u2, hc2⟩ := fieldTy_decl hKo hΓ₀ hle H hctx hls h2 W2 ha
    have hDD := substK hKo hΓ₀ hle hlsB (H.hFt a ha).1 Wa
    have hi1 := iotaD hKo hΓ₀ hle H hctx hls h1 W1 ha
    have hi2 := iotaD hKo hΓ₀ hle H hctx hls h2 W2 ha
    exact hi1.symm.trans ((hc1.defeqDF hr1).trans (hDD.symm.defeqDF hi2))

end SBlock
end Soulgem.Spec
#print axioms Soulgem.Spec.SBlock.ctor_inj
