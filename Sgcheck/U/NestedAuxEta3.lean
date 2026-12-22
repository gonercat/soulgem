module

public import Sgcheck.U.NestedAuxEta2
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Lean.Level

@[expose] public section

/-! # η constructor injectivity at the entries of the container's declared context -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor} {K : Base} {E : VEnv}

/-- The entries with two unread entries inserted after the parameters. -/
def padE (n : Nat) (es : List (VExpr × VExpr × List Tok)) : List (VExpr × VExpr × List Tok) :=
  es.take n ++ default :: default :: es.drop n

theorem padE_length {n : Nat} {es : List (VExpr × VExpr × List Tok)} (h : n ≤ es.length) :
    (padE n es).length = es.length + 2 := by
  simp [padE]; omega

theorem padE_drop {n : Nat} {es : List (VExpr × VExpr × List Tok)} (h : n ≤ es.length) :
    (padE n es).drop (n + 2) = es.drop n := by
  have hl : (es.take n).length = n := by simp; omega
  rw [padE, show n + 2 = (es.take n).length + 2 by omega, List.drop_append]
  simp

theorem padE_take {n : Nat} {es : List (VExpr × VExpr × List Tok)} (h : n ≤ es.length) :
    (padE n es).take n = es.take n := by
  have hl : (es.take n).length = n := by simp; omega
  rw [padE, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem padE_core {n : Nat} {es : List (VExpr × VExpr × List Tok)} (h : n ≤ es.length) :
    (padE n es).take n ++ (padE n es).drop (n + 2) = es := by
  rw [padE_take h, padE_drop h, List.take_append_drop]

theorem ctor_inj_plain {kp : Soulgem.Spec.KProfile} (hKo : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U)) (hle : E ≤ K.env)
    (H : EtaEnv kp E b c) (hctx : CtxOK E b b.params.reverse b.nparams) {ls : List VLevel} (hls : ∀ l ∈ ls, l.WF K.U)
    {es1 es2 : List (VExpr × VExpr × List Tok)} (h1 : es1.length = b.nparams + c.fields.length)
    (h2 : es2.length = b.nparams + c.fields.length)
    (W1 : Ctx.SubstEq K.env K.U K.Γ (entσ .id es1) (entσ .id es1)
      ((b.fieldCtx c c.fields.length).map (VExpr.instL (blockLs kp b ls))))
    (W2 : Ctx.SubstEq K.env K.U K.Γ (entσ .id es2) (entσ .id es2)
      ((b.fieldCtx c c.fields.length).map (VExpr.instL (blockLs kp b ls))))
    (Wp : Ctx.SubstEq K.env K.U K.Γ (entσ .id (es1.take b.nparams)) (entσ .id (es2.take b.nparams))
      ((b.fieldCtx c 0).map (VExpr.instL (blockLs kp b ls))))
    (hmk : K.env.IsDefEq K.U K.Γ (((b.mkTm c b.nparams).instL (blockLs kp b ls)).subst (entσ .id es1))
      (((b.mkTm c b.nparams).instL (blockLs kp b ls)).subst (entσ .id es2))
      (((b.Sd b.nparams).instL (blockLs kp b ls)).subst (entσ .id (es1.take b.nparams)))) :
    ∀ a (ha : a < c.fields.length), K.env.IsDefEq K.U K.Γ (es1[b.nparams + a]'(by omega)).2.1
      (es2[b.nparams + a]'(by omega)).2.1
      ((((c.fields[a]!).ty).instL (blockLs kp b ls)).subst
        (entσ .id (es1.take b.nparams ++ (es1.drop b.nparams).take a))) := by
  have hl1 : b.nparams ≤ es1.length := by omega
  have hl2 : b.nparams ≤ es2.length := by omega
  have p1 := padE_core hl1
  have p2 := padE_core hl2
  have tk1 := padE_take hl1
  have tk2 := padE_take hl2
  have dr1 := padE_drop hl1
  have hP1 : (padE b.nparams es1).length = b.nparams + 2 + c.fields.length := by rw [padE_length hl1]; omega
  have hP2 : (padE b.nparams es2).length = b.nparams + 2 + c.fields.length := by rw [padE_length hl2]; omega
  have key := ctor_inj hKo hΓ₀ hle H hctx hls hP1 hP2 (by rw [p1]; exact W1) (by rw [p2]; exact W2)
    (by rw [tk1, tk2]; exact Wp)
    (by
      have e1 : b.mkA kp c ls (padE b.nparams es1) = ((b.mkTm c b.nparams).instL (blockLs kp b ls)).subst (entσ .id es1) := by
        unfold mkA; rw [p1]
      have e2 : b.mkA kp c ls (padE b.nparams es2) = ((b.mkTm c b.nparams).instL (blockLs kp b ls)).subst (entσ .id es2) := by
        unfold mkA; rw [p2]
      rw [e1, e2, tk1]; exact hmk)
  intro a ha
  have h := key a ha
  have el : ∀ (es : List (VExpr × VExpr × List Tok)) (hl : b.nparams ≤ es.length) (hh : b.nparams + 2 + a < (padE b.nparams es).length),
      (padE b.nparams es)[b.nparams + 2 + a]'hh = es[b.nparams + a]'(by have := padE_length hl; omega) := by
    intro es hl hh
    have hq : (padE b.nparams es)[b.nparams + 2 + a]? = es[b.nparams + a]? := by
      have hl' : (es.take b.nparams).length = b.nparams := by simp; omega
      simp only [padE]
      rw [List.getElem?_append_right (by omega), hl', show b.nparams + 2 + a - b.nparams = a + 2 by omega]
      simp only [List.getElem?_cons_succ, List.getElem?_drop]
    rw [List.getElem?_eq_getElem hh, List.getElem?_eq_getElem (by have := padE_length hl; omega)] at hq
    exact Option.some.inj hq
  simp only [el es1 hl1, el es2 hl2, tk1, dr1] at h
  exact h

end SBlock
end Soulgem.Spec

namespace Lean4Lean.VEnv.Glued
open VExpr Soulgem Soulgem.Spec Soulgem.Nested Lean4Lean.VEnv.Infer

section Fit
variable {K : Base} {P : RowKind} (henv : K.env.Ordered) (hΓ₀ : OnCtx K.Γ (K.env.IsType K.U))

include henv hΓ₀ in
theorem midTgt_fits {kp : Soulgem.Spec.KProfile} {bJ : SBlock} {jJ qJ : Nat} {E : VEnv} (hE : E.Ordered) (hv : Valid K (rowO K P) E)
    (hF : CtorFacts E bJ jJ qJ) {ls' : List VLevel} (hls' : ∀ l ∈ ls', l.WF K.U)
    {esM : List (VExpr × VExpr × List Tok)} {σM : Subst} {ρM : SEnv}
    (hM : TelRaw K (rowO K P) (midTgt kp bJ jJ qJ ls') .id ρnil esM σM ρM) :
    σM = entσ .id esM ∧
    Ctx.SubstEq K.env K.U K.Γ σM σM ((bJ.fieldCtx (iCtor bJ jJ qJ) (iCtor bJ jJ qJ).fields.length).map
      (VExpr.instL (blockLs kp bJ ls'))) := by
  have hTT := (telTyped_of_get hF.midOK).instL (blockLs_wf (kp := kp) (b := bJ) hls')
  have hTy := TelTyped.isType hE hTT trivial
  have hfit := (TelRaw.fitsR henv hΓ₀ hE hv hM (Γ0 := []) trivial hTy (fits_nil _ _ _)).2
  refine ⟨(TelRaw.ent hM).1, ?_⟩
  have e : (midTgt kp bJ jJ qJ ls').reverse ++ [] = ((bJ.fieldCtx (iCtor bJ jJ qJ) (iCtor bJ jJ qJ).fields.length).map
      (VExpr.instL (blockLs kp bJ ls'))) := by
    simp [midTgt, SBlock.fieldCtx, List.map_reverse]
  rw [e] at hfit
  exact hfit.sub12


variable {E : VEnv}
include henv hΓ₀

end Fit
end Lean4Lean.VEnv.Glued
