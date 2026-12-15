import Sgcheck.U.EtaTyped2

/-! # Naturality of `projVM 0` in the parameters and the major (S1 / layer 6, lemma N)

`projVM 0 c (n+1) (var 0) a`, substituted by the parameters and a major `y`, is `projVM 0 c D y a` at any depth `D`
holding the parameters. The model's rows (M2) read the Spec projection through this substitution. -/

namespace Soulgem.Spec
namespace SBlock
open Lean Lean4Lean Lean4Lean.VEnv.Glued Soulgem.BlockModel Soulgem.Nested

variable {b : SBlock} {c : SCtor}

theorem closedN_of_liftN1 : ∀ (e : VExpr) (j k : Nat), j ≤ k → (e.liftN 1 j).ClosedN (k + 1) → e.ClosedN k
  | .bvar i, j, k, hj, h => by
    simp only [VExpr.liftN, liftVar] at h
    by_cases hi : i < j
    · simp only [hi, if_true] at h; show i < k; omega
    · simp only [hi, if_false] at h; show i < k; simp [VExpr.ClosedN] at h; omega
  | .sort _, _, _, _, _ => trivial
  | .const _ _, _, _, _, _ => trivial
  | .app f a, j, k, hj, h => ⟨closedN_of_liftN1 f j k hj h.1, closedN_of_liftN1 a j k hj h.2⟩
  | .lam A B, j, k, hj, h => ⟨closedN_of_liftN1 A j k hj h.1, closedN_of_liftN1 B (j + 1) (k + 1) (by omega) h.2⟩
  | .forallE A B, j, k, hj, h => ⟨closedN_of_liftN1 A j k hj h.1, closedN_of_liftN1 B (j + 1) (k + 1) (by omega) h.2⟩

/-- The function part of `projVM 0` at the parameters alone only reads the parameters. -/
theorem projFn_closed {E : VEnv} (H : EtaEnv E b c) (hc : b.etaCtor? = some c)
    (hctx : CtxOK E b b.params.reverse b.nparams) {a : Nat} (ha : a < c.fields.length) :
    (b.projFn c b.nparams a).ClosedN b.nparams := by
  obtain ⟨hcons, hz⟩ := ctxOK_cons H.toEtaBase hctx
  have hty := projVM0_typedE H hcons.1 hcons.2.1 hz ha
  have hcl := hty.closedN H.ordered (VEnv.CtxWF.closed H.ordered hcons.2.1)
  rw [projVM_eq hc (b.nparams + 1) a (by omega) (H.facts.fclosed a ha)] at hcl
  have h1 := hcl.1
  rw [projFn_succ hc H.facts.fclosed a ha b.nparams 0 (by omega)] at h1
  simp only [List.length_cons, List.length_reverse, nparams] at h1 ⊢
  exact closedN_of_liftN1 _ 0 _ (Nat.zero_le _) h1

theorem projFn_liftN (hc : b.etaCtor? = some c) (F : EtaFacts b c) {a : Nat} (ha : a < c.fields.length) :
    ∀ k, b.projFn c (b.nparams + k) a = (b.projFn c b.nparams a).liftN k 0
  | 0 => by simp
  | k + 1 => by
    rw [← VExpr.liftN_liftN, ← projFn_liftN hc F ha k]
    exact projFn_succ hc F.fclosed a ha (b.nparams + k) 0 (by omega)

/-- Lemma N. -/
theorem projVM_subst_nat {E : VEnv} (H : EtaEnv E b c) (hc : b.etaCtor? = some c)
    (hctx : CtxOK E b b.params.reverse b.nparams) {a : Nat} (ha : a < c.fields.length) {D : Nat}
    (hD : b.nparams ≤ D) (y : VExpr) :
    (b.projVM 0 c (b.nparams + 1) (var (b.nparams + 1) b.nparams) a).subst (tσ .id (vars D 0 b.nparams ++ [y])) =
      b.projVM 0 c D y a := by
  have hF := H.facts
  rw [projVM_eq hc _ a (by omega) (hF.fclosed a ha), projVM_eq hc D a hD (hF.fclosed a ha)]
  simp only [VExpr.subst]
  congr 1
  · have hcl := projFn_closed H hc hctx ha
    rw [projFn_liftN hc hF ha 1, Lean4Lean.VEnv.Glued.subst_liftN_skip]
    have e1 : (b.projFn c b.nparams a).subst (fun i => tσ .id (vars D 0 b.nparams ++ [y]) (i + 1)) =
        (b.projFn c b.nparams a).subst (tσ .id (vars D 0 b.nparams)) := by
      refine Lean4Lean.VEnv.Glued.subst_congr_closed hcl fun k hk => ?_
      have h0 := tσ_ps D b.nparams [] k
      simp only [List.append_nil, List.length_nil, Nat.not_lt_zero, dif_neg, Nat.zero_add, if_pos hk] at h0
      show tσ .id (vars D 0 b.nparams ++ [y]) (k + 1) = _
      rw [h0, tσ_ps]
      simp only [List.length_cons, List.length_nil]
      rw [dif_neg (by omega), if_pos (by omega)]
      congr 1
    rw [e1, subst_ps_prefix hD hcl]
    have := projFn_liftN hc hF ha (D - b.nparams)
    rw [show b.nparams + (D - b.nparams) = D by omega] at this
    exact this.symm
  · have hv : var (b.nparams + 1) b.nparams = .bvar 0 := by simp [var]
    rw [hv]
    show tσ .id (vars D 0 b.nparams ++ [y]) 0 = y
    rw [tσ_ps]; simp

end SBlock
end Soulgem.Spec
