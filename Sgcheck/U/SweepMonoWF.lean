module

public import Sgcheck.U.SweepMono
public import Sgcheck.U.Block
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.ToString.Name
import all Init.Meta.Defs
import all Init.Prelude
import all Init.WFExtrinsicFix
import all Lean.Data.Name
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # `SBlock.checkWFBy`'s shortcuts are monotone in the environment's constants -/

namespace Soulgem.Checks
open Lean4Lean Soulgem.Spec

/-- Constants of `a` are constants of `b`. -/
def CLe (a b : VEnv) : Prop := ∀ c ci, a.constants c = some ci → b.constants c = some ci

theorem infer_mono {a b : VEnv} (h : CLe a b) {U : Nat} :
    ∀ (e : VExpr) (Γ : List VExpr) (r : VExpr), infer a U Γ e = some r → infer b U Γ e = some r := by
  intro e
  induction e with
  | bvar i => intro Γ r hr; exact hr
  | sort u => intro Γ r hr; exact hr
  | const c ls =>
    intro Γ r hr
    unfold infer at hr ⊢
    cases hc : a.constants c with
    | none => rw [hc] at hr; exact nomatch hr
    | some ci => rw [hc] at hr; rw [h c ci hc]; exact hr
  | app f x ihf ihx =>
    intro Γ r hr
    unfold infer at hr ⊢
    cases hf : infer a U Γ f with
    | none => rw [hf] at hr; exact nomatch hr
    | some t =>
      rw [hf] at hr; rw [ihf Γ t hf]
      cases t with
      | forallE A B =>
        simp only [] at hr ⊢
        split at hr
        · rename_i hx; rw [ihx Γ A hx]; simp only [ite_true]; exact hr
        · exact nomatch hr
      | _ => exact nomatch hr
  | lam A body ihA ihb =>
    intro Γ r hr
    unfold infer at hr ⊢
    split at hr
    · rename_i B hA hb
      rw [ihA Γ _ hA, ihb _ _ hb]; exact hr
    · exact nomatch hr
  | forallE A body ihA ihb =>
    intro Γ r hr
    unfold infer at hr ⊢
    split at hr
    · rename_i u v hA hb
      rw [ihA Γ _ hA, ihb _ _ hb]; exact hr
    · exact nomatch hr

theorem isTypeB_mono {a b : VEnv} (h : CLe a b) {U : Nat} {Γ : List VExpr} {A : VExpr}
    (hh : isTypeB a U Γ A = true) : isTypeB b U Γ A = true := by
  unfold isTypeB at hh ⊢
  split at hh
  · rename_i u hi; rw [infer_mono h _ _ _ hi]
  · exact nomatch hh

theorem defEqTyB_mono {a b : VEnv} (h : CLe a b) {U : Nat} {Γ : List VExpr} {A B : VExpr}
    (hh : defEqTyB a U Γ A B = true) : defEqTyB b U Γ A B = true := by
  unfold defEqTyB at hh ⊢
  simp only [Bool.and_eq_true] at hh ⊢
  exact ⟨hh.1, isTypeB_mono h hh.2⟩

theorem annB_mono {a b : VEnv} (h : CLe a b) {U : Nat} {Γ : List VExpr} {A : VExpr}
    (hh : annB a U Γ A = true) : annB b U Γ A = true := defEqTyB_mono h hh

theorem hasTypeB_mono {a b : VEnv} (h : CLe a b) {U : Nat} {Γ : List VExpr} {e A : VExpr}
    (hh : hasTypeB a U Γ e A = true) : hasTypeB b U Γ e A = true := by
  unfold hasTypeB at hh ⊢
  simp only [decide_eq_true_eq] at hh ⊢
  exact infer_mono h _ _ _ hh

end Soulgem.Checks

namespace Soulgem.Checker
open Lean4Lean Soulgem.Spec Soulgem.Checks

theorem sortOfInfer_mono {a b : VEnv} (h : CLe a b) {U : Nat} {Γ : List VExpr} {e : VExpr} {u : VLevel}
    (hh : sortOfInfer a U Γ e = some u) : sortOfInfer b U Γ e = some u := by
  unfold sortOfInfer at hh ⊢
  split at hh
  · rename_i u' hi; rw [infer_mono h _ _ _ hi]; exact hh
  · exact nomatch hh

theorem hasSortB_mono {a b : VEnv} (h : CLe a b) {U : Nat} {Γ : List VExpr} {e : VExpr} {u : VLevel}
    (hh : hasSortB a U Γ e u = true) : hasSortB b U Γ e u = true := by
  unfold hasSortB at hh ⊢
  split at hh
  · rename_i u' hu; rw [sortOfInfer_mono h hu]; exact hh
  · exact nomatch hh

theorem defEqTyLB_mono {a b : VEnv} (h : CLe a b) {U : Nat} {Γ : List VExpr} {A B : VExpr}
    (hh : defEqTyLB a U Γ A B = true) : defEqTyLB b U Γ A B = true := by
  unfold defEqTyLB at hh ⊢
  rcases Bool.or_eq_true_iff.mp hh with h1 | h1
  · exact Bool.or_eq_true_iff.mpr (.inl (defEqTyB_mono h h1))
  · refine Bool.or_eq_true_iff.mpr (.inr ?_)
    split at h1
    · rename_i t hi; rw [infer_mono h _ _ _ hi]; exact h1
    · exact nomatch h1

theorem orMono {x y c : Bool} (f : x = true → y = true) (hh : (x || c) = true) : (y || c) = true := by
  cases x <;> cases y <;> cases c <;> simp_all

section
variable {a b : VEnv} (h : CLe a b) {U : Nat} {o : Oracle} {Γ : List VExpr}
include h

theorem isTypeW_mono {A : VExpr} (hh : isTypeW a U o Γ A = true) : isTypeW b U o Γ A = true :=
  orMono (isTypeB_mono h) hh

theorem defEqTyW_mono {A B : VExpr} (hh : defEqTyW a U o Γ A B = true) : defEqTyW b U o Γ A B = true :=
  orMono (defEqTyB_mono h) hh

theorem annW_mono {A : VExpr} (hh : annW a U o Γ A = true) : annW b U o Γ A = true :=
  orMono (annB_mono h) hh

theorem hasTypeW_mono {e A : VExpr} (hh : hasTypeW a U o Γ e A = true) : hasTypeW b U o Γ e A = true :=
  orMono (hasTypeB_mono h) hh

theorem hasSortW_mono {e : VExpr} {u : VLevel} (hh : hasSortW a U o Γ e u = true) : hasSortW b U o Γ e u = true :=
  orMono (hasSortB_mono h) hh

theorem defEqTyLW_mono {A B : VExpr} (hh : defEqTyLW a U o Γ A B = true) : defEqTyLW b U o Γ A B = true :=
  orMono (defEqTyLB_mono h) hh

theorem sortWithW_mono {e : VExpr} {ok : VLevel → Bool} (hh : sortWithW a U o Γ e ok = true) :
    sortWithW b U o Γ e ok = true := by
  unfold sortWithW at hh ⊢
  refine orMono (fun h1 => ?_) hh
  split at h1
  · rename_i u hu; rw [sortOfInfer_mono h hu]; exact h1
  · exact nomatch h1
end

end Soulgem.Checker

namespace Soulgem.Spec.SBlock
open Lean4Lean Soulgem.Checker Soulgem.Checks
variable (b : SBlock) {e1 e2 : VEnv} (h : CLe e1 e2) {o : Oracle}
include h

theorem fieldB_mono {Γ : List VExpr} {d : Nat} {f : SField} (hh : b.fieldB e1 o Γ d f = true) :
    b.fieldB e2 o Γ d f = true := by
  unfold fieldB at hh ⊢
  split at hh
  · exact defEqTyW_mono h hh
  · simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
    exact ⟨⟨⟨defEqTyW_mono h h1, fun e he => annW_mono h (h2 e he)⟩, fun l hl => hasTypeW_mono h (h3 l hl)⟩,
      fun e he => sortWithW_mono h (h4 e he)⟩

theorem ctorB_mono {j : Nat} {c : SCtor} (hh : b.ctorB e1 o j c = true) : b.ctorB e2 o j c = true := by
  unfold ctorB at hh ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  refine ⟨⟨⟨isTypeW_mono h h1, fun i hi => defEqTyW_mono h (h2 i hi)⟩, fun l hl => hasTypeW_mono h (h3 l hl)⟩,
    fun a ha => ?_⟩
  have := h4 a ha
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := this
  exact ⟨⟨⟨hasSortW_mono h g1, annW_mono h g2⟩, g3⟩, fieldB_mono b h g4⟩

end Soulgem.Spec.SBlock

namespace Soulgem.Checks
open Lean4Lean Soulgem.Spec

theorem addConst_cle {e1 e2 r1 r2 : VEnv} {n : Name} {ci : VConstant} (h : CLe e1 e2)
    (h1 : e1.addConst n ci = some r1) (h2 : e2.addConst n ci = some r2) : CLe r1 r2 := by
  intro c cc hc
  rw [Soulgem.addConst_constants h1] at hc
  rw [Soulgem.addConst_constants h2]
  by_cases hn : n = c
  · simpa [hn] using hc
  · simp only [hn, ite_false] at hc ⊢; exact h c cc hc

theorem foldlM_addConst_cle {α : Type} (g : α → Name × VConstant) :
    ∀ (ts : List α) {e1 e2 r1 r2 : VEnv}, CLe e1 e2 →
      ts.foldlM (fun x t => x.addConst (g t).1 (g t).2) e1 = some r1 →
      ts.foldlM (fun x t => x.addConst (g t).1 (g t).2) e2 = some r2 → CLe r1 r2
  | [], _, _, _, _, h, h1, h2 => by
    simp only [List.foldlM_nil] at h1 h2; cases h1; cases h2; exact h
  | t :: ts, e1, e2, r1, r2, h, h1, h2 => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1 h2
    obtain ⟨a1, ha1, h1'⟩ := h1
    obtain ⟨a2, ha2, h2'⟩ := h2
    exact foldlM_addConst_cle g ts (addConst_cle h ha1 ha2) h1' h2'

theorem withTypes_cle (b : SBlock) {e1 e2 r1 r2 : VEnv} (h : CLe e1 e2) (h1 : b.withTypes e1 = some r1)
    (h2 : b.withTypes e2 = some r2) : CLe r1 r2 :=
  foldlM_addConst_cle (fun t : SType => (t.name, { uvars := b.uvars, type := t.type })) b.types h h1 h2

end Soulgem.Checks

namespace Soulgem.Spec.SBlock
open Lean4Lean Soulgem.Checker Soulgem.Checks

theorem checkWFBy_mono (b : SBlock) {e1 e2 : VEnv} (h : CLe e1 e2) {o : Oracle} {o₁ : VEnv → Oracle}
    (ho : ∀ x y, o₁ x = o₁ y) {r2 : VEnv} (hw2 : b.withTypes e2 = some r2)
    (hh : b.checkWFBy e1 o o₁ = true) : b.checkWFBy e2 o o₁ = true := by
  unfold checkWFBy at hh ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hh ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hh
  refine ⟨⟨⟨⟨h1, h2⟩, fun i hi => ?_⟩, fun t ht => ?_⟩, ?_⟩
  · have := h3 i hi
    exact ⟨isTypeW_mono h this.1, annW_mono h this.2⟩
  · have := h4 t ht
    exact ⟨fun a ha => by
      have := this.1 a ha
      exact ⟨isTypeW_mono h this.1, annW_mono h this.2⟩, defEqTyLW_mono h this.2⟩
  · rw [hw2]
    cases hw1 : b.withTypes e1 with
    | none => rw [hw1] at h5; exact nomatch h5
    | some r1 =>
      rw [hw1] at h5
      have hc := withTypes_cle b h hw1 hw2
      simp only [List.all_eq_true] at h5 ⊢
      intro j hj
      intro c hc'
      rw [← ho r1 r2]
      exact ctorB_mono b hc (h5 j hj c hc')

end Soulgem.Spec.SBlock

namespace Sgcheck.U
open Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem checkWFU_mono (b : SBlock) {e1 e2 : VEnv} (h : Checks.CLe e1 e2) (cx : Cx) (st : St) {r2 : VEnv}
    (hw2 : b.withTypes e2 = some r2) (hh : checkWFU b e1 cx st = true) : checkWFU b e2 cx st = true := by
  unfold checkWFU at hh ⊢
  exact SBlock.checkWFBy_mono b h (fun _ _ => rfl) hw2 hh

end Sgcheck.U
