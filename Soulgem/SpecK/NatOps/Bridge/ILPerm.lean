module

public import Reach.LinkTN
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Order.Factories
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
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! # IL order: the closure chain in any dependencies-first order

`chain_agree` (Chain.lean) carries the decided closure chain `ZSteps zE` to an admitted log `E` when `zE` is a
sublist of `E`. The log lists the closure in the replay order, which depends on the export, so a fixed `zE` is not a
sublist of every admitted log. The target is, from one chain `X`, a chain over any dependencies-first order `Y` of `X`'s entries,
whose readers equal `X`'s on `Y`'s names and whose environment is below `X`'s; applied with `Y := E.filter (· ∈ X)`
(a sublist of `E`) and back, `chain_rel` would give the pinned environment below `E`'s for every order. That
target is not proved. Proved here: `PRel`, `ZSteps.snoc_inv`, `ZSteps.split`, `good_and`, `good_toExprK_swap`;
the two-state agreement is ILAny's `hop'`. -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-! ## A chain's last step, its prefixes, and two prefixes' common names -/

structure PRel (km : Soulgem.SpecK.KMode) (zN : Name → Prop) (C : List KDecl) (envC : VEnv) (recC : List RBlock) (X : List KDecl) (xenv : VEnv)
    (xrec : List RBlock) : Prop where
  same : Same km (PAt zN C envC) C recC X xrec
  le : envC ≤ xenv
  core : ∀ m, hasCoreDecl C m = true → hasCoreDecl X m = true

theorem ZSteps.snoc_inv {base : VEnv} {zN : Name → Prop} {E : List KDecl} {k : KDecl} {env' : VEnv}
    {rec' : List RBlock} (h : ZSteps km base zN (E ++ [k]) env' rec') :
    ∃ env rec, ZSteps km base zN E env rec ∧ Step km.prof base E env rec (E ++ [k]) env' rec' := by
  generalize hZ : E ++ [k] = Z at h
  cases h with
  | base => exact absurd (List.append_eq_nil_iff.mp hZ).2 (List.cons_ne_nil _ _)
  | core h0 hc hne _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    obtain rfl := List.singleton_inj.mp hk
    exact ⟨_, _, h0, .core hc hne⟩
  | defn h0 hn _ _ _ _ _ hadd _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    obtain rfl := List.singleton_inj.mp hk
    exact ⟨_, _, h0, .defn hn hadd⟩
  | thm h0 _ _ _ hadd _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    obtain rfl := List.singleton_inj.mp hk
    exact ⟨_, _, h0, Step.thm (dfs := []) rfl hadd rfl⟩
  | opaq h0 _ _ _ hadd _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    obtain rfl := List.singleton_inj.mp hk
    exact ⟨_, _, h0, .opaq rfl hadd⟩
  | plain h0 hb _ _ hadd _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    obtain rfl := List.singleton_inj.mp hk
    exact ⟨_, _, h0, .plain (buildK_names hb) hadd⟩
  | nested h0 hne haux _ hnm hnu _ _ _ hadd _ =>
    obtain ⟨rfl, hk⟩ := List.append_inj' hZ rfl
    obtain rfl := List.singleton_inj.mp hk
    exact ⟨_, _, h0, .nested haux (nestedE_auxHeads hne) hnm hnu hadd⟩

theorem PRel.of_step {base : VEnv} {zN : Name → Prop} {A X : List KDecl} {b : KDecl} {envA env1 xenv : VEnv}
    {recA rec1 xrec : List RBlock} (hA : ZSteps km base zN A envA recA) (hs : Step km.prof base A envA recA (A ++ [b]) env1 rec1)
    (hR1 : PRel km zN (A ++ [b]) env1 rec1 X xenv xrec) : PRel km zN A envA recA X xenv xrec := by
  have hcgA := hA.cg
  have hI := hA.steps.inv
  have hJ := hA.steps.inv2
  have hS := hs.same hI hJ (P := PAt zN A envA) (fun c hc => hc.2.1) (fun c hc => hc.2.2.1)
    fun c hc I hI' r hr => (hcgA.iotaGood c hc I hI' r hr).2
  have hmono : ∀ c, PAt zN A envA c → PAt zN (A ++ [b]) env1 c := fun c hc =>
    ⟨hc.1, fun h0 => by
      obtain ⟨ci, hci⟩ := Option.ne_none_iff_exists'.mp hc.2.1
      rw [hs.le.1 hci] at h0; exact Option.some_ne_none _ h0,
     fun m hm => hs.hasCoreDecl_mono (hc.2.2.1 m hm), fun m hm => hs.hasCoreDecl_mono (hc.2.2.2 m hm)⟩
  exact ⟨hS.trans (hR1.same.mono hmono), hs.le.trans hR1.le,
    fun m hm => hR1.core m (hs.hasCoreDecl_mono hm)⟩

theorem ZSteps.split {base : VEnv} {zN : Name → Prop} :
    ∀ {B A : List KDecl} {env : VEnv} {rec : List RBlock}, ZSteps km base zN (A ++ B) env rec →
      ∃ envA recA, ZSteps km base zN A envA recA ∧ PRel km zN A envA recA (A ++ B) env rec
  | [], A, env, rec, h => by
    rw [List.append_nil] at h ⊢
    exact ⟨env, rec, h, ⟨Same.refl _ _ _, .rfl, fun _ h => h⟩⟩
  | b :: B, A, env, rec, h => by
    rw [show A ++ b :: B = (A ++ [b]) ++ B by simp] at h ⊢
    obtain ⟨env1, rec1, h1, hR1⟩ := ZSteps.split h
    obtain ⟨envA, recA, hA, hs⟩ := h1.snoc_inv
    exact ⟨envA, recA, hA, PRel.of_step hA hs hR1⟩

theorem good_and {P Q : Name → Prop} : ∀ {e : Expr}, Good P e → Good Q e → Good (fun c => P c ∧ Q c) e
  | .bvar _, _, _ => trivial
  | .fvar _, _, _ => trivial
  | .mvar _, _, _ => trivial
  | .sort _, _, _ => trivial
  | .const _ _, h1, h2 => ⟨h1, h2⟩
  | .app _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨good_and h1 h3, good_and h2 h4⟩
  | .lam _ _ _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨good_and h1 h3, good_and h2 h4⟩
  | .forallE _ _ _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨good_and h1 h3, good_and h2 h4⟩
  | .letE _ _ _ _ _, ⟨h1, h2, h5⟩, ⟨h3, h4, h6⟩ => ⟨good_and h1 h3, good_and h2 h4, good_and h5 h6⟩
  | .mdata _ e, h1, h2 => good_and (e := e) h1 h2
  | .proj _ _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨⟨h1, h3⟩, good_and h2 h4⟩
  | .lit (.natVal _), ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ => ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
  | .lit (.strVal _), ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ =>
    ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩, ⟨a7, b7⟩, ⟨a8, b8⟩, ⟨a9, b9⟩⟩
  | .lit (.byteArrayVal _), ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ =>
    ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, ⟨a5, b5⟩, ⟨a6, b6⟩, ⟨a7, b7⟩, ⟨a8, b8⟩, ⟨a9, b9⟩⟩

theorem good_toExprK_swap {s s' : Name → Bool} {Q : Name → Prop} :
    ∀ {v : VExpr}, Good Q (toExprK s v) → Good Q (toExprK s' v)
  | .bvar _, _ => trivial
  | .sort _, _ => trivial
  | .const c us, h => by
    rw [toExprK_const] at h ⊢
    cases hl : litC? c us with
    | some _ => simp only [hl] at h ⊢; exact h
    | none => simp only [hl] at h ⊢; exact h
  | .app f a, h => by
    cases hp : piHead? f with
    | none =>
      simp only [toExprK, hp, Good] at h ⊢
      exact ⟨good_toExprK_swap h.1, good_toExprK_swap h.2⟩
    | some p =>
      simp only [toExprK, hp, Good] at h ⊢
      exact ⟨h.1, good_toExprK_swap h.2⟩
  | .lam _ _, h => by
    simp only [toExprK, Good] at h ⊢
    exact ⟨good_toExprK_swap h.1, good_toExprK_swap h.2⟩
  | .forallE _ _, h => by
    simp only [toExprK, Good] at h ⊢
    exact ⟨good_toExprK_swap h.1, good_toExprK_swap h.2⟩

end Soulgem.SpecK.Transfer
