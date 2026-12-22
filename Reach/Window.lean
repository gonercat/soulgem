module

public import Reach.TabInd
import all Init.Control.State
import all Init.Data.ByteArray.Lex
import all Init.Data.Iterators.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Gcd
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
import all Init.Util
import all Init.WFExtrinsicFix
import all Lean.Data.KVMap
import all Lean.Expr
import all Lean.Level

@[expose] public section

/-! # Window segments: the composition's statement form -/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

def StepW (km : Soulgem.SpecK.KMode) (Win : Tab → List KDecl → Prop) (base : VEnv) (kL k : Nat) : Prop :=
  ∀ T E, TabSound T → Win T E → PK km (TI T base E kL) base E k → PK km (TI T base E kL) base E (k + 1)

theorem acceptsK_of_windows {S : List Core.CoreGroup} (hS : Core.Closed S) {T : Tab} {E : List KDecl} {kL : Nat}
    (Win : Nat → Tab → List KDecl → Prop) (hT : TabSound T)
    (h0 : TI T (Core.coreEnvOfK km.prof S) E kL 0 (Core.coreEnvOfK km.prof S) [])
    (hseg : ∀ k < E.length, StepW km (Win k) (Core.coreEnvOfK km.prof S) kL k) (hwin : ∀ k < E.length, Win k T E) :
    AcceptsK km E :=
  acceptsK_of_steps hS h0 fun k hk => hseg k hk T E hT (hwin k hk)

theorem constL_of_find {T : Tab} {base : VEnv} {k : Nat} {c : Name} {r : Row} (hf : T.find c = some r)
    (hp : r.pos < k) : (T.envL base k).constants c = r.const := by
  simp [Tab.envL, Tab.constL, hf, hp]

theorem defeqL_of_dqAt {T : Tab} {base : VEnv} {k j : Nat} {l : List VDefEq} {d : VDefEq} (hd : T.dqAt j = l)
    (hj : j < k) (hm : d ∈ l) : (T.envL base k).defeqs d :=
  Or.inr (Or.inl ⟨j, hj, Or.inr (hd ▸ hm)⟩)

theorem acceptsK_windows_one : AcceptsK KMode.k436 [⟨.defnDecl exDv, []⟩] := by
  have hS : TabSound exTab := by
    intro c r hf
    simp only [exTab] at hf
    split at hf
    · cases hf; subst_vars; simp [exTab]
    · cases hf
  refine acceptsK_of_windows (S := []) (fun _ h => nomatch h) (T := exTab) (E := [⟨.defnDecl exDv, []⟩]) (kL := 2)
    (fun _ T E => T = exTab ∧ E = [⟨.defnDecl exDv, []⟩]) hS (ti_zero (by decide) rfl rfl) ?_
    (fun _ _ => ⟨rfl, rfl⟩)
  intro k hk T E hS' ⟨hT, hE⟩
  subst hT hE
  have hk0 : k = 0 := by simpa using hk
  subst hk0
  exact tab_val (r := exRow) hS' (valStepK_defn (ci := exCi) rfl) rfl rfl rfl
    (by decide) (by simp [exTab, exDv]) (Or.inl rfl)
    (by simp [exTab, exDv]) rfl rfl rfl (by decide) rfl rfl rfl
    (by rw [show declLits (.defnDecl exDv) = [] by decide]; rfl) (by decide) (by decide)
    (Or.inl ⟨by decide, by decide⟩) (fun s hs => absurd hs (by rw [show declLits (.defnDecl exDv) = [] by decide]; simp)) (fun h => absurd h (by decide))
    ⟨rfl, rfl, .sort rfl, .sort rfl⟩ (.sortDF trivial trivial rfl) (by decide)

end Soulgem.SpecK.Transfer
