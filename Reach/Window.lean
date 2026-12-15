import Reach.TabInd
/-!
# Window segments: the composition's statement form

A segment proves the step at one log position for every table `T` and log `E` that agree with its window: the
facts its step lemma (`tab_val`, `tab_plain`, `tab_core`) reads, each a lookup at one name or one position. Its
closure is Spec_K, these lemmas and the store constants the window names, never the whole store. The top theorem
fixes the store's `T` and `E`, proves every window from one row fact per name (`T.find c = some r_c` does not depend
on the position; `r_c.pos < k` is decided where it is used) and one entry fact per position, and composes the
segments through `acceptsK_of_steps`.

A segment's certificate reads a constant from its window by `constL_of_find`, which is cheaper than a read by `rfl`
through the hash trie.
-/

namespace Soulgem.SpecK.Transfer
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

/-- A segment at position `k`: for every sound table and log satisfying the window, the invariant goes one entry
further. -/
def StepW (Win : Tab → List KDecl → Prop) (base : VEnv) (kL k : Nat) : Prop :=
  ∀ T E, TabSound T → Win T E → PK (TI T base E kL) base E k → PK (TI T base E kL) base E (k + 1)

/-- The top: segments for every position, their windows at the store's table and log, the table's soundness and
the start of the invariant give acceptance of the log. -/
theorem acceptsK_of_windows {S : List Core.CoreGroup} (hS : Core.Closed S) {T : Tab} {E : List KDecl} {kL : Nat}
    (Win : Nat → Tab → List KDecl → Prop) (hT : TabSound T)
    (h0 : TI T (Core.coreEnvOf S) E kL 0 (Core.coreEnvOf S) [])
    (hseg : ∀ k < E.length, StepW (Win k) (Core.coreEnvOf S) kL k) (hwin : ∀ k < E.length, Win k T E) :
    AcceptsK E :=
  acceptsK_of_steps hS h0 fun k hk => hseg k hk T E hT (hwin k hk)

/-- A constant read from a window's row fact. -/
theorem constL_of_find {T : Tab} {base : VEnv} {k : Nat} {c : Name} {r : Row} (hf : T.find c = some r)
    (hp : r.pos < k) : (T.envL base k).constants c = r.const := by
  simp [Tab.envL, Tab.constL, hf, hp]

/-- An equation read from a window's position fact. -/
theorem defeqL_of_dqAt {T : Tab} {base : VEnv} {k j : Nat} {l : List VDefEq} {d : VDefEq} (hd : T.dqAt j = l)
    (hj : j < k) (hm : d ∈ l) : (T.envL base k).defeqs d :=
  Or.inr (Or.inl ⟨j, hj, Or.inr (hd ▸ hm)⟩)

/-- Nonvacuity of the form on a real step: the one-entry log of `acceptsK_tab_one` through `acceptsK_of_windows`.
Its window is the whole (one-row) table, so this shows the form composes; a small window is the producer's. -/
theorem acceptsK_windows_one : AcceptsK [⟨.defnDecl exDv, []⟩] := by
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
