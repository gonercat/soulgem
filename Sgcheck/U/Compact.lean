module

public import Sgcheck.U.Meta
import all Init.Data.Array.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Range.Basic
import all Init.Data.Repr
import all Init.Grind.Lemmas
import all Init.Prelude
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # `M.compactTo` keeps `StOK` (the sweep's per-value store compaction) -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem

theorem compactTo_spec {env : VEnv} {U : Nat} {st st' : St} {m : Nat} {roots rs : Array Nat}
    (hS : st.s.Inv) (hm : m ≤ st.s.size) (h : M.compactTo m roots st = .ok rs st') :
    StOK env U st' ∧ m ≤ st'.s.size ∧ (∀ i, i < m → st'.s.tm i = st.s.tm i) ∧ rs.size = roots.size ∧
      ∀ (j : Nat) (hj : j < roots.size) (hj' : j < rs.size), rs[j] < st'.s.size ∧ st'.s.tm rs[j] = st.s.tm roots[j] := by
  unfold M.compactTo at h
  dsimp only at h
  split at h
  · rename_i t rs' hc
    cases h
    obtain ⟨hI, hm', hlow, hsz, hroot⟩ := Store.compact_spec hS hm hc
    refine ⟨⟨hI, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm', hlow, hsz, hroot⟩
    · intro e r h; simp at h
    · intro e r h; simp at h
    · intro e r h; simp at h
    · intro e r h; simp at h
    · intro a b h; simp at h
    · intro i ls j h; simp at h
    · intro n i h; simp at h
    · intro i n h; simp at h
  · cases h
