import Sgcheck.U.Meta

/-! # `M.compactTo` keeps `StOK` (the sweep's per-value store compaction)

`compactTo` empties every cache and context but the empty one, so `StOK` of its result needs only the store
invariant, which `Store.compact_spec` gives. The ids below the mark and each root's term are kept. -/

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
    refine ⟨⟨hI, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm', hlow, hsz, hroot⟩
    · intro c A p h hc
      cases c with
      | zero => omega
      | succ c => simp at h
    · intro c e r h; simp at h
    · intro c e r h; simp at h
    · intro c e r h; simp at h
    · intro c e r h; simp at h
    · intro c a b h; simp at h
    · intro i ls j h; simp at h
    · intro n i k j h; simp at h
  · cases h
