import Sgcheck.U.SweepTab
import Sgcheck.U.SweepInv

/-! # `Store.freeze` keeps the store's meaning

The sweep freezes the store before a block row (the block oracle then copies only what it adds). Ids, terms, sizes and
ranges are unchanged, so `SOk` and every `CxOK` carry over: `freezeSt` is a `StPre` step. -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem Node.denote_congr {v v' : TArr VExpr} (h : ∀ i, tmOf v' i = tmOf v i) (x : Node) :
    x.denote v' = x.denote v := by
  cases x <;> simp [Node.denote, h]

namespace Store

theorem freeze_size (s : Store) : s.freeze.size = s.size := by
  cases s; exact TArr.size_freeze _

theorem freeze_tm (s : Store) (i : Nat) : s.freeze.tm i = s.tm i := by
  cases s; simp only [tm, tmOf, freeze]; rw [TArr.getElem?_freeze]

theorem freeze_inv {s : Store} (h : s.Inv) : s.freeze.Inv := by
  cases s with
  | mk nodes v r ids bids =>
    have hv : ∀ i, tmOf v.freeze i = tmOf v i := fun i => by simp only [tmOf]; rw [TArr.getElem?_freeze]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [freeze, TArr.size_freeze]; exact h.v_size
    · simp only [freeze, TArr.size_freeze]; exact h.r_size
    · intro i x hx
      simp only [freeze, TArr.getElem?_freeze] at hx
      obtain ⟨h1, h2⟩ := h.node i x hx
      refine ⟨h1, ?_⟩
      have := freeze_tm ⟨nodes, v, r, ids, bids⟩ i
      rw [this, h2]
      exact (Node.denote_congr hv x).symm
    · intro i
      have := h.closed i
      simpa [rng, tm, tmOf, freeze, TArr.getElem?_freeze] using this

end Store

namespace Sweep
/-- The state with its store frozen. -/
def freezeSt (st : St) : St := { st with s := st.s.freeze }

theorem freezeSt_pre (st : St) : StPre st (freezeSt st) :=
  ⟨by rw [show (freezeSt st).s = st.s.freeze from rfl, Store.freeze_size]; exact Nat.le_refl _,
   fun i _ => Store.freeze_tm _ _, rfl, rfl, rfl, rfl⟩

theorem freezeSt_sok {st : St} (h : SOk st) : SOk (freezeSt st) where
  store := Store.freeze_inv h.store
  cx0 := h.cx0
  ctx hc hp := by
    obtain ⟨a, b⟩ := h.ctx hc hp
    exact ⟨by rw [show (freezeSt st).s = st.s.freeze from rfl, Store.freeze_size]; exact a, b⟩

end Sweep
end Sgcheck.U
