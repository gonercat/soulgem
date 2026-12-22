module

public import Sgcheck.U.SweepTab
public import Sgcheck.U.SweepInv
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude

@[expose] public section

/-! # `Store.freeze` keeps the store's meaning -/

namespace Sgcheck.U
open Lean Lean4Lean Soulgem Soulgem.Spec Soulgem.SpecK

theorem Node.denote_congr {v v' : TArr Den} (h : ∀ i, tmOf v' i = tmOf v i) (x : Node) :
    x.denote v' = x.denote v := by
  cases x <;> simp [Node.denote, h]

namespace Store

theorem freeze_size (s : Store) : s.freeze.size = s.size := by
  cases s; exact CArr.size_freeze _

theorem freeze_tm (s : Store) (i : Nat) : s.freeze.tm i = s.tm i := by
  simp only [tm, freeze_v]

theorem freeze_inv {s : Store} (h : s.Inv) : s.freeze.Inv := by
  obtain ⟨nodes, r, lv, ids, bids⟩ := s
  have hr : ∀ x : Node, x.range r.freeze = x.range r := fun x => by
    cases x <;> simp only [Node.range, NArr.getElem?_freeze]
  have hl : ∀ x : Node, x.level lv.freeze = x.level lv := fun x => by
    cases x <;> simp only [Node.level, NArr.getElem?_freeze]
  have hv := freeze_v ⟨nodes, r, lv, ids, bids⟩
  simp only [freeze] at hv ⊢
  refine ⟨by rw [hv, CArr.size_freeze]; exact h.v_size, by simp only [CArr.size_freeze, NArr.size_freeze]; exact h.r_size,
    by simp only [CArr.size_freeze, NArr.size_freeze]; exact h.lv_size, fun i x hx => ?_, fun i x hx => ?_, fun i x hx => ?_,
    fun i L k hL => ?_⟩
  · rw [CArr.getElem?_freeze] at hx
    obtain ⟨h1, h2⟩ := h.node i x hx
    exact ⟨h1, by simp only [tm, hv]; exact h2⟩
  · rw [CArr.getElem?_freeze] at hx
    simp only [rng, NArr.getElem?_freeze, hr]; exact h.r_eq i x hx
  · rw [CArr.getElem?_freeze] at hx
    simp only [lvl, NArr.getElem?_freeze, hl]; exact h.lv_eq i x hx
  · simp only [lvl, NArr.getElem?_freeze] at hL
    simp only [tm, rng, hv, NArr.getElem?_freeze]; exact h.closed i L k hL

end Store

namespace Sweep
def freezeSt (st : St) : St := { st with s := st.s.freeze }

theorem freezeSt_pre (st : St) : StPre st (freezeSt st) :=
  ⟨by rw [show (freezeSt st).s = st.s.freeze from rfl, Store.freeze_size]; exact Nat.le_refl _,
   fun i _ => Store.freeze_tm _ _, rfl, rfl, rfl, rfl⟩

theorem freezeSt_sok {st : St} (h : SOk st) : SOk (freezeSt st) where
  store := Store.freeze_inv h.store

end Sweep
end Sgcheck.U
