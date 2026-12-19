module

public import Sgcheck.U.Ops
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Nat.Power2.Basic
import all Init.Data.Repr
import all Init.Prelude
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section
/-! # The `Spec` triple for store operations and the packed memo keys -/

namespace Sgcheck.U
open Lean Lean4Lean

/-- `x` from `st`: every success satisfies `Q`. -/
def Spec {α : Type} (x : OpM α) (st : MS) (Q : α → MS → Prop) : Prop := ∀ a st', x st = .ok a st' → Q a st'

theorem spec_pure {α} {a : α} {st Q} (h : Q a st) : Spec (EStateM.pure a) st Q := by
  intro a' st' he; cases he; exact h

theorem spec_bind {α β} {x : OpM α} {f : α → OpM β} {st Q} (h : Spec x st fun a st₁ => Spec (f a) st₁ Q) :
    Spec (EStateM.bind x f) st Q := by
  intro b st' he
  simp only [EStateM.bind] at he
  split at he
  · rename_i a st₁ hx; exact h a st₁ hx b st' he
  · cases he

theorem spec_throw {α} {st Q} : Spec (throw () : OpM α) st Q := by
  intro a st' he; cases he

theorem spec_rd {α} {g : MS → α} {st Q} (h : Q (g st) st) : Spec (rd g) st Q := by
  intro a st' he; cases he; exact h

theorem spec_modifyGet {α} {f : MS → α × MS} {st Q} (h : Q (f st).1 (f st).2) : Spec (EStateM.modifyGet f) st Q := by
  intro a st' he; simp only [EStateM.modifyGet] at he; cases he; exact h

theorem spec_mkM {x : Node} {st : MS} {Q} (hs : st.1.Inv) (hx : x.Below st.1.size)
    (h : ∀ t j, t.Inv → st.1.Le t → j < t.size → t.tm j = x.normLv.denote st.1.v → Q j (t, st.2.1, st.2.2)) :
    Spec (mkM x) st Q := by
  intro a st' he
  obtain ⟨s, m, l⟩ := st
  simp only [mkM] at he; cases he
  obtain ⟨h1, h2, h3, h4⟩ := Store.intern_spec hs hx
  exact h _ _ h1 h2 h3 h4

theorem spec_mkMn {x : Node} {st : MS} {Q} (hs : st.1.Inv) (hx : x.Below st.1.size)
    (h : ∀ t j, t.Inv → st.1.Le t → j < t.size → t.tm j = x.normLv.denote st.1.v → t.nodes[j]? = some x.normLv →
      Q j (t, st.2.1, st.2.2)) :
    Spec (mkM x) st Q := by
  intro a st' he
  obtain ⟨s, m, l⟩ := st
  simp only [mkM] at he; cases he
  obtain ⟨h1, h2, h3, h4⟩ := Store.intern_spec hs hx
  exact h _ _ h1 h2 h3 h4 (Store.intern_node x)

theorem spec_mono {α} {x : OpM α} {st} {Q Q' : α → MS → Prop} (h : Spec x st Q) (hq : ∀ a s, Q a s → Q' a s) :
    Spec x st Q' := fun a st' he => hq a st' (h a st' he)

theorem nat_toUInt64_toNat (n : Nat) : n.toUInt64.toNat = n % 2 ^ 64 := by
  simp [Nat.toUInt64, UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]

theorem pack2_toNat {i k : Nat} (hi : i < 4294967296) (hk : k < 4294967296) :
    (pack2 i k).toNat = i * 4294967296 + k := by
  simp only [pack2, UInt64.toNat_add, UInt64.toNat_shiftLeft, nat_toUInt64_toNat, Nat.shiftLeft_eq]
  have h3 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h3]
  omega

theorem pack2_inj {i k i' k' : Nat} (hi : i < 4294967296) (hk : k < 4294967296)
    (hi' : i' < 4294967296) (hk' : k' < 4294967296) (h : pack2 i k = pack2 i' k') : i = i' ∧ k = k' := by
  have ht := congrArg UInt64.toNat h
  rw [pack2_toNat hi hk, pack2_toNat hi' hk'] at ht
  omega

theorem pack3_toNat {n i k : Nat} (hn : n < 65536) (hi : i < 4294967296) (hk : k < 65536) :
    (pack3 n i k).toNat = i * 4294967296 + n * 65536 + k := by
  simp only [pack3, UInt64.toNat_add, UInt64.toNat_shiftLeft, nat_toUInt64_toNat, Nat.shiftLeft_eq]
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
  rw [h32, h16]
  omega

theorem pack3_inj {n i k n' i' k' : Nat} (hn : n < 65536) (hi : i < 4294967296) (hk : k < 65536)
    (hn' : n' < 65536) (hi' : i' < 4294967296) (hk' : k' < 65536)
    (h : pack3 n i k = pack3 n' i' k') : n = n' ∧ i = i' ∧ k = k' := by
  have ht := congrArg UInt64.toNat h
  rw [pack3_toNat hn hi hk, pack3_toNat hn' hi' hk'] at ht
  omega

theorem toUInt64_inj {i i' : Nat} (hi : i < 4294967296) (hi' : i' < 4294967296)
    (h : i.toUInt64 = i'.toUInt64) : i = i' := by
  have ht := congrArg UInt64.toNat h
  rw [nat_toUInt64_toNat, nat_toUInt64_toNat] at ht
  omega

end Sgcheck.U
