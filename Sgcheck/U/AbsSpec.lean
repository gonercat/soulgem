module

public import Sgcheck.U.OpSpecCore
public import Sgcheck.U.Lv
import all Init.Data.Nat.Bitwise.Basic
import all Init.Prelude
import all Std.Data.DHashMap.Basic
import all Std.Data.DHashMap.Internal.AssocList.Basic
import all Std.Data.DHashMap.Internal.Defs
import all Std.Data.DHashMap.Internal.Index
import all Std.Data.DHashMap.Raw

@[expose] public section

/-! # Closing a context variable (`absGo`) meets its specification -/

namespace Sgcheck.U
open Lean Lean4Lean Store

/-- `j` is `i` with level `d` closed at local depth `k`, in store `s`. -/
def AbsR (d : Nat) (s : Store) (i k j : Nat) : Prop :=
  j < s.size ∧ s.tm j d (k + 1) = s.tm i (d + 1) k ∧ s.lvl j ≤ d ∧ s.rng j ≤ max (s.rng i) (k + 1) ∧
    FvFrom s j [i]

theorem AbsR.mono {d : Nat} {s t : Store} {i k j : Nat} (hs : s.Inv) (h : AbsR d s i k j) (hle : s.Le t)
    (hi : i < s.size) : AbsR d t i k j := by
  obtain ⟨hj, he, hl, hr, hf⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hj hle.size, by rw [hle.tm _ hj, hle.tm _ hi, he], by rw [hle.lvl _ hj]; exact hl,
    by rw [hle.rng _ hj, hle.rng _ hi]; exact hr, fun hr' hn => ?_⟩
  have hr'' := hr'.of_le hs hle hj
  have hlt := hr''.lt hs hj
  rw [hle.nodes _ hlt] at hn
  obtain ⟨e, he', j', hj', hjn⟩ := hf hr'' hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  subst he'
  exact ⟨e, by simp, j', hj'.le hs hle hi, by rw [hle.nodes _ (hj'.lt hs hi)]; exact hjn⟩

/-- The abstraction memo's entries hold in store `s`. -/
def AbsMemoOK (d : Nat) (s : Store) (m : Std.HashMap UInt64 Nat) : Prop :=
  ∀ i k j, i < 4294967296 → k < 4294967296 → m[pack2 i k]? = some j → i < s.size ∧ AbsR d s i k j

theorem AbsMemoOK.mono {d : Nat} {s t : Store} {m} (hs : s.Inv) (h : AbsMemoOK d s m) (hle : s.Le t) :
    AbsMemoOK d t m := by
  intro i k j hib hkb hj
  obtain ⟨hi, hr⟩ := h i k j hib hkb hj
  exact ⟨Nat.lt_of_lt_of_le hi hle.size, hr.mono hs hle hi⟩

theorem AbsMemoOK.insert {d : Nat} {s : Store} {m} {i k j : Nat} (h : AbsMemoOK d s m)
    (hib : i < 4294967296) (hkb : k < 4294967296) (hi : i < s.size) (he : AbsR d s i k j) :
    AbsMemoOK d s (m.insert (pack2 i k) j) := by
  intro i' k' j' hib' hkb' hj'
  rw [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i heq
    simp only [beq_iff_eq] at heq
    obtain ⟨rfl, rfl⟩ := pack2_inj hib hkb hib' hkb' heq
    cases hj'; exact ⟨hi, he⟩
  · exact h i' k' j' hib' hkb' hj'

/-- What `absGo d i k` gives from `st`. -/
def AQ (d i k : Nat) (st : MS) (j : Nat) (st' : MS) : Prop :=
  st'.1.Inv ∧ st.1.Le st'.1 ∧ AbsMemoOK d st'.1 st'.2.1 ∧ st'.2.2 = st.2.2 ∧ AbsR d st'.1 i k j

theorem absR_node {d : Nat} {s t : Store} {i k j a b a' b' : Nat} {x y : Node}
    (hs : s.Inv) (ht : t.Inv) (hle : s.Le t) (hi : i < s.size) (hx : s.nodes[i]? = some x)
    (hy : t.nodes[j]? = some y) (hj : j < t.size)
    (ha : AbsR d t a k a') (hb : AbsR d t b (k + 1) b' ∨ AbsR d t b k b')
    (hden : t.tm j d (k + 1) = t.tm i (d + 1) k)
    (hlv : y.level t.lv ≤ max (t.lvl a') (t.lvl b')) (hrg : y.range t.r ≤ max (s.rng i) (k + 1))
    (hreach : ∀ {i' l A}, Reach t j i' → t.nodes[i']? = some (.fvar l A) →
      Reach t a' i' ∨ Reach t b' i')
    (hsub : ∀ {i'}, Reach t a i' ∨ Reach t b i' → Reach t i i') :
    AbsR d t i k j := by
  have hbl : t.lvl b' ≤ d := by rcases hb with h | h <;> exact h.2.2.1
  refine ⟨hj, hden, by rw [ht.lv_eq j y hy]; have := ha.2.2.1; omega,
    by rw [ht.r_eq j y hy, hle.rng _ hi]; exact hrg, fun hr hn => ?_⟩
  rcases hreach hr hn with h | h
  · obtain ⟨e, he, j', hj', hjn⟩ := ha.2.2.2.2 h hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    exact ⟨i, by simp, j', hsub (.inl hj'), hjn⟩
  · have hf : FvFrom t b' [b] := by rcases hb with h | h <;> exact h.2.2.2.2
    obtain ⟨e, he, j', hj', hjn⟩ := hf h hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    exact ⟨i, by simp, j', hsub (.inr hj'), hjn⟩

theorem absGo_spec (d : Nat) : ∀ i k (st : MS), st.1.Inv → AbsMemoOK d st.1 st.2.1 → i < st.1.size →
    Spec (absGo d i k) st (AQ d i k st) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro k st hs hm hi
  rw [absGo]
  simp only [bind, pure, modify, modifyGet, MonadStateOf.modifyGet]
  apply spec_bind; apply spec_rd
  split
  · rename_i hl
    refine spec_pure ⟨hs, .refl _, hm, rfl, hi, (tm_shift hs d i k hl), hl, by omega, fun hr hn => ?_⟩
    exact ⟨i, by simp, _, hr, hn⟩
  rename_i hl
  apply spec_bind; apply spec_rd
  have fin : ∀ (j : Nat) (st₂ : MS), AQ d i k st j st₂ →
      Spec (if (lt32 i && lt32 k) = true then
          EStateM.bind (EStateM.modifyGet fun s => (PUnit.unit, s.fst, s.2.fst.insert (pack2 i k) j, s.2.snd))
            fun _ => EStateM.pure j
        else EStateM.pure j) st₂ (AQ d i k st) := by
    intro j st₂ ⟨h1, h2, h3, h4, h5⟩
    split
    · rename_i hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, lt32_iff] at hu
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      have hi₂ : i < st₂.1.size := Nat.lt_of_lt_of_le hi h2.size
      exact ⟨h1, h2, h3.insert hu.1 hu.2 hi₂ h5, h4, h5⟩
    · exact spec_pure ⟨h1, h2, h3, h4, h5⟩
  have chk : ∀ (cont : OpM Nat), Spec cont st (AQ d i k st) →
      Spec (if (lt32 i && lt32 k) = true then
        EStateM.bind (rd fun x => x.snd.fst[pack2 i k]?) fun o => match o with
          | some j => EStateM.pure j | _ => cont
        else cont) st (AQ d i k st) := by
    intro cont hc
    split
    · rename_i hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, lt32_iff] at hu
      apply spec_bind; apply spec_rd
      split
      · rename_i j hj
        obtain ⟨-, hr⟩ := hm i k j hu.1 hu.2 hj
        exact spec_pure ⟨hs, .refl _, hm, rfl, hr⟩
      · exact hc
    · exact hc
  split
  · rename_i l A hx
    split
    · rename_i hld
      subst hld
      refine spec_mkMn hs trivial fun t j ht hle hj he hn => ⟨ht, hle, hm.mono hs hle, rfl, hj, ?_, ?_, ?_, ?_⟩
      · rw [he, hle.tm _ hi, tm_node hs hx]
        simp only [Node.normLv, Node.denote]; congr 1; omega
      · rw [ht.lv_eq j _ hn]; simp only [Node.normLv, Node.level]; omega
      · rw [ht.r_eq j _ hn]; simp only [Node.normLv, Node.range]; omega
      · intro i' l' A' hr hn'
        cases hr with
        | refl => rw [hn] at hn'; cases hn'
        | appF h _ | appA h _ | lamA h _ | lamB h _ | piA h _ | piB h _ | ann h _ => rw [hn] at h; cases h
    · exact spec_throw
  · rename_i f x hx
    split
    · rename_i hfx
      apply chk
      apply spec_bind
      refine spec_mono (ih f hfx.1 k st hs hm (by omega)) fun f' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih x hfx.2 k st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun x' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le (by omega) l1.size)
      refine spec_mkMn s2 ⟨Nat.lt_of_lt_of_le r1.1 l2.size, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have hf1 : f < st.1.size := by omega
      have hx1 : x < st.1.size := by omega
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hf1 l1.size) l2.size)
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx1 l1.size) l2.size)
      have hxt : t.nodes[i]? = some (.app f x) := by rw [hlt.nodes _ hi]; exact hx
      refine absR_node hs ht hlt hi hx hn hj ra (.inr rb) ?_ ?_ ?_ ?_ ?_
      · rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote]
        rw [show tmOf st₂.1.v f' = st₂.1.tm f' from rfl, show tmOf st₂.1.v x' = st₂.1.tm x' from rfl,
          show tmOf t.v f = t.tm f from rfl, show tmOf t.v x = t.tm x from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1, rb.2.1]
      · simp only [Node.normLv, Node.level]; exact Nat.le_refl _
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.2.1; have h2 := rb.2.2.2.1
        rw [hlt.rng _ hf1] at h1; rw [hlt.rng _ hx1] at h2
        simp only [Node.range] at h0
        simp only [Node.normLv, Node.range]
        simp only [rng] at h0 h1 h2 ⊢; omega
      · intro i' l' A' hr hn'
        cases hr with
        | refl => rw [hn] at hn'; cases hn'
        | appF h h' => rw [hn] at h; cases h; exact .inl h'
        | appA h h' => rw [hn] at h; cases h; exact .inr h'
        | lamA h _ | lamB h _ | piA h _ | piB h _ | ann h _ => rw [hn] at h; cases h
      · intro i' h; rcases h with h | h
        · exact .appF hxt h
        · exact .appA hxt h
    · exact spec_throw
  · rename_i A b hx
    split
    · rename_i hAb
      apply chk
      apply spec_bind
      refine spec_mono (ih A hAb.1 k st hs hm (by omega)) fun A' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun b' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le (by omega) l1.size)
      refine spec_mkMn s2 ⟨Nat.lt_of_lt_of_le r1.1 l2.size, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have hA1 : A < st.1.size := by omega
      have hb1 : b < st.1.size := by omega
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hA1 l1.size) l2.size)
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb1 l1.size) l2.size)
      have hxt : t.nodes[i]? = some (.lam A b) := by rw [hlt.nodes _ hi]; exact hx
      refine absR_node hs ht hlt hi hx hn hj ra (.inl rb) ?_ ?_ ?_ ?_ ?_
      · rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote]
        rw [show tmOf st₂.1.v A' = st₂.1.tm A' from rfl, show tmOf st₂.1.v b' = st₂.1.tm b' from rfl,
          show tmOf t.v A = t.tm A from rfl, show tmOf t.v b = t.tm b from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1, rb.2.1]
      · simp only [Node.normLv, Node.level]; exact Nat.le_refl _
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.2.1; have h2 := rb.2.2.2.1
        rw [hlt.rng _ hA1] at h1; rw [hlt.rng _ hb1] at h2
        simp only [Node.range] at h0
        simp only [Node.normLv, Node.range]
        simp only [rng] at h0 h1 h2 ⊢; omega
      · intro i' l' A'' hr hn'
        cases hr with
        | refl => rw [hn] at hn'; cases hn'
        | lamA h h' => rw [hn] at h; cases h; exact .inl h'
        | lamB h h' => rw [hn] at h; cases h; exact .inr h'
        | appF h _ | appA h _ | piA h _ | piB h _ | ann h _ => rw [hn] at h; cases h
      · intro i' h; rcases h with h | h
        · exact .lamA hxt h
        · exact .lamB hxt h
    · exact spec_throw
  · rename_i A b hx
    split
    · rename_i hAb
      apply chk
      apply spec_bind
      refine spec_mono (ih A hAb.1 k st hs hm (by omega)) fun A' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun b' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le (by omega) l1.size)
      refine spec_mkMn s2 ⟨Nat.lt_of_lt_of_le r1.1 l2.size, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have hA1 : A < st.1.size := by omega
      have hb1 : b < st.1.size := by omega
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hA1 l1.size) l2.size)
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb1 l1.size) l2.size)
      have hxt : t.nodes[i]? = some (.pi A b) := by rw [hlt.nodes _ hi]; exact hx
      refine absR_node hs ht hlt hi hx hn hj ra (.inl rb) ?_ ?_ ?_ ?_ ?_
      · rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote]
        rw [show tmOf st₂.1.v A' = st₂.1.tm A' from rfl, show tmOf st₂.1.v b' = st₂.1.tm b' from rfl,
          show tmOf t.v A = t.tm A from rfl, show tmOf t.v b = t.tm b from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1, rb.2.1]
      · simp only [Node.normLv, Node.level]; exact Nat.le_refl _
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.2.1; have h2 := rb.2.2.2.1
        rw [hlt.rng _ hA1] at h1; rw [hlt.rng _ hb1] at h2
        simp only [Node.range] at h0
        simp only [Node.normLv, Node.range]
        simp only [rng] at h0 h1 h2 ⊢; omega
      · intro i' l' A'' hr hn'
        cases hr with
        | refl => rw [hn] at hn'; cases hn'
        | piA h h' => rw [hn] at h; cases h; exact .inl h'
        | piB h h' => rw [hn] at h; cases h; exact .inr h'
        | appF h _ | appA h _ | lamA h _ | lamB h _ | ann h _ => rw [hn] at h; cases h
      · intro i' h; rcases h with h | h
        · exact .piA hxt h
        · exact .piB hxt h
    · exact spec_throw
  · exact spec_throw

end Sgcheck.U
