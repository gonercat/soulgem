module

public import Sgcheck.U.OpSpecCore
public import Sgcheck.U.Lv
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

/-! # The store operations meet their specifications -/
namespace Sgcheck.U
open Lean Lean4Lean Store

theorem tm_of_node {s : Store} (hs : s.Inv) {i : Nat} {x : Node} (h : s.nodes[i]? = some x) :
    s.tm i = x.denote s.v := (hs.node i x h).2

theorem tm_liftC {s : Store} (hs : s.Inv) (n L : Nat) (i : Nat) :
    ∀ c, s.rng i ≤ c → s.tm i L (c + n) = (s.tm i L c).liftN n c := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro c hr
  cases hx : s.nodes[i]? with
  | none => rw [tm_none hs hx, tm_none hs hx]; rfl
  | some x =>
    have hb := (hs.node i x hx).1
    have hrx := hs.r_eq i x hx
    rw [tm_node hs hx, tm_node hs hx]
    cases x with
    | bvar j =>
      simp only [Node.range] at hrx; simp only [rng] at hrx hr
      simp only [Node.denote, VExpr.liftN, liftVar_lt (show j < c by omega)]
    | sort u => rfl
    | const c' us => rfl
    | lit m => exact ((Soulgem.SpecK.natB_closed m).liftN_eq (Nat.zero_le _)).symm
    | app a b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [rng] at hrx hr
      simp only [Node.denote, VExpr.liftN]
      rw [show tmOf s.v a = s.tm a from rfl, show tmOf s.v b = s.tm b from rfl,
        ih a hb.1 c (by simp only [rng]; omega), ih b hb.2 c (by simp only [rng]; omega)]
    | lam A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [rng] at hrx hr
      simp only [Node.denote, VExpr.liftN]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 c (by simp only [rng]; omega), show c + n + 1 = c + 1 + n by omega,
        ih b hb.2 (c + 1) (by simp only [rng]; omega)]
    | pi A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [rng] at hrx hr
      simp only [Node.denote, VExpr.liftN]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 c (by simp only [rng]; omega), show c + n + 1 = c + 1 + n by omega,
        ih b hb.2 (c + 1) (by simp only [rng]; omega)]
    | fvar l A =>
      simp only [Node.denote, VExpr.liftN, liftVar_le (show c ≤ c + (L - 1 - l) by omega)]
      congr 1; omega

theorem tm_lift0 {s : Store} (hs : s.Inv) {a : Nat} (ha : s.rng a = 0) (L k : Nat) :
    s.tm a L k = (s.tm a L 0).liftN k := by
  have h := tm_liftC hs k L a 0 (by omega)
  rwa [Nat.zero_add] at h

theorem tm_inst_skip_gen {s : Store} (hs : s.Inv) (L : Nat) (x : VExpr) (i : Nat) :
    ∀ k, s.rng i ≤ k → (s.tm i L (k + 1)).inst x k = s.tm i L k := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro k hr
  cases hx : s.nodes[i]? with
  | none => rw [tm_none hs hx, tm_none hs hx]; rfl
  | some y =>
    have hb := (hs.node i y hx).1
    have hrx := hs.r_eq i y hx
    rw [tm_node hs hx, tm_node hs hx]
    cases y with
    | bvar j =>
      simp only [Node.range] at hrx; simp only [rng] at hrx hr
      have hj : j < k := by omega
      simp [Node.denote, VExpr.inst, VExpr.instVar, hj]
    | sort u => rfl
    | const c us => rfl
    | lit m => exact (Soulgem.SpecK.natB_closed m).instN_eq (Nat.zero_le _)
    | app a b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [rng] at hrx hr
      simp only [Node.denote, VExpr.inst]
      rw [show tmOf s.v a = s.tm a from rfl, show tmOf s.v b = s.tm b from rfl,
        ih a hb.1 k (by simp only [rng]; omega), ih b hb.2 k (by simp only [rng]; omega)]
    | lam A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [rng] at hrx hr
      simp only [Node.denote, VExpr.inst]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 k (by simp only [rng]; omega), ih b hb.2 (k + 1) (by simp only [rng]; omega)]
    | pi A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [rng] at hrx hr
      simp only [Node.denote, VExpr.inst]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 k (by simp only [rng]; omega), ih b hb.2 (k + 1) (by simp only [rng]; omega)]
    | fvar l A =>
      have h1 : ¬ (k + 1 + (L - 1 - l) < k) := by omega
      have h2 : ¬ (k + 1 + (L - 1 - l) = k) := by omega
      simp only [Node.denote, VExpr.inst, VExpr.instVar, h1, h2, ite_false]
      congr 1; omega

theorem tm_inst_skip {s : Store} (hs : s.Inv) {i k : Nat} (hr : s.rng i ≤ k) (L : Nat) (x : VExpr) :
    (s.tm i L (k + 1)).inst x k = s.tm i L k :=
  tm_inst_skip_gen hs L x i k hr

theorem mem_pair_lt {s : Store} {i a : Nat} (hi : i < s.size) (ha : a < s.size) : ∀ e ∈ [i, a], e < s.size := by
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> assumption

/-- `j` is `i` with the closed id `a` substituted for local variable `k`, in store `s`. -/
def IR (a : Nat) (s : Store) (i k j : Nat) : Prop :=
  j < s.size ∧ (∀ L, s.tm j L k = (s.tm i L (k + 1)).inst (s.tm a L 0) k) ∧ s.rng j ≤ max k (s.rng i - 1) ∧
    s.lvl j ≤ max (s.lvl i) (s.lvl a) ∧ FvFrom s j [i, a]

theorem IR.mono {a : Nat} {s t : Store} {i k j : Nat} (hs : s.Inv) (h : IR a s i k j) (hle : s.Le t)
    (hi : i < s.size) (ha : a < s.size) : IR a t i k j := by
  obtain ⟨hj, he, hr, hl, hf⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hj hle.size, fun L => by rw [hle.tm _ hj, hle.tm _ hi, hle.tm _ ha, he L],
    by rw [hle.rng _ hj, hle.rng _ hi]; exact hr, by rw [hle.lvl _ hj, hle.lvl _ hi, hle.lvl _ ha]; exact hl,
    hf.le hs hle hj (mem_pair_lt hi ha)⟩

/-- The inst memo's entries hold in store `s`, for the substituted id `a`. -/
def InstMemoOK (a : Nat) (s : Store) (m : Std.HashMap UInt64 Nat) : Prop :=
  ∀ i k j, i < 4294967296 → k < 4294967296 → m[pack2 i k]? = some j → i < s.size ∧ IR a s i k j

theorem InstMemoOK.mono {a : Nat} {s t : Store} {m} (hs : s.Inv) (h : InstMemoOK a s m) (hle : s.Le t)
    (ha : a < s.size) : InstMemoOK a t m := by
  intro i k j hib hkb hj
  obtain ⟨hi, hr⟩ := h i k j hib hkb hj
  exact ⟨Nat.lt_of_lt_of_le hi hle.size, hr.mono hs hle hi ha⟩

theorem InstMemoOK.insert {a : Nat} {s : Store} {m} {i k j : Nat} (h : InstMemoOK a s m)
    (hib : i < 4294967296) (hkb : k < 4294967296) (hi : i < s.size) (he : IR a s i k j) :
    InstMemoOK a s (m.insert (pack2 i k) j) := by
  intro i' k' j' hib' hkb' hj'
  rw [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i heq
    simp only [beq_iff_eq] at heq
    obtain ⟨rfl, rfl⟩ := pack2_inj hib hkb hib' hkb' heq
    cases hj'; exact ⟨hi, he⟩
  · exact h i' k' j' hib' hkb' hj'

/-- What `instGo a i k` gives from `st`. -/
def IQ (a i k : Nat) (st : MS) (j : Nat) (st' : MS) : Prop :=
  st'.1.Inv ∧ st.1.Le st'.1 ∧ InstMemoOK a st'.1 st'.2.1 ∧ st'.2.2 = st.2.2 ∧ IR a st'.1 i k j

theorem iR_node {a : Nat} {s t : Store} {i k j c d c' d' : Nat} {y : Node}
    (ht : t.Inv) (hle : s.Le t) (hi : i < s.size)
    (hy : t.nodes[j]? = some y) (hj : j < t.size)
    (hc : IR a t c k c') (hd : IR a t d (k + 1) d' ∨ IR a t d k d')
    (hden : ∀ L, t.tm j L k = (t.tm i L (k + 1)).inst (t.tm a L 0) k)
    (hlv : y.level t.lv = max (t.lvl c') (t.lvl d')) (hlvi : max (t.lvl c) (t.lvl d) ≤ t.lvl i)
    (hrg : y.range t.r ≤ max k (s.rng i - 1))
    (hreach : ∀ {i' l A}, Reach t j i' → t.nodes[i']? = some (.fvar l A) → Reach t c' i' ∨ Reach t d' i')
    (hsub : ∀ {i'}, Reach t c i' ∨ Reach t d i' → Reach t i i') :
    IR a t i k j := by
  have hdl : t.lvl d' ≤ max (t.lvl d) (t.lvl a) := by rcases hd with h | h <;> exact h.2.2.2.1
  have hcl := hc.2.2.2.1
  refine ⟨hj, hden, by rw [ht.r_eq j y hy, hle.rng _ hi]; exact hrg,
    by rw [ht.lv_eq j y hy, hlv]; omega, fun hr hn => ?_⟩
  have lift : ∀ {e e'}, FvFrom t e' [e, a] → (∀ {i'}, Reach t e i' → Reach t i i') → FvFrom t e' [i, a] := by
    intro e e' hf hsb i' l A hr hn
    obtain ⟨e'', he, j', hj', hjn⟩ := hf hr hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨i, by simp, j', hsb hj', hjn⟩
    · exact ⟨_, by simp, j', hj', hjn⟩
  rcases hreach hr hn with h | h
  · exact lift hc.2.2.2.2 (fun h' => hsub (.inl h')) h hn
  · have hf : FvFrom t d' [d, a] := by rcases hd with h | h <;> exact h.2.2.2.2
    exact lift hf (fun h' => hsub (.inr h')) h hn

theorem instGo_spec (a : Nat) : ∀ i k (st : MS), st.1.Inv → InstMemoOK a st.1 st.2.1 → a < st.1.size →
    i < st.1.size → Spec (instGo a i k) st (IQ a i k st) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro k st hs hm ha hi
  rw [instGo]
  simp only [bind, pure, modify, modifyGet, MonadStateOf.modifyGet]
  apply spec_bind; apply spec_rd
  split
  · rename_i hl
    exact spec_pure ⟨hs, .refl _, hm, rfl, hi, fun L => (tm_inst_skip hs hl L _).symm, by omega, by omega,
      FvFrom.self (by simp)⟩
  rename_i hl
  apply spec_bind; apply spec_rd
  have fin : ∀ (j : Nat) (st₂ : MS), IQ a i k st j st₂ →
      Spec (if (lt32 i && lt32 k) = true then
          EStateM.bind (EStateM.modifyGet fun s => (PUnit.unit, s.fst, s.2.fst.insert (pack2 i k) j, s.2.snd))
            fun _ => EStateM.pure j
        else EStateM.pure j) st₂ (IQ a i k st) := by
    intro j st₂ ⟨h1, h2, h3, h4, h5⟩
    split
    · rename_i hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, lt32_iff] at hu
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      exact ⟨h1, h2, h3.insert hu.1 hu.2 (Nat.lt_of_lt_of_le hi h2.size) h5, h4, h5⟩
    · exact spec_pure ⟨h1, h2, h3, h4, h5⟩
  have chk : ∀ (cont : OpM Nat), Spec cont st (IQ a i k st) →
      Spec (if (lt32 i && lt32 k) = true then
        EStateM.bind (rd fun x => x.snd.fst[pack2 i k]?) fun o => match o with
          | some j => EStateM.pure j | _ => cont
        else cont) st (IQ a i k st) := by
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
  have hleaf : ∀ {x : Node}, st.1.nodes[i]? = some x → x.range st.1.r = 0 → False := by
    intro x hx h0; have := hs.r_eq i x hx; omega
  split
  · rename_i b hx
    have hrx := hs.r_eq i _ hx; simp only [Node.range] at hrx
    split
    · exfalso; omega
    rename_i hbk
    split
    · rename_i hbk'
      apply spec_bind; apply spec_rd
      split
      · rename_i ha0
        refine spec_pure ⟨hs, .refl _, hm, rfl, ha, fun L => ?_, by omega, by omega, FvFrom.self (by simp)⟩
        rw [tm_node hs hx]
        show _ = VExpr.instVar b _ k
        rw [VExpr.instVar, if_neg hbk, if_pos hbk']
        exact tm_lift0 hs ha0 L k
      · exact spec_throw
    · rename_i hbk'
      refine spec_mkMn hs trivial fun t j ht hle hj he hn => ⟨ht, hle, hm.mono hs hle ha, rfl, hj, fun L => ?_, ?_, ?_, ?_⟩
      · rw [he, hle.tm _ hi, tm_node hs hx]
        show VExpr.bvar (b - 1) = VExpr.instVar b _ k
        rw [VExpr.instVar, if_neg hbk, if_neg hbk']
      · rw [ht.r_eq j _ hn, hle.rng _ hi]; simp only [Node.normLv, Node.range]; omega
      · rw [ht.lv_eq j _ hn]; simp only [Node.normLv, Node.level]; omega
      · intro i' l' A' hr hn'
        cases hr with
        | refl => rw [hn] at hn'; cases hn'
        | appF h _ | appA h _ | lamA h _ | lamB h _ | piA h _ | piB h _ | ann h _ => rw [hn] at h; cases h
  · rename_i u hx; exact (hleaf hx rfl).elim
  · rename_i c us hx; exact (hleaf hx rfl).elim
  · rename_i l A hx; exact (hleaf hx rfl).elim
  · rename_i n hx; exact (hleaf hx rfl).elim
  · rename_i f x hx
    split
    · rename_i hfx
      apply chk
      apply spec_bind
      refine spec_mono (ih f hfx.1 k st hs hm ha (by omega)) fun f' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      have ha1 : a < st₁.1.size := Nat.lt_of_lt_of_le ha l1.size
      refine spec_mono (ih x hfx.2 k st₁ s1 m1 ha1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun x' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have ha2 : a < st₂.1.size := Nat.lt_of_lt_of_le ha1 l2.size
      have hf1 : f < st.1.size := by omega
      have hx1 : x < st.1.size := by omega
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le hf1 l1.size) ha1
      refine spec_mkMn s2 ⟨r1'.1, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle ha2, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hf1 l1.size) l2.size) ha2
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx1 l1.size) l2.size) ha2
      have hxt : t.nodes[i]? = some (.app f x) := by rw [hlt.nodes _ hi]; exact hx
      refine iR_node ht hlt hi hn hj ra (.inr rb) ?_ rfl ?_ ?_ ?_ ?_
      · intro L
        rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote, VExpr.inst]
        rw [show tmOf st₂.1.v f' = st₂.1.tm f' from rfl, show tmOf st₂.1.v x' = st₂.1.tm x' from rfl,
          show tmOf t.v f = t.tm f from rfl, show tmOf t.v x = t.tm x from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1 L, rb.2.1 L]
      · have h0 := hs.lv_eq i _ hx; simp only [Node.level] at h0
        rw [hlt.lvl _ hi, hlt.lvl _ hf1, hlt.lvl _ hx1]; simp only [lvl] at h0 ⊢; omega
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.1; have h2 := rb.2.2.1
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
      refine spec_mono (ih A hAb.1 k st hs hm ha (by omega)) fun A' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      have ha1 : a < st₁.1.size := Nat.lt_of_lt_of_le ha l1.size
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 m1 ha1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun b' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have ha2 : a < st₂.1.size := Nat.lt_of_lt_of_le ha1 l2.size
      have hA1 : A < st.1.size := by omega
      have hb1 : b < st.1.size := by omega
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le hA1 l1.size) ha1
      refine spec_mkMn s2 ⟨r1'.1, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle ha2, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hA1 l1.size) l2.size) ha2
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb1 l1.size) l2.size) ha2
      have hxt : t.nodes[i]? = some (.lam A b) := by rw [hlt.nodes _ hi]; exact hx
      refine iR_node ht hlt hi hn hj ra (.inl rb) ?_ rfl ?_ ?_ ?_ ?_
      · intro L
        rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote, VExpr.inst]
        rw [show tmOf st₂.1.v A' = st₂.1.tm A' from rfl, show tmOf st₂.1.v b' = st₂.1.tm b' from rfl,
          show tmOf t.v A = t.tm A from rfl, show tmOf t.v b = t.tm b from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1 L, rb.2.1 L]
      · have h0 := hs.lv_eq i _ hx; simp only [Node.level] at h0
        rw [hlt.lvl _ hi, hlt.lvl _ hA1, hlt.lvl _ hb1]; simp only [lvl] at h0 ⊢; omega
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.1; have h2 := rb.2.2.1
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
      refine spec_mono (ih A hAb.1 k st hs hm ha (by omega)) fun A' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      have ha1 : a < st₁.1.size := Nat.lt_of_lt_of_le ha l1.size
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 m1 ha1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun b' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have ha2 : a < st₂.1.size := Nat.lt_of_lt_of_le ha1 l2.size
      have hA1 : A < st.1.size := by omega
      have hb1 : b < st.1.size := by omega
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le hA1 l1.size) ha1
      refine spec_mkMn s2 ⟨r1'.1, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle ha2, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hA1 l1.size) l2.size) ha2
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb1 l1.size) l2.size) ha2
      have hxt : t.nodes[i]? = some (.pi A b) := by rw [hlt.nodes _ hi]; exact hx
      refine iR_node ht hlt hi hn hj ra (.inl rb) ?_ rfl ?_ ?_ ?_ ?_
      · intro L
        rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote, VExpr.inst]
        rw [show tmOf st₂.1.v A' = st₂.1.tm A' from rfl, show tmOf st₂.1.v b' = st₂.1.tm b' from rfl,
          show tmOf t.v A = t.tm A from rfl, show tmOf t.v b = t.tm b from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1 L, rb.2.1 L]
      · have h0 := hs.lv_eq i _ hx; simp only [Node.level] at h0
        rw [hlt.lvl _ hi, hlt.lvl _ hA1, hlt.lvl _ hb1]; simp only [lvl] at h0 ⊢; omega
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.1; have h2 := rb.2.2.1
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

/-! ### One-pass telescope substitution (`instManyGo`) -/

/-- The one-argument passes in order: `a` (the outermost of the telescope's arguments) at the highest variable. -/
def instSeq : VExpr → List VExpr → Nat → VExpr
  | e, [], _ => e
  | e, a :: as, k => instSeq (e.inst a (k + as.length)) as k

theorem instSeq_app : ∀ (as : List VExpr) (f x : VExpr) (k : Nat),
    instSeq (.app f x) as k = .app (instSeq f as k) (instSeq x as k)
  | [], _, _, _ => rfl
  | _ :: as, _, _, k => instSeq_app as _ _ k

theorem instSeq_lam : ∀ (as : List VExpr) (A b : VExpr) (k : Nat),
    instSeq (.lam A b) as k = .lam (instSeq A as k) (instSeq b as (k + 1))
  | [], _, _, _ => rfl
  | a :: as, A, b, k => by
    show instSeq (.lam (A.inst a (k + as.length)) (b.inst a (k + as.length + 1))) as k = _
    rw [instSeq_lam as]
    show _ = VExpr.lam _ (instSeq (b.inst a (k + 1 + as.length)) as (k + 1))
    rw [Nat.add_right_comm k 1 as.length]; rfl

theorem instSeq_forallE : ∀ (as : List VExpr) (A b : VExpr) (k : Nat),
    instSeq (.forallE A b) as k = .forallE (instSeq A as k) (instSeq b as (k + 1))
  | [], _, _, _ => rfl
  | a :: as, A, b, k => by
    show instSeq (.forallE (A.inst a (k + as.length)) (b.inst a (k + as.length + 1))) as k = _
    rw [instSeq_forallE as]
    show _ = VExpr.forallE _ (instSeq (b.inst a (k + 1 + as.length)) as (k + 1))
    rw [Nat.add_right_comm k 1 as.length]; rfl

theorem instSeq_closed : ∀ (as : List VExpr) {e : VExpr} {k : Nat}, e.ClosedN k → instSeq e as k = e
  | [], _, _, _ => rfl
  | a :: as, e, k, h => by
    show instSeq (e.inst a (k + as.length)) as k = e
    rw [h.instN_eq (Nat.le_add_right _ _)]; exact instSeq_closed as h

theorem instSeq_liftN : ∀ (as : List VExpr) (a : VExpr) (k : Nat),
    instSeq (a.liftN (k + as.length)) as k = a.liftN k
  | [], _, _ => rfl
  | b :: as, a, k => by
    show instSeq ((a.liftN (k + (as.length + 1))).inst b (k + as.length)) as k = _
    rw [← Nat.add_assoc, VExpr.inst_liftN_lo]; exact instSeq_liftN as a k

theorem instSeq_bvar_hi : ∀ (as : List VExpr) {j k : Nat}, k + as.length ≤ j →
    instSeq (.bvar j) as k = .bvar (j - as.length)
  | [], _, _, _ => rfl
  | a :: as, j, k, h => by
    simp only [List.length_cons] at h
    show instSeq (VExpr.instVar j a (k + as.length)) as k = _
    rw [VExpr.instVar, if_neg (by omega), if_neg (by omega), instSeq_bvar_hi as (by omega)]
    simp only [List.length_cons]; congr 1; omega

theorem instSeq_bvar_mid : ∀ (as : List VExpr) {t k : Nat} (ht : t < as.length),
    instSeq (.bvar (k + t)) as k = (as.reverse[t]'(by simpa using ht)).liftN k
  | [], _, _, ht => absurd ht (Nat.not_lt_zero _)
  | a :: as, t, k, ht => by
    simp only [List.length_cons] at ht
    show instSeq (VExpr.instVar (k + t) a (k + as.length)) as k = _
    simp only [List.reverse_cons]
    by_cases h : t < as.length
    · rw [VExpr.instVar, if_pos (by omega), instSeq_bvar_mid as h, List.getElem_append_left]
    · have ht' : t = as.length := by omega
      subst ht'
      rw [VExpr.instVar, if_neg (by omega), if_pos rfl, instSeq_liftN as]
      simp

theorem instSeq_bvar (as : List VExpr) (b k : Nat) :
    instSeq (.bvar b) as k = if b < k then .bvar b else if h : b - k < as.length then
      (as.reverse[b - k]'(by simpa using h)).liftN k else .bvar (b - as.length) := by
  split
  · exact instSeq_closed as (show b < k from ‹_›)
  · split
    · rename_i h1 h2
      have := instSeq_bvar_mid as (k := k) h2
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · exact instSeq_bvar_hi as (by omega)

/-- The arguments' depth-`L` reads: `rs` innermost first, so the spec's arguments are `rs` reversed. -/
def ManyArgs (s : Store) (rs : Array Nat) (L : Nat) : List VExpr := (rs.toList.map fun r => s.tm r L 0).reverse

theorem ManyArgs.le {s t : Store} {rs : Array Nat} (hle : s.Le t) (hr : ∀ r ∈ rs, r < s.size) (L : Nat) :
    ManyArgs t rs L = ManyArgs s rs L := by
  unfold ManyArgs; congr 1
  exact List.map_congr_left fun r h => by rw [hle.tm r (hr r (Array.mem_toList_iff.1 h))]

/-- `j` is `i` with the closed ids `rs` substituted for local variables `k, k + 1, …`, in store `s`. -/
def IMR (rs : Array Nat) (s : Store) (i k j : Nat) : Prop :=
  j < s.size ∧ (∀ L, s.tm j L k = instSeq (s.tm i L (k + rs.size)) (ManyArgs s rs L) k) ∧
    s.rng j ≤ max k (s.rng i - rs.size) ∧ (∀ l, s.lvl i ≤ l → (∀ r ∈ rs, s.lvl r ≤ l) → s.lvl j ≤ l) ∧
    FvFrom s j (i :: rs.toList)

theorem IMR.mono {rs : Array Nat} {s t : Store} {i k j : Nat} (hs : s.Inv) (h : IMR rs s i k j) (hle : s.Le t)
    (hi : i < s.size) (hr : ∀ r ∈ rs, r < s.size) : IMR rs t i k j := by
  obtain ⟨hj, he, hrg, hl, hf⟩ := h
  refine ⟨Nat.lt_of_lt_of_le hj hle.size, fun L => by rw [hle.tm _ hj, hle.tm _ hi, ManyArgs.le hle hr, he L],
    by rw [hle.rng _ hj, hle.rng _ hi]; exact hrg, fun l h1 h2 => ?_, hf.le hs hle hj ?_⟩
  · rw [hle.lvl _ hj]
    exact hl l (by rw [← hle.lvl _ hi]; exact h1) fun r hm => by rw [← hle.lvl _ (hr r hm)]; exact h2 r hm
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hi
    · exact hr e (Array.mem_toList_iff.1 he)

theorem ManyArgs_length (s : Store) (rs : Array Nat) (L : Nat) : (ManyArgs s rs L).length = rs.size := by
  simp [ManyArgs]

theorem instSeq_skip {s : Store} (hs : s.Inv) {i k : Nat} (hr : s.rng i ≤ k) (L : Nat) :
    ∀ as : List VExpr, instSeq (s.tm i L (k + as.length)) as k = s.tm i L k
  | [] => rfl
  | a :: as => by
    show instSeq ((s.tm i L (k + (as.length + 1))).inst a (k + as.length)) as k = _
    rw [← Nat.add_assoc, tm_inst_skip hs (by omega) L a]
    exact instSeq_skip hs hr L as

theorem iMR_node {rs : Array Nat} {s t : Store} {i k j c d c' d' : Nat} {y : Node}
    (ht : t.Inv) (hle : s.Le t) (hi : i < s.size)
    (hy : t.nodes[j]? = some y) (hj : j < t.size)
    (hc : IMR rs t c k c') (hd : IMR rs t d (k + 1) d' ∨ IMR rs t d k d')
    (hden : ∀ L, t.tm j L k = instSeq (t.tm i L (k + rs.size)) (ManyArgs t rs L) k)
    (hlv : y.level t.lv = max (t.lvl c') (t.lvl d')) (hlvi : max (t.lvl c) (t.lvl d) ≤ t.lvl i)
    (hrg : y.range t.r ≤ max k (s.rng i - rs.size))
    (hreach : ∀ {i' l A}, Reach t j i' → t.nodes[i']? = some (.fvar l A) → Reach t c' i' ∨ Reach t d' i')
    (hsub : ∀ {i'}, Reach t c i' ∨ Reach t d i' → Reach t i i') :
    IMR rs t i k j := by
  refine ⟨hj, hden, by rw [ht.r_eq j y hy, hle.rng _ hi]; exact hrg, fun l h1 h2 => ?_, fun hr hn => ?_⟩
  · have hcl := hc.2.2.2.1 l (by omega) h2
    have hdl : t.lvl d' ≤ l := by rcases hd with h | h <;> exact h.2.2.2.1 l (by omega) h2
    rw [ht.lv_eq j y hy, hlv]; omega
  have lift : ∀ {e e'}, FvFrom t e' (e :: rs.toList) → (∀ {i'}, Reach t e i' → Reach t i i') →
      FvFrom t e' (i :: rs.toList) := by
    intro e e' hf hsb i' l A hr hn
    obtain ⟨e'', he, j', hj', hjn⟩ := hf hr hn
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨i, List.mem_cons_self .., j', hsb hj', hjn⟩
    · exact ⟨e'', List.mem_cons_of_mem _ he, j', hj', hjn⟩
  rcases hreach hr hn with h | h
  · exact lift hc.2.2.2.2 (fun h' => hsub (.inl h')) h hn
  · have hf : FvFrom t d' (d :: rs.toList) := by rcases hd with h | h <;> exact h.2.2.2.2
    exact lift hf (fun h' => hsub (.inr h')) h hn

def InstManyMemoOK (rs : Array Nat) (s : Store) (m : Std.HashMap UInt64 Nat) : Prop :=
  ∀ i k j, i < 4294967296 → k < 4294967296 → m[pack2 i k]? = some j → i < s.size ∧ IMR rs s i k j

theorem InstManyMemoOK.mono {rs : Array Nat} {s t : Store} {m} (hs : s.Inv) (h : InstManyMemoOK rs s m)
    (hle : s.Le t) (hr : ∀ r ∈ rs, r < s.size) : InstManyMemoOK rs t m := by
  intro i k j hib hkb hj
  obtain ⟨hi, he⟩ := h i k j hib hkb hj
  exact ⟨Nat.lt_of_lt_of_le hi hle.size, he.mono hs hle hi hr⟩

theorem InstManyMemoOK.insert {rs : Array Nat} {s : Store} {m} {i k j : Nat} (h : InstManyMemoOK rs s m)
    (hib : i < 4294967296) (hkb : k < 4294967296) (hi : i < s.size) (he : IMR rs s i k j) :
    InstManyMemoOK rs s (m.insert (pack2 i k) j) := by
  intro i' k' j' hib' hkb' hj'
  rw [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i heq
    simp only [beq_iff_eq] at heq
    obtain ⟨rfl, rfl⟩ := pack2_inj hib hkb hib' hkb' heq
    cases hj'; exact ⟨hi, he⟩
  · exact h i' k' j' hib' hkb' hj'

/-- What `instManyGo rs i k` gives from `st`. -/
def IMQ (rs : Array Nat) (i k : Nat) (st : MS) (j : Nat) (st' : MS) : Prop :=
  st'.1.Inv ∧ st.1.Le st'.1 ∧ InstManyMemoOK rs st'.1 st'.2.1 ∧ st'.2.2 = st.2.2 ∧ IMR rs st'.1 i k j

theorem instManyGo_spec (rs : Array Nat) : ∀ i k (st : MS), st.1.Inv → InstManyMemoOK rs st.1 st.2.1 →
    (∀ r ∈ rs, r < st.1.size) → i < st.1.size → Spec (instManyGo rs i k) st (IMQ rs i k st) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro k st hs hm hr hi
  rw [instManyGo]
  simp only [bind, pure, modify, modifyGet, MonadStateOf.modifyGet]
  apply spec_bind; apply spec_rd
  have hmem : ∀ {r}, r ∈ rs → r ∈ i :: rs.toList := fun h => List.mem_cons_of_mem _ (Array.mem_toList_iff.2 h)
  split
  · rename_i hl
    refine spec_pure ⟨hs, .refl _, hm, rfl, hi, fun L => ?_, by omega, fun l h1 _ => h1,
      FvFrom.self (List.mem_cons_self ..)⟩
    have h := instSeq_skip hs hl L (ManyArgs st.1 rs L)
    rw [ManyArgs_length] at h
    exact h.symm
  rename_i hl
  apply spec_bind; apply spec_rd
  have fin : ∀ (j : Nat) (st₂ : MS), IMQ rs i k st j st₂ →
      Spec (if (lt32 i && lt32 k) = true then
          EStateM.bind (EStateM.modifyGet fun s => (PUnit.unit, s.fst, s.2.fst.insert (pack2 i k) j, s.2.snd))
            fun _ => EStateM.pure j
        else EStateM.pure j) st₂ (IMQ rs i k st) := by
    intro j st₂ ⟨h1, h2, h3, h4, h5⟩
    split
    · rename_i hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, lt32_iff] at hu
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      exact ⟨h1, h2, h3.insert hu.1 hu.2 (Nat.lt_of_lt_of_le hi h2.size) h5, h4, h5⟩
    · exact spec_pure ⟨h1, h2, h3, h4, h5⟩
  have chk : ∀ (cont : OpM Nat), Spec cont st (IMQ rs i k st) →
      Spec (if (lt32 i && lt32 k) = true then
        EStateM.bind (rd fun x => x.snd.fst[pack2 i k]?) fun o => match o with
          | some j => EStateM.pure j | _ => cont
        else cont) st (IMQ rs i k st) := by
    intro cont hc
    split
    · rename_i hu
      simp only [Bool.and_eq_true, decide_eq_true_eq, lt32_iff] at hu
      apply spec_bind; apply spec_rd
      split
      · rename_i j hj
        obtain ⟨-, hr'⟩ := hm i k j hu.1 hu.2 hj
        exact spec_pure ⟨hs, .refl _, hm, rfl, hr'⟩
      · exact hc
    · exact hc
  have hleaf : ∀ {x : Node}, st.1.nodes[i]? = some x → x.range st.1.r = 0 → False := by
    intro x hx h0; have := hs.r_eq i x hx; omega
  split
  · rename_i b hx
    have hrx := hs.r_eq i _ hx; simp only [Node.range] at hrx
    split
    · exfalso; omega
    rename_i hbk
    split
    · rename_i hbr
      have hrin : rs[b - k] ∈ rs := Array.getElem_mem hbr
      have hrk : rs[b - k] < st.1.size := hr _ hrin
      apply spec_bind; apply spec_rd
      split
      · rename_i h0
        refine spec_pure ⟨hs, .refl _, hm, rfl, hrk, fun L => ?_, by omega, fun l _ h2 => h2 _ hrin,
          FvFrom.self (hmem hrin)⟩
        rw [tm_node hs hx]
        show _ = instSeq (.bvar b) _ k
        rw [instSeq_bvar, if_neg hbk, dif_pos (by rw [ManyArgs_length]; exact hbr)]
        simp only [ManyArgs, List.reverse_reverse, List.getElem_map, Array.getElem_toList]
        exact tm_lift0 hs h0 L k
      · exact spec_throw
    · rename_i hbr
      refine spec_mkMn hs trivial fun t j ht hle hj he hn =>
        ⟨ht, hle, hm.mono hs hle hr, rfl, hj, fun L => ?_, ?_, fun l _ _ => ?_, ?_⟩
      · rw [he, hle.tm _ hi, tm_node hs hx, ManyArgs.le hle hr]
        show VExpr.bvar (b - rs.size) = instSeq (.bvar b) _ k
        rw [instSeq_bvar, if_neg hbk, dif_neg (by rw [ManyArgs_length]; exact hbr), ManyArgs_length]
      · rw [ht.r_eq j _ hn, hle.rng _ hi]; simp only [Node.normLv, Node.range]; omega
      · rw [ht.lv_eq j _ hn]; simp only [Node.normLv, Node.level]; omega
      · intro i' l' A' hr' hn'
        cases hr' with
        | refl => rw [hn] at hn'; cases hn'
        | appF h _ | appA h _ | lamA h _ | lamB h _ | piA h _ | piB h _ | ann h _ => rw [hn] at h; cases h
  · rename_i u hx; exact (hleaf hx rfl).elim
  · rename_i c us hx; exact (hleaf hx rfl).elim
  · rename_i l A hx; exact (hleaf hx rfl).elim
  · rename_i n hx; exact (hleaf hx rfl).elim
  · rename_i f x hx
    split
    · rename_i hfx
      apply chk
      apply spec_bind
      refine spec_mono (ih f hfx.1 k st hs hm hr (by omega)) fun f' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      have ha1 : ∀ r ∈ rs, r < st₁.1.size := fun r h => Nat.lt_of_lt_of_le (hr r h) l1.size
      refine spec_mono (ih x hfx.2 k st₁ s1 m1 ha1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun x' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have ha2 : ∀ r ∈ rs, r < st₂.1.size := fun r h => Nat.lt_of_lt_of_le (ha1 r h) l2.size
      have hf1 : f < st.1.size := by omega
      have hx1 : x < st.1.size := by omega
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le hf1 l1.size) ha1
      refine spec_mkMn s2 ⟨r1'.1, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle ha2, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hf1 l1.size) l2.size) ha2
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx1 l1.size) l2.size) ha2
      have hxt : t.nodes[i]? = some (.app f x) := by rw [hlt.nodes _ hi]; exact hx
      refine iMR_node ht hlt hi hn hj ra (.inr rb) ?_ rfl ?_ ?_ ?_ ?_
      · intro L
        rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote, instSeq_app, instSeq_lam, instSeq_forallE]
        rw [show tmOf st₂.1.v f' = st₂.1.tm f' from rfl, show tmOf st₂.1.v x' = st₂.1.tm x' from rfl,
          show tmOf t.v f = t.tm f from rfl, show tmOf t.v x = t.tm x from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1 L, rb.2.1 L]
      · have h0 := hs.lv_eq i _ hx; simp only [Node.level] at h0
        rw [hlt.lvl _ hi, hlt.lvl _ hf1, hlt.lvl _ hx1]; simp only [lvl] at h0 ⊢; omega
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.1; have h2 := rb.2.2.1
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
      refine spec_mono (ih A hAb.1 k st hs hm hr (by omega)) fun A' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      have ha1 : ∀ r ∈ rs, r < st₁.1.size := fun r h => Nat.lt_of_lt_of_le (hr r h) l1.size
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 m1 ha1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun b' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have ha2 : ∀ r ∈ rs, r < st₂.1.size := fun r h => Nat.lt_of_lt_of_le (ha1 r h) l2.size
      have hA1 : A < st.1.size := by omega
      have hb1 : b < st.1.size := by omega
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le hA1 l1.size) ha1
      refine spec_mkMn s2 ⟨r1'.1, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle ha2, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hA1 l1.size) l2.size) ha2
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb1 l1.size) l2.size) ha2
      have hxt : t.nodes[i]? = some (.lam A b) := by rw [hlt.nodes _ hi]; exact hx
      refine iMR_node ht hlt hi hn hj ra (.inl rb) ?_ rfl ?_ ?_ ?_ ?_
      · intro L
        rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote, instSeq_app, instSeq_lam, instSeq_forallE]
        rw [show tmOf st₂.1.v A' = st₂.1.tm A' from rfl, show tmOf st₂.1.v b' = st₂.1.tm b' from rfl,
          show tmOf t.v A = t.tm A from rfl, show tmOf t.v b = t.tm b from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1 L, rb.2.1 L, Nat.add_right_comm k 1 rs.size]
      · have h0 := hs.lv_eq i _ hx; simp only [Node.level] at h0
        rw [hlt.lvl _ hi, hlt.lvl _ hA1, hlt.lvl _ hb1]; simp only [lvl] at h0 ⊢; omega
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.1; have h2 := rb.2.2.1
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
      refine spec_mono (ih A hAb.1 k st hs hm hr (by omega)) fun A' st₁ ⟨s1, l1, m1, e1, r1⟩ => ?_
      apply spec_bind
      have ha1 : ∀ r ∈ rs, r < st₁.1.size := fun r h => Nat.lt_of_lt_of_le (hr r h) l1.size
      refine spec_mono (ih b hAb.2 (k + 1) st₁ s1 m1 ha1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun b' st₂ ⟨s2, l2, m2, e2, r2⟩ => ?_
      apply spec_bind
      have ha2 : ∀ r ∈ rs, r < st₂.1.size := fun r h => Nat.lt_of_lt_of_le (ha1 r h) l2.size
      have hA1 : A < st.1.size := by omega
      have hb1 : b < st.1.size := by omega
      have r1' := r1.mono s1 l2 (Nat.lt_of_lt_of_le hA1 l1.size) ha1
      refine spec_mkMn s2 ⟨r1'.1, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono s2 hle ha2, e2.trans e1, ?_⟩
      have hlt : st.1.Le t := (l1.trans l2).trans hle
      have ra := r1'.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hA1 l1.size) l2.size) ha2
      have rb := r2.mono s2 hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hb1 l1.size) l2.size) ha2
      have hxt : t.nodes[i]? = some (.pi A b) := by rw [hlt.nodes _ hi]; exact hx
      refine iMR_node ht hlt hi hn hj ra (.inl rb) ?_ rfl ?_ ?_ ?_ ?_
      · intro L
        rw [he, tm_node ht hxt]
        simp only [Node.normLv, Node.denote, instSeq_app, instSeq_lam, instSeq_forallE]
        rw [show tmOf st₂.1.v A' = st₂.1.tm A' from rfl, show tmOf st₂.1.v b' = st₂.1.tm b' from rfl,
          show tmOf t.v A = t.tm A from rfl, show tmOf t.v b = t.tm b from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1 L, rb.2.1 L, Nat.add_right_comm k 1 rs.size]
      · have h0 := hs.lv_eq i _ hx; simp only [Node.level] at h0
        rw [hlt.lvl _ hi, hlt.lvl _ hA1, hlt.lvl _ hb1]; simp only [lvl] at h0 ⊢; omega
      · have h0 := hs.r_eq i _ hx
        have h1 := ra.2.2.1; have h2 := rb.2.2.1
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

/-- `j` is `i` with level parameters `ls`, in store `s`; `i` reaches no context variable. -/
def LLR (ls : List VLevel) (s : Store) (i j : Nat) : Prop :=
  j < s.size ∧ (∀ L k, s.tm j L k = normLvE ((s.tm i L k).instL ls)) ∧ s.rng j ≤ s.rng i ∧ s.lvl i = 0 ∧
    s.lvl j = 0

theorem LLR.mono {ls : List VLevel} {s t : Store} {i j : Nat} (h : LLR ls s i j) (hle : s.Le t) (hi : i < s.size) :
    LLR ls t i j := by
  obtain ⟨hj, he, hr, hl, hl'⟩ := h
  exact ⟨Nat.lt_of_lt_of_le hj hle.size, by intro L k; rw [hle.tm _ hj, hle.tm _ hi, he],
    by rw [hle.rng _ hj, hle.rng _ hi]; exact hr, by rw [hle.lvl _ hi]; exact hl, by rw [hle.lvl _ hj]; exact hl'⟩

/-- The instL memo's entries hold in store `s` (keys `i.toUInt64`). -/
def InstLMemoOK (ls : List VLevel) (s : Store) (m : Std.HashMap UInt64 Nat) : Prop :=
  ∀ i j, i < 4294967296 → m[i.toUInt64]? = some j → i < s.size ∧ LLR ls s i j

theorem InstLMemoOK.mono {ls} {s t : Store} {m} (h : InstLMemoOK ls s m) (hle : s.Le t) : InstLMemoOK ls t m := by
  intro i j hib hj
  obtain ⟨hi, he⟩ := h i j hib hj
  exact ⟨Nat.lt_of_lt_of_le hi hle.size, he.mono hle hi⟩

theorem InstLMemoOK.insert {ls} {s : Store} {m} {i j : Nat} (h : InstLMemoOK ls s m) (hib : i < 4294967296)
    (hi : i < s.size) (he : LLR ls s i j) : InstLMemoOK ls s (m.insert i.toUInt64 j) := by
  intro i' j' hib' hj'
  rw [Std.HashMap.getElem?_insert] at hj'
  split at hj'
  · rename_i heq
    simp only [beq_iff_eq] at heq
    have r := toUInt64_inj hib hib' heq; subst r
    cases hj'; exact ⟨hi, he⟩
  · exact h i' j' hib' hj'

/-- What `instLGo ls i` gives from `st`. -/
def LLQ (ls : List VLevel) (i : Nat) (st : MS) (j : Nat) (st' : MS) : Prop :=
  st'.1.Inv ∧ st.1.Le st'.1 ∧ InstLMemoOK ls st'.1 st'.2.1 ∧ LLR ls st'.1 i j

theorem instLGo_spec (ls : List VLevel) : ∀ i (st : MS), st.1.Inv → InstLMemoOK ls st.1 st.2.1 →
    i < st.1.size → Spec (instLGo ls i) st (LLQ ls i st) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro st hs hm hi
  rw [instLGo]
  simp only [bind, pure, modify, modifyGet, MonadStateOf.modifyGet]
  apply spec_bind; apply spec_rd
  have fin : ∀ (j : Nat) (st₂ : MS), LLQ ls i st j st₂ →
      Spec (if lt32 i = true then
          EStateM.bind (EStateM.modifyGet fun s => (PUnit.unit, s.fst, s.2.fst.insert i.toUInt64 j, s.2.snd))
            fun _ => EStateM.pure j
        else EStateM.pure j) st₂ (LLQ ls i st) := by
    intro j st₂ ⟨h1, h2, h3, h4⟩
    split
    · rename_i hu
      apply spec_bind; apply spec_modifyGet; apply spec_pure
      exact ⟨h1, h2, h3.insert ((lt32_iff i).1 hu) (Nat.lt_of_lt_of_le hi h2.size) h4, h4⟩
    · exact spec_pure ⟨h1, h2, h3, h4⟩
  have chk : ∀ (cont : OpM Nat), Spec cont st (LLQ ls i st) →
      Spec (if lt32 i = true then
        EStateM.bind (rd fun x => x.snd.fst[i.toUInt64]?) fun o => match o with
          | some j => EStateM.pure j | _ => cont
        else cont) st (LLQ ls i st) := by
    intro cont hc
    split
    · rename_i hu
      apply spec_bind; apply spec_rd
      split
      · rename_i j hj
        obtain ⟨-, hr⟩ := hm i j ((lt32_iff i).1 hu) hj
        exact spec_pure ⟨hs, .refl _, hm, hr⟩
      · exact hc
    · exact hc
  split
  · rename_i b hb
    exact spec_pure ⟨hs, .refl _, hm, hi, fun L k => by rw [tm_node hs hb]; rfl, Nat.le_refl _,
      (hs.lv_eq i _ hb).trans rfl, (hs.lv_eq i _ hb).trans rfl⟩
  · rename_i m hb
    exact spec_pure ⟨hs, .refl _, hm, hi, fun L k => by
        rw [tm_node hs hb]; exact (congrArg normLvE (Soulgem.SpecK.natB_instL m ls) |>.trans (normLvE_natB m)).symm,
      Nat.le_refl _, (hs.lv_eq i _ hb).trans rfl, (hs.lv_eq i _ hb).trans rfl⟩
  · exact spec_throw
  · rename_i u hb
    refine spec_mkMn hs trivial fun t j ht hle hj he hn => ⟨ht, hle, hm.mono hle, hj, fun L k => ?_, ?_, ?_, ?_⟩
    · rw [he, hle.tm _ hi, tm_node hs hb]; rfl
    · rw [ht.r_eq j _ hn]; exact Nat.zero_le _
    · exact (hle.lvl _ hi).trans ((hs.lv_eq i _ hb).trans rfl)
    · exact (ht.lv_eq j _ hn).trans rfl
  · rename_i c us hb
    apply chk
    apply spec_bind
    refine spec_mkMn hs trivial fun t j ht hle hj he hn => fin _ _ ⟨ht, hle, hm.mono hle, hj, fun L k => ?_, ?_, ?_, ?_⟩
    · rw [he, hle.tm _ hi, tm_node hs hb]
      simp [Node.normLv, Node.denote, VExpr.instL, normLvE]
    · rw [ht.r_eq j _ hn]; exact Nat.zero_le _
    · exact (hle.lvl _ hi).trans ((hs.lv_eq i _ hb).trans rfl)
    · exact (ht.lv_eq j _ hn).trans rfl
  iterate 3
    rename_i f x hb
    split
    · rename_i hfx
      apply chk
      apply spec_bind
      refine spec_mono (ih f hfx.1 st hs hm (by omega)) fun f' st₁ ⟨s1, l1, m1, r1⟩ => ?_
      apply spec_bind
      refine spec_mono (ih x hfx.2 st₁ s1 m1 (Nat.lt_of_lt_of_le (by omega) l1.size))
        fun x' st₂ ⟨s2, l2, m2, r2⟩ => ?_
      apply spec_bind
      have hf1 : f < st.1.size := by omega
      have hx1 : x < st.1.size := by omega
      have r1' := r1.mono l2 (Nat.lt_of_lt_of_le hf1 l1.size)
      refine spec_mkMn s2 ⟨r1'.1, r2.1⟩ fun t j ht hle hj he hn => fin _ _
        ⟨ht, (l1.trans l2).trans hle, m2.mono hle, hj, fun L k => ?_, ?_, ?_, ?_⟩
      all_goals
        have hlt : st.1.Le t := (l1.trans l2).trans hle
        have ra := r1'.mono hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hf1 l1.size) l2.size)
        have rb := r2.mono hle (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hx1 l1.size) l2.size)
        have h0 := hs.r_eq i _ hb
        have v0 := hs.lv_eq i _ hb
        have e1 := ra.2.2.1; have e2 := rb.2.2.1
        have z1 := ra.2.2.2.1; have z2 := rb.2.2.2.1
        have w1 := ra.2.2.2.2; have w2 := rb.2.2.2.2
        rw [hlt.rng _ hf1] at e1; rw [hlt.rng _ hx1] at e2
        rw [hlt.lvl _ hf1] at z1; rw [hlt.lvl _ hx1] at z2
      · rw [he, hlt.tm _ hi, tm_node hs hb]
        simp only [Node.normLv, Node.denote]
        rw [show tmOf st₂.1.v f' = st₂.1.tm f' from rfl, show tmOf st₂.1.v x' = st₂.1.tm x' from rfl,
          show tmOf st.1.v f = st.1.tm f from rfl, show tmOf st.1.v x = st.1.tm x from rfl,
          ← hle.tm _ r1'.1, ← hle.tm _ r2.1, ra.2.1, rb.2.1, hlt.tm _ hf1, hlt.tm _ hx1]
        try rfl
      · rw [ht.r_eq j _ hn, hlt.rng _ hi, h0]
        simp only [Node.normLv, Node.range]
        simp only [rng] at e1 e2 ⊢; omega
      · rw [hlt.lvl _ hi, v0]; simp only [Node.level]; simp only [lvl] at z1 z2 ⊢; omega
      · rw [ht.lv_eq j _ hn]; simp only [Node.normLv, Node.level]; simp only [lvl] at w1 w2 ⊢; omega
    · exact spec_throw
  exact spec_throw

namespace Store

theorem inst_spec {s t : Store} {i a k j : Nat} (hs : s.Inv) (hi : i < s.size) (ha : a < s.size)
    (h : s.inst i a k = (some j, t)) : t.Inv ∧ s.Le t ∧ IR a t i k j := by
  unfold Store.inst Store.runOp EStateM.run at h
  cases hr : instGo a i k (s, {}, {}) with
  | ok j' st' =>
    obtain ⟨s', m', l'⟩ := st'
    rw [hr] at h; cases h
    obtain ⟨h1, h2, -, -, h5⟩ := instGo_spec a i k (s, {}, {}) hs (fun _ _ _ _ _ he => by simp at he) ha hi _ _ hr
    exact ⟨h1, h2, h5⟩
  | error e st' => rw [hr] at h; cases h

theorem instManyAt_spec {s t : Store} {i j k : Nat} {rs : Array Nat} (hs : s.Inv) (hi : i < s.size)
    (hr : ∀ r ∈ rs, r < s.size) (h : s.instManyAt i rs k = (some j, t)) : t.Inv ∧ s.Le t ∧ IMR rs t i k j := by
  unfold Store.instManyAt Store.runOp EStateM.run at h
  cases hres : instManyGo rs i k (s, {}, {}) with
  | ok j' st' =>
    obtain ⟨s', m', l'⟩ := st'
    rw [hres] at h; cases h
    obtain ⟨h1, h2, -, -, h5⟩ := instManyGo_spec rs i k (s, {}, {}) hs (fun _ _ _ _ _ he => by simp at he)
      hr hi _ _ hres
    exact ⟨h1, h2, h5⟩
  | error e st' => rw [hres] at h; cases h

theorem instMany_spec {s t : Store} {i j : Nat} {rs : Array Nat} (hs : s.Inv) (hi : i < s.size)
    (hr : ∀ r ∈ rs, r < s.size) (h : s.instMany i rs = (some j, t)) : t.Inv ∧ s.Le t ∧ IMR rs t i 0 j :=
  instManyAt_spec hs hi hr h

theorem instL_spec {s t : Store} {ls : List VLevel} {i j : Nat} (hs : s.Inv) (hi : i < s.size)
    (h : s.instL ls i = (some j, t)) : t.Inv ∧ s.Le t ∧ (ls.isEmpty ∧ t = s ∧ j = i ∨ LLR ls t i j) := by
  unfold Store.instL at h
  split at h
  · rename_i hn; cases h; exact ⟨hs, .refl _, .inl ⟨hn, rfl, rfl⟩⟩
  · unfold Store.runOp EStateM.run at h
    cases hr : instLGo ls i (s, {}, {}) with
    | ok j' st' =>
      obtain ⟨s', m', l'⟩ := st'
      rw [hr] at h; cases h
      obtain ⟨h1, h2, -, h5⟩ := instLGo_spec ls i (s, {}, {}) hs (fun _ _ _ he => by simp at he) hi _ _ hr
      exact ⟨h1, h2, .inr h5⟩
    | error e st' => rw [hr] at h; cases h

theorem intern_full {s : Store} (hs : s.Inv) (x : Node) (hx : x.Below s.size) :
    (s.intern x).1.Inv ∧ s.Le (s.intern x).1 ∧ (s.intern x).2 < (s.intern x).1.size ∧
      (∀ L k, (s.intern x).1.tm (s.intern x).2 L k = x.normLv.denote s.v L k) ∧
      (s.intern x).1.lvl (s.intern x).2 = x.normLv.level (s.intern x).1.lv ∧
      (s.intern x).1.rng (s.intern x).2 = x.normLv.range (s.intern x).1.r := by
  obtain ⟨h1, h2, h3, h4⟩ := intern_spec hs hx
  have hn := intern_node (s := s) x
  exact ⟨h1, h2, h3, fun L k => by rw [h4], h1.lv_eq _ _ hn, h1.r_eq _ _ hn⟩

theorem ofV_spec {s : Store} (hs : s.Inv) (e : VExpr) :
    (s.ofV e).1.Inv ∧ s.Le (s.ofV e).1 ∧ (s.ofV e).2 < (s.ofV e).1.size ∧
      (∀ L k, (s.ofV e).1.tm (s.ofV e).2 L k = normLvE e) ∧ (s.ofV e).1.lvl (s.ofV e).2 = 0 ∧
      ∀ n, e.ClosedN n → (s.ofV e).1.rng (s.ofV e).2 ≤ n := by
  induction e generalizing s with
  | bvar i =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := intern_full hs (.bvar i) trivial
    exact ⟨h1, h2, h3, h4, h5, fun n hc => Nat.le_trans (Nat.le_of_eq h6) hc⟩
  | sort u =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := intern_full hs (.sort u) trivial
    exact ⟨h1, h2, h3, h4, h5, fun n _ => Nat.le_trans (Nat.le_of_eq h6) (Nat.zero_le n)⟩
  | const c us =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := intern_full hs (.const c us) trivial
    exact ⟨h1, h2, h3, h4, h5, fun n _ => Nat.le_trans (Nat.le_of_eq h6) (Nat.zero_le n)⟩
  | app f a ihf iha =>
    obtain ⟨s1, l1, f1, t1, v1, r1⟩ := ihf hs
    obtain ⟨s2, l2, a2, t2, v2, r2⟩ := iha s1
    have hf2 : (s.ofV f).2 < ((s.ofV f).1.ofV a).1.size := Nat.lt_of_lt_of_le f1 l2.size
    obtain ⟨s3, l3, j3, t3, v3, r3⟩ := intern_full s2 (.app (s.ofV f).2 ((s.ofV f).1.ofV a).2) ⟨hf2, a2⟩
    refine ⟨s3, (l1.trans l2).trans l3, j3, fun L k => (t3 L k).trans ?_, v3.trans ?_,
      fun n hc => Nat.le_trans (Nat.le_of_eq r3) ?_⟩
    · exact congr (congrArg VExpr.app ((congrFun (congrFun (l2.tm _ f1) L) k).trans (t1 L k))) (t2 L k)
    · show max (Store.lvl _ (s.ofV f).2) (Store.lvl _ ((s.ofV f).1.ofV a).2) = 0
      rw [l3.lvl _ hf2, l3.lvl _ a2, l2.lvl _ f1]; omega
    · show max (Store.rng _ (s.ofV f).2) (Store.rng _ ((s.ofV f).1.ofV a).2) ≤ n
      rw [l3.rng _ hf2, l3.rng _ a2, l2.rng _ f1]
      have := r1 n hc.1; have := r2 n hc.2; omega
  | lam f a ihf iha =>
    obtain ⟨s1, l1, f1, t1, v1, r1⟩ := ihf hs
    obtain ⟨s2, l2, a2, t2, v2, r2⟩ := iha s1
    have hf2 : (s.ofV f).2 < ((s.ofV f).1.ofV a).1.size := Nat.lt_of_lt_of_le f1 l2.size
    obtain ⟨s3, l3, j3, t3, v3, r3⟩ := intern_full s2 (.lam (s.ofV f).2 ((s.ofV f).1.ofV a).2) ⟨hf2, a2⟩
    refine ⟨s3, (l1.trans l2).trans l3, j3, fun L k => (t3 L k).trans ?_, v3.trans ?_,
      fun n hc => Nat.le_trans (Nat.le_of_eq r3) ?_⟩
    · exact congr (congrArg VExpr.lam ((congrFun (congrFun (l2.tm _ f1) L) k).trans (t1 L k))) (t2 L (k + 1))
    · show max (Store.lvl _ (s.ofV f).2) (Store.lvl _ ((s.ofV f).1.ofV a).2) = 0
      rw [l3.lvl _ hf2, l3.lvl _ a2, l2.lvl _ f1]; omega
    · show max (Store.rng _ (s.ofV f).2) (Store.rng _ ((s.ofV f).1.ofV a).2 - 1) ≤ n
      rw [l3.rng _ hf2, l3.rng _ a2, l2.rng _ f1]
      have := r1 n hc.1; have := r2 (n + 1) hc.2; omega
  | forallE f a ihf iha =>
    obtain ⟨s1, l1, f1, t1, v1, r1⟩ := ihf hs
    obtain ⟨s2, l2, a2, t2, v2, r2⟩ := iha s1
    have hf2 : (s.ofV f).2 < ((s.ofV f).1.ofV a).1.size := Nat.lt_of_lt_of_le f1 l2.size
    obtain ⟨s3, l3, j3, t3, v3, r3⟩ := intern_full s2 (.pi (s.ofV f).2 ((s.ofV f).1.ofV a).2) ⟨hf2, a2⟩
    refine ⟨s3, (l1.trans l2).trans l3, j3, fun L k => (t3 L k).trans ?_, v3.trans ?_,
      fun n hc => Nat.le_trans (Nat.le_of_eq r3) ?_⟩
    · exact congr (congrArg VExpr.forallE ((congrFun (congrFun (l2.tm _ f1) L) k).trans (t1 L k))) (t2 L (k + 1))
    · show max (Store.lvl _ (s.ofV f).2) (Store.lvl _ ((s.ofV f).1.ofV a).2) = 0
      rw [l3.lvl _ hf2, l3.lvl _ a2, l2.lvl _ f1]; omega
    · show max (Store.rng _ (s.ofV f).2) (Store.rng _ ((s.ofV f).1.ofV a).2 - 1) ≤ n
      rw [l3.rng _ hf2, l3.rng _ a2, l2.rng _ f1]
      have := r1 n hc.1; have := r2 (n + 1) hc.2; omega

end Store

/-- The term `f a₁ … aₙ` for argument ids, read at depth `L` under `k` binders. -/
def Store.tmApps (s : Store) (f : VExpr) (as : List Nat) (L k : Nat) : VExpr :=
  as.foldl (fun e a => .app e (s.tm a L k)) f

theorem Store.tmApps_le {s t : Store} (hle : s.Le t) {f : VExpr} {L k : Nat} :
    ∀ {as : List Nat}, (∀ a ∈ as, a < s.size) → t.tmApps f as L k = s.tmApps f as L k
  | [], _ => rfl
  | a :: as, h => by
    simp only [Store.tmApps, List.foldl_cons]
    rw [hle.tm a (h a (List.mem_cons_self ..))]
    exact Store.tmApps_le hle (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem spine_go_spec {s : Store} (hs : s.Inv) (i0 : Nat) : ∀ (n i : Nat) (acc : List Nat), i < s.size →
    (∀ a ∈ acc, a < s.size ∧ Reach s i0 a ∧ s.rng a ≤ s.rng i0) → Reach s i0 i → s.rng i ≤ s.rng i0 →
    (Store.spine.go s i acc n).1 < s.size ∧
      (∀ a ∈ (Store.spine.go s i acc n).2, a < s.size ∧ Reach s i0 a ∧ s.rng a ≤ s.rng i0) ∧
      Reach s i0 (Store.spine.go s i acc n).1 ∧ s.rng (Store.spine.go s i acc n).1 ≤ s.rng i0 ∧
      ∀ L k, s.tmApps (s.tm (Store.spine.go s i acc n).1 L k) (Store.spine.go s i acc n).2 L k =
        s.tmApps (s.tm i L k) acc L k
  | 0, i, acc, hi, ha, hr, hrg => ⟨hi, ha, hr, hrg, fun _ _ => rfl⟩
  | n + 1, i, acc, hi, ha, hr, hrg => by
    simp only [Store.spine.go]
    split
    · rename_i f a hx
      have hb := (hs.node i _ hx).1
      have hrx := hs.r_eq i _ hx
      simp only [Node.Below] at hb; simp only [Node.range] at hrx
      obtain ⟨h1, h2, h3, h4, h5⟩ := spine_go_spec hs i0 n f (a :: acc) (by omega)
        (fun b hb' => by
          rcases List.mem_cons.1 hb' with rfl | hb'
          · exact ⟨by omega, hr.trans (.appA hx (.refl _)), by simp only [rng] at hrx hrg ⊢; omega⟩
          · exact ha b hb')
        (hr.trans (.appF hx (.refl _))) (by simp only [rng] at hrx hrg ⊢; omega)
      refine ⟨h1, h2, h3, h4, fun L k => (h5 L k).trans ?_⟩
      simp only [Store.tmApps, List.foldl_cons]
      rw [tm_node hs hx]; rfl
    · exact ⟨hi, ha, hr, hrg, fun _ _ => rfl⟩

theorem spine_spec {s : Store} (hs : s.Inv) {i : Nat} (hi : i < s.size) :
    (s.spine i).1 < s.size ∧ (∀ a ∈ (s.spine i).2, a < s.size) ∧
      (∀ L k, s.tmApps (s.tm (s.spine i).1 L k) (s.spine i).2 L k = s.tm i L k) ∧
      Reach s i (s.spine i).1 ∧ (∀ a ∈ (s.spine i).2, Reach s i a) ∧
      s.rng (s.spine i).1 ≤ s.rng i ∧ (∀ a ∈ (s.spine i).2, s.rng a ≤ s.rng i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    spine_go_spec hs i (s.size + 1) i [] hi (fun _ h => nomatch h) (.refl _) (Nat.le_refl _)
  exact ⟨h1, fun a ha => (h2 a ha).1, h5, h3, fun a ha => (h2 a ha).2.1, h4, fun a ha => (h2 a ha).2.2⟩

theorem mkApps_spec {s : Store} {f : Nat} {as : List Nat} (hs : s.Inv) (hf : f < s.size)
    (has : ∀ a ∈ as, a < s.size) :
    (s.mkApps f as).1.Inv ∧ s.Le (s.mkApps f as).1 ∧ (s.mkApps f as).2 < (s.mkApps f as).1.size ∧
      (∀ L k, (s.mkApps f as).1.tm (s.mkApps f as).2 L k = s.tmApps (s.tm f L k) as L k) ∧
      (∀ l, s.lvl f ≤ l → (∀ a ∈ as, s.lvl a ≤ l) → (s.mkApps f as).1.lvl (s.mkApps f as).2 ≤ l) ∧
      (∀ n, s.rng f ≤ n → (∀ a ∈ as, s.rng a ≤ n) → (s.mkApps f as).1.rng (s.mkApps f as).2 ≤ n) ∧
      FvFrom (s.mkApps f as).1 (s.mkApps f as).2 (f :: as) := by
  induction as generalizing s f with
  | nil => exact ⟨hs, .refl _, hf, fun _ _ => rfl, fun _ h _ => h, fun _ h _ => h, FvFrom.self (List.mem_cons_self ..)⟩
  | cons a as ih =>
    have ha0 : a < s.size := has a (List.mem_cons_self ..)
    have has1 : ∀ b ∈ as, b < s.size := fun b hb => has b (List.mem_cons_of_mem _ hb)
    obtain ⟨i1, l1, j1, t1, v1, r1⟩ := intern_full hs (.app f a) ⟨hf, ha0⟩
    have hn := intern_node (s := s) (.app f a)
    have has' : ∀ b ∈ as, b < (s.intern (.app f a)).1.size :=
      fun b hb => Nat.lt_of_lt_of_le (has1 b hb) l1.size
    obtain ⟨i2, l2, j2, t2, v2, r2, fv2⟩ := ih i1 j1 has'
    have hg : FvFrom (s.intern (.app f a)).1 (s.intern (.app f a)).2 (f :: a :: as) := by
      intro i' l' A' hr hn'
      cases hr with
      | refl => rw [hn] at hn'; cases hn'
      | appF h h' => rw [hn] at h; cases h; exact ⟨f, List.mem_cons_self .., _, h', hn'⟩
      | appA h h' =>
        rw [hn] at h; cases h; exact ⟨a, List.mem_cons_of_mem _ (List.mem_cons_self ..), _, h', hn'⟩
      | lamA h _ | lamB h _ | piA h _ | piB h _ | ann h _ => rw [hn] at h; cases h
    have hsrc : ∀ e ∈ f :: a :: as, e < (s.intern (.app f a)).1.size := by
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.lt_of_lt_of_le hf l1.size
      rcases List.mem_cons.1 he with rfl | he
      · exact Nat.lt_of_lt_of_le ha0 l1.size
      · exact has' e he
    refine ⟨i2, l1.trans l2, j2, fun L k => (t2 L k).trans ?_, fun l hl hl' => v2 l ?_ ?_,
      fun n hn1 hn2 => r2 n ?_ ?_, fv2.trans fun y hy => ?_⟩
    · rw [t1, Store.tmApps_le l1 has1]
      simp only [Store.tmApps, List.foldl_cons, Node.normLv, Node.denote]; rfl
    · rw [v1]; show max (Store.lvl _ f) (Store.lvl _ a) ≤ l
      rw [l1.lvl _ hf, l1.lvl _ ha0]; have := hl' a (List.mem_cons_self ..); omega
    · intro b hb; rw [l1.lvl _ (has1 b hb)]; exact hl' b (List.mem_cons_of_mem _ hb)
    · rw [r1]; show max (Store.rng _ f) (Store.rng _ a) ≤ n
      rw [l1.rng _ hf, l1.rng _ ha0]; have := hn2 a (List.mem_cons_self ..); omega
    · intro b hb; rw [l1.rng _ (has1 b hb)]; exact hn2 b (List.mem_cons_of_mem _ hb)
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hg.le i1 l2 j1 hsrc
      · exact FvFrom.self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))

end Sgcheck.U
