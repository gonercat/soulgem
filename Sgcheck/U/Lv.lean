module

public import Sgcheck.U.Store

@[expose] public section

/-! # Context variables as levels: `fvar l A` is context entry `l` from the outside, denoting -/

namespace Sgcheck.U
open Lean Lean4Lean

namespace Store
variable {s : Store}

theorem tm_node (hs : s.Inv) {i : Nat} {x : Node} (hx : s.nodes[i]? = some x) (L k : Nat) :
    s.tm i L k = x.denote s.v L k := by
  rw [(hs.node i x hx).2]

theorem tm_none (hs : s.Inv) {i : Nat} (hi : s.nodes[i]? = none) (L k : Nat) : s.tm i L k = default := by
  have : s.v[i]? = none := TArr.getElem?_eq_none (by
    have := hs.v_size
    rcases Nat.lt_or_ge i s.nodes.size with h | h
    · rw [CArr.getElem?_eq_some h] at hi; cases hi
    · omega)
  simp only [tm, tmOf, this, Option.getD_none]; rfl

theorem tm_weak (hs : s.Inv) (n : Nat) (i : Nat) :
    ∀ L k, s.lvl i ≤ L → s.rng i ≤ k → s.tm i (L + n) k = (s.tm i L k).liftN n k := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro L k hl hr
  cases hx : s.nodes[i]? with
  | none => rw [tm_none hs hx, tm_none hs hx]; rfl
  | some x =>
    have hb := (hs.node i x hx).1
    have hrx := hs.r_eq i x hx
    have hlx := hs.lv_eq i x hx
    rw [tm_node hs hx, tm_node hs hx]
    cases x with
    | bvar j =>
      simp only [Node.range] at hrx
      simp only [Node.denote, VExpr.liftN, liftVar_lt (show j < k by omega)]
    | sort u => rfl
    | const c us => rfl
    | lit m => exact ((Soulgem.SpecK.natB_closed m).liftN_eq (Nat.zero_le _)).symm
    | app a b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [Node.level] at hlx
      simp only [rng, lvl] at hrx hlx hl hr
      simp only [Node.denote, VExpr.liftN]
      rw [show tmOf s.v a = s.tm a from rfl, show tmOf s.v b = s.tm b from rfl,
        ih a hb.1 L k (by simp only [lvl]; omega) (by simp only [rng]; omega),
        ih b hb.2 L k (by simp only [lvl]; omega) (by simp only [rng]; omega)]
    | lam A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [Node.level] at hlx
      simp only [rng, lvl] at hrx hlx hl hr
      simp only [Node.denote, VExpr.liftN]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 L k (by simp only [lvl]; omega) (by simp only [rng]; omega),
        ih b hb.2 L (k + 1) (by simp only [lvl]; omega) (by simp only [rng]; omega)]
    | pi A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [Node.level] at hlx
      simp only [rng, lvl] at hrx hlx hl hr
      simp only [Node.denote, VExpr.liftN]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 L k (by simp only [lvl]; omega) (by simp only [rng]; omega),
        ih b hb.2 L (k + 1) (by simp only [lvl]; omega) (by simp only [rng]; omega)]
    | fvar l A =>
      simp only [Node.level] at hlx; simp only [lvl] at hlx hl
      simp only [Node.denote, VExpr.liftN, liftVar_le (show k ≤ k + (L - 1 - l) by omega)]
      congr 1; omega

theorem tm_shift (hs : s.Inv) (d : Nat) (i : Nat) : ∀ k, s.lvl i ≤ d → s.tm i d (k + 1) = s.tm i (d + 1) k := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro k hl
  cases hx : s.nodes[i]? with
  | none => rw [tm_none hs hx, tm_none hs hx]
  | some x =>
    have hb := (hs.node i x hx).1
    have hlx := hs.lv_eq i x hx
    rw [tm_node hs hx, tm_node hs hx]
    cases x with
    | bvar _ | sort _ | const _ _ | lit _ => rfl
    | app a b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx; simp only [lvl] at hlx hl
      simp only [Node.denote]
      rw [show tmOf s.v a = s.tm a from rfl, show tmOf s.v b = s.tm b from rfl,
        ih a hb.1 k (by simp only [lvl]; omega), ih b hb.2 k (by simp only [lvl]; omega)]
    | lam A b | pi A b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx; simp only [lvl] at hlx hl
      simp only [Node.denote]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 k (by simp only [lvl]; omega), ih b hb.2 (k + 1) (by simp only [lvl]; omega)]
    | fvar l A =>
      simp only [Node.level] at hlx; simp only [lvl] at hlx hl
      simp only [Node.denote]
      congr 1; omega

theorem tm_open (hs : s.Inv) (d : Nat) (i : Nat) :
    ∀ k, s.lvl i ≤ d → s.rng i ≤ k + 1 → (s.tm i (d + 1) (k + 1)).inst (.bvar 0) k = s.tm i d (k + 1) := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro k hl hr
  cases hx : s.nodes[i]? with
  | none => rw [tm_none hs hx, tm_none hs hx]; rfl
  | some x =>
    have hb := (hs.node i x hx).1
    have hrx := hs.r_eq i x hx
    have hlx := hs.lv_eq i x hx
    rw [tm_node hs hx, tm_node hs hx]
    cases x with
    | bvar j =>
      simp only [Node.range] at hrx; simp only [rng] at hrx hr
      simp only [Node.denote, VExpr.inst, VExpr.instVar]
      by_cases hj : j < k
      · simp [hj]
      · have : j = k := by omega
        subst this; simp [VExpr.liftN, liftVar]
    | sort u => rfl
    | const c us => rfl
    | lit m => exact (Soulgem.SpecK.natB_closed m).instN_eq (Nat.zero_le _)
    | app a b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [Node.level] at hlx
      simp only [rng, lvl] at hrx hlx hl hr
      simp only [Node.denote, VExpr.inst]
      rw [show tmOf s.v a = s.tm a from rfl, show tmOf s.v b = s.tm b from rfl,
        ih a hb.1 k (by simp only [lvl]; omega) (by simp only [rng]; omega),
        ih b hb.2 k (by simp only [lvl]; omega) (by simp only [rng]; omega)]
    | lam A b | pi A b =>
      simp only [Node.Below] at hb; simp only [Node.range] at hrx; simp only [Node.level] at hlx
      simp only [rng, lvl] at hrx hlx hl hr
      simp only [Node.denote, VExpr.inst]
      rw [show tmOf s.v A = s.tm A from rfl, show tmOf s.v b = s.tm b from rfl,
        ih A hb.1 k (by simp only [lvl]; omega) (by simp only [rng]; omega),
        ih b hb.2 (k + 1) (by simp only [lvl]; omega) (by simp only [rng]; omega)]
    | fvar l A =>
      simp only [Node.level] at hlx; simp only [lvl] at hlx hl
      have h1 : ¬ (k + 1 + (d + 1 - 1 - l) < k) := by omega
      have h2 : ¬ (k + 1 + (d + 1 - 1 - l) = k) := by omega
      simp only [Node.denote, VExpr.inst, VExpr.instVar, h1, h2, ite_false]
      exact congrArg VExpr.bvar (by omega)

/-- `j` is reachable from `i` through children and annotations. -/
inductive Reach (s : Store) : Nat → Nat → Prop where
  | refl (i : Nat) : Reach s i i
  | appF {i f a j : Nat} : s.nodes[i]? = some (.app f a) → Reach s f j → Reach s i j
  | appA {i f a j : Nat} : s.nodes[i]? = some (.app f a) → Reach s a j → Reach s i j
  | lamA {i A b j : Nat} : s.nodes[i]? = some (.lam A b) → Reach s A j → Reach s i j
  | lamB {i A b j : Nat} : s.nodes[i]? = some (.lam A b) → Reach s b j → Reach s i j
  | piA {i A b j : Nat} : s.nodes[i]? = some (.pi A b) → Reach s A j → Reach s i j
  | piB {i A b j : Nat} : s.nodes[i]? = some (.pi A b) → Reach s b j → Reach s i j
  | ann {i l A j : Nat} : s.nodes[i]? = some (.fvar l A) → Reach s A j → Reach s i j

def Fits (s : Store) (Γ : List VExpr) (e : Nat) : Prop :=
  s.lvl e ≤ Γ.length ∧
    ∀ {i l A : Nat}, Reach s e i → s.nodes[i]? = some (.fvar l A) → Γ[Γ.length - 1 - l]? = some (s.tm A l 0)

/-- Every context variable reachable from `r` is reachable from one of `srcs`. -/
def FvFrom (s : Store) (r : Nat) (srcs : List Nat) : Prop :=
  ∀ {i l A : Nat}, Reach s r i → s.nodes[i]? = some (.fvar l A) →
    ∃ e ∈ srcs, ∃ j, Reach s e j ∧ s.nodes[j]? = some (.fvar l A)

theorem reach_lvl (hs : s.Inv) {e i l A : Nat} (hr : Reach s e i) (hn : s.nodes[i]? = some (.fvar l A)) :
    l < s.lvl e := by
  induction hr with
  | refl => have := hs.lv_eq _ _ hn; simp only [Node.level] at this; omega
  | appF hx _ ih | lamA hx _ ih | piA hx _ ih =>
    have := hs.lv_eq _ _ hx; simp only [Node.level, lvl] at this ih ⊢; have := ih hn; omega
  | appA hx _ ih | lamB hx _ ih | piB hx _ ih =>
    have := hs.lv_eq _ _ hx; simp only [Node.level, lvl] at this ih ⊢; have := ih hn; omega
  | ann hx _ ih => have := hs.lv_eq _ _ hx; simp only [Node.level, lvl] at this ih ⊢; have := ih hn; omega

theorem Fits.drop (hs : s.Inv) {Γ : List VExpr} {e d : Nat} (hf : s.Fits Γ e) (hd : s.lvl e ≤ d)
    (hΓ : d ≤ Γ.length) : s.Fits (Γ.drop (Γ.length - d)) e := by
  refine ⟨by simp; omega, fun hr hn => ?_⟩
  have hl := reach_lvl hs hr hn
  rw [List.getElem?_drop, ← hf.2 hr hn]
  simp only [List.length_drop]
  congr 1; omega

theorem Fits.of_from {Γ : List VExpr} {r : Nat} {srcs : List Nat} (hf : ∀ e ∈ srcs, s.Fits Γ e)
    (hlr : s.lvl r ≤ Γ.length) (ho : FvFrom s r srcs) : s.Fits Γ r := by
  refine ⟨hlr, fun hr hn => ?_⟩
  obtain ⟨e, he, j, hj, hjn⟩ := ho hr hn
  exact (hf e he).2 hj hjn

theorem Fits.open (hs : s.Inv) {Γ : List VExpr} {d b x o A : Nat} (hΓ : Γ.length = d)
    (hb : s.Fits Γ b) (hA : s.Fits Γ A) (hx : s.nodes[x]? = some (.fvar d A)) (hlo : s.lvl o ≤ d + 1)
    (ho : FvFrom s o [b, x]) : s.Fits (s.tm A d 0 :: Γ) o := by
  refine ⟨by simp; omega, fun {i l A'} hr hn => ?_⟩
  obtain ⟨e, he, j, hj, hjn⟩ := ho hr hn
  have side : ∀ {e'}, s.Fits Γ e' → Reach s e' j →
      (s.tm A d 0 :: Γ)[(s.tm A d 0 :: Γ).length - 1 - l]? = some (s.tm A' l 0) := by
    intro e' hf hr'
    have h1 := hf.2 hr' hjn
    have h2 := reach_lvl hs hr' hjn
    have h3 := hf.1
    simp only [List.length_cons]
    rw [show Γ.length + 1 - 1 - l = (Γ.length - 1 - l) + 1 by omega, List.getElem?_cons_succ, h1]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact side hb hj
  · cases hj with
    | refl => rw [hx] at hjn; cases hjn; simp [hΓ]
    | ann hx' hA' => rw [hx] at hx'; cases hx'; exact side hA hA'
    | appF hx' _ | appA hx' _ | lamA hx' _ | lamB hx' _ | piA hx' _ | piB hx' _ => rw [hx] at hx'; cases hx'


theorem Reach.lt (hs : s.Inv) {e i : Nat} (hr : Reach s e i) (he : e < s.size) : i < s.size := by
  induction hr with
  | refl => exact he
  | appF hx _ ih | lamA hx _ ih | piA hx _ ih =>
    exact ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega)
  | appA hx _ ih | lamB hx _ ih | piB hx _ ih =>
    exact ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega)
  | ann hx _ ih => exact ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega)

theorem Reach.of_le (hs : s.Inv) {t : Store} (hle : s.Le t) {e i : Nat} (hr : Reach t e i) (he : e < s.size) :
    Reach s e i := by
  induction hr with
  | refl => exact .refl _
  | appF hx _ ih =>
    rw [hle.nodes _ he] at hx
    exact .appF hx (ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega))
  | appA hx _ ih =>
    rw [hle.nodes _ he] at hx
    exact .appA hx (ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega))
  | lamA hx _ ih =>
    rw [hle.nodes _ he] at hx
    exact .lamA hx (ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega))
  | lamB hx _ ih =>
    rw [hle.nodes _ he] at hx
    exact .lamB hx (ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega))
  | piA hx _ ih =>
    rw [hle.nodes _ he] at hx
    exact .piA hx (ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega))
  | piB hx _ ih =>
    rw [hle.nodes _ he] at hx
    exact .piB hx (ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega))
  | ann hx _ ih =>
    rw [hle.nodes _ he] at hx
    exact .ann hx (ih (by have := (hs.node _ _ hx).1; simp only [Node.Below] at this; omega))

theorem Reach.le (hs : s.Inv) {t : Store} (hle : s.Le t) {e i : Nat} (hr : Reach s e i) (he : e < s.size) :
    Reach t e i := by
  induction hr with
  | refl => exact .refl _
  | appF hx _ ih =>
    have h := (hs.node _ _ hx).1; simp only [Node.Below] at h
    exact .appF (by rw [hle.nodes _ he]; exact hx) (ih (by omega))
  | appA hx _ ih =>
    have h := (hs.node _ _ hx).1; simp only [Node.Below] at h
    exact .appA (by rw [hle.nodes _ he]; exact hx) (ih (by omega))
  | lamA hx _ ih =>
    have h := (hs.node _ _ hx).1; simp only [Node.Below] at h
    exact .lamA (by rw [hle.nodes _ he]; exact hx) (ih (by omega))
  | lamB hx _ ih =>
    have h := (hs.node _ _ hx).1; simp only [Node.Below] at h
    exact .lamB (by rw [hle.nodes _ he]; exact hx) (ih (by omega))
  | piA hx _ ih =>
    have h := (hs.node _ _ hx).1; simp only [Node.Below] at h
    exact .piA (by rw [hle.nodes _ he]; exact hx) (ih (by omega))
  | piB hx _ ih =>
    have h := (hs.node _ _ hx).1; simp only [Node.Below] at h
    exact .piB (by rw [hle.nodes _ he]; exact hx) (ih (by omega))
  | ann hx _ ih =>
    have h := (hs.node _ _ hx).1; simp only [Node.Below] at h
    exact .ann (by rw [hle.nodes _ he]; exact hx) (ih (by omega))

theorem Fits.le_iff (hs : s.Inv) {t : Store} (hle : s.Le t) {Γ : List VExpr} {e : Nat} (he : e < s.size) :
    t.Fits Γ e ↔ s.Fits Γ e := by
  constructor
  · intro ⟨hl, hf⟩
    refine ⟨by rw [← hle.lvl e he]; exact hl, fun hr hn => ?_⟩
    have hi := hr.lt hs he
    have hA : _ := (hs.node _ _ hn).1; simp only [Node.Below] at hA
    rw [← hle.tm _ (by omega)]
    exact hf (hr.le hs hle he) (by rw [hle.nodes _ hi]; exact hn)
  · intro ⟨hl, hf⟩
    refine ⟨by rw [hle.lvl e he]; exact hl, fun hr hn => ?_⟩
    have hr' := hr.of_le hs hle he
    have hi := hr'.lt hs he
    rw [hle.nodes _ hi] at hn
    have hA : _ := (hs.node _ _ hn).1; simp only [Node.Below] at hA
    rw [hle.tm _ (by omega)]
    exact hf hr' hn


theorem lvl_witness (hs : s.Inv) (i : Nat) :
    0 < s.lvl i → ∃ j l A, Reach s i j ∧ s.nodes[j]? = some (.fvar l A) ∧ s.lvl i ≤ l + 1 := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hp
  cases hx : s.nodes[i]? with
  | none =>
    have : s.lv[i]? = none := NArr.getElem?_eq_none (by
      rcases Nat.lt_or_ge i s.nodes.size with h | h
      · rw [CArr.getElem?_eq_some h] at hx; cases hx
      · have := hs.lv_size; omega)
    simp only [lvl, this, Option.getD_none] at hp; omega
  | some x =>
    have hb := (hs.node i x hx).1
    have hlx := hs.lv_eq i x hx
    cases x with
    | bvar _ | sort _ | const _ _ | lit _ => simp only [Node.level] at hlx; omega
    | app a b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx
      rw [show s.lv[a]?.getD 0 = s.lvl a from rfl, show s.lv[b]?.getD 0 = s.lvl b from rfl] at hlx
      by_cases hm : s.lvl b ≤ s.lvl a
      · obtain ⟨j, l, A, hr, hn, hle⟩ := ih a hb.1 (by omega)
        exact ⟨j, l, A, .appF hx hr, hn, by omega⟩
      · obtain ⟨j, l, A, hr, hn, hle⟩ := ih b hb.2 (by omega)
        exact ⟨j, l, A, .appA hx hr, hn, by omega⟩
    | lam a b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx
      rw [show s.lv[a]?.getD 0 = s.lvl a from rfl, show s.lv[b]?.getD 0 = s.lvl b from rfl] at hlx
      by_cases hm : s.lvl b ≤ s.lvl a
      · obtain ⟨j, l, A, hr, hn, hle⟩ := ih a hb.1 (by omega)
        exact ⟨j, l, A, .lamA hx hr, hn, by omega⟩
      · obtain ⟨j, l, A, hr, hn, hle⟩ := ih b hb.2 (by omega)
        exact ⟨j, l, A, .lamB hx hr, hn, by omega⟩
    | pi a b =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx
      rw [show s.lv[a]?.getD 0 = s.lvl a from rfl, show s.lv[b]?.getD 0 = s.lvl b from rfl] at hlx
      by_cases hm : s.lvl b ≤ s.lvl a
      · obtain ⟨j, l, A, hr, hn, hle⟩ := ih a hb.1 (by omega)
        exact ⟨j, l, A, .piA hx hr, hn, by omega⟩
      · obtain ⟨j, l, A, hr, hn, hle⟩ := ih b hb.2 (by omega)
        exact ⟨j, l, A, .piB hx hr, hn, by omega⟩
    | fvar l A =>
      simp only [Node.Below] at hb; simp only [Node.level] at hlx
      rw [show s.lv[A]?.getD 0 = s.lvl A from rfl] at hlx
      by_cases h : s.lvl A ≤ l + 1
      · exact ⟨i, l, A, .refl _, hx, by omega⟩
      · obtain ⟨j, l', A', hr, hn, hle⟩ := ih A hb (by omega)
        exact ⟨j, l', A', .ann hx hr, hn, by omega⟩

theorem lvl_le_of_from (hs : s.Inv) {r e : Nat} (h : FvFrom s r [e]) : s.lvl r ≤ s.lvl e := by
  rcases Nat.eq_zero_or_pos (s.lvl r) with h0 | hp
  · omega
  obtain ⟨j, l, A, hr, hn, hle⟩ := lvl_witness hs r hp
  obtain ⟨e', he', j', hj', hjn⟩ := h hr hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
  subst he'
  have := reach_lvl hs hj' hjn
  omega

theorem Reach.trans {e x i : Nat} (h1 : Reach s e x) (h2 : Reach s x i) : Reach s e i := by
  induction h1 with
  | refl => exact h2
  | appF h _ ih => exact .appF h (ih h2)
  | appA h _ ih => exact .appA h (ih h2)
  | lamA h _ ih => exact .lamA h (ih h2)
  | lamB h _ ih => exact .lamB h (ih h2)
  | piA h _ ih => exact .piA h (ih h2)
  | piB h _ ih => exact .piB h (ih h2)
  | ann h _ ih => exact .ann h (ih h2)

theorem FvFrom.of_reach {e x : Nat} (h : Reach s e x) : FvFrom s x [e] :=
  fun hr hn => ⟨e, List.mem_singleton_self _, _, h.trans hr, hn⟩

theorem FvFrom.self {r : Nat} {srcs : List Nat} (h : r ∈ srcs) : FvFrom s r srcs :=
  fun hr hn => ⟨r, h, _, hr, hn⟩

theorem FvFrom.trans {x : Nat} {ys zs : List Nat} (h : FvFrom s x ys) (h2 : ∀ y ∈ ys, FvFrom s y zs) :
    FvFrom s x zs := by
  intro i l A hr hn
  obtain ⟨y, hy, j, hj, hjn⟩ := h hr hn
  exact h2 y hy hj hjn

theorem FvFrom.le (hs : s.Inv) {t : Store} (hle : s.Le t) {x : Nat} {srcs : List Nat} (hx : x < s.size)
    (hsrc : ∀ e ∈ srcs, e < s.size) (h : FvFrom s x srcs) : FvFrom t x srcs := by
  intro i l A hr hn
  have hr' := hr.of_le hs hle hx
  rw [hle.nodes _ (hr'.lt hs hx)] at hn
  obtain ⟨e, he, j, hj, hjn⟩ := h hr' hn
  exact ⟨e, he, j, hj.le hs hle (hsrc e he), by rw [hle.nodes _ (hj.lt hs (hsrc e he))]; exact hjn⟩

end Store
end Sgcheck.U
