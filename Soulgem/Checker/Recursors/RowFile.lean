module

public import Soulgem.Checker.Gate.Stated
public import Soulgem.Checker.Recursors.RowLaws
public import Soulgem.Checker.Recursors.TypeRows

@[expose] public section

namespace Soulgem.GateR.Red

open R

variable {M : Mem} {w : Nat → Tree} {ds : List Decl} {f : File} {Φ : Table}

def Within (M : Mem) (i j : Nat) : Prop := gdAt M i 1 ≤ j ∧ j < gdAt M i 1 + size M i

def down (M : Mem) : Nat → Nat → Option Nat
  | t, 0 => some t
  | t, n + 1 => if rd M .nd t / 2 ^ 62 = 2 then down M (right (rd M .nd t)) n else none

inductive HeadOf (M : Mem) (s : Nat) : Nat → Prop
  | const {t} : rd M .nd t / 2 ^ 58 = 50 → row (rd M .nd t) = s → HeadOf M s t
  | app {t} : rd M .nd t / 2 ^ 62 = 0 → HeadOf M s (left (rd M .nd t)) → HeadOf M s t

structure Of (M : Mem) (j k np : Nat) : Prop where
  decl : ∃ i < declCount M, gdAt M i 0 = 2 ∧ Within M i j ∧ Within M i k ∧ np = gcAt M (gdAt M i 1) 8
  checked : flag M j 0 = false
  type : gcAt M j 1 = 2
  ctor : gcAt M k 1 = 3
  induct : gcAt M k 3 = gcAt M j 0

structure One (M : Mem) (j k np : Nat) : Prop extends Of M j k np where
  only : ∀ i < declCount M, Within M i j → ∀ k', Within M i k' → gcAt M k' 1 = 3 → gcAt M k' 3 = gcAt M j 0 → k' = k

def LargeSort (M : Mem) (j np : Nat) : Prop :=
  ∃ t, down M (gcAt M j 6) np = some t ∧ rd M .nd t / 2 ^ 58 = 49 ∧ ¬ LevelEq (levelOf M (row (rd M .nd t))) .zero

def Large (M : Mem) (j np : Nat) : Prop := flag M j 2 = true ∨ LargeSort M j np

def IntoData (M : Mem) (j : Nat) : Prop :=
  ∃ i < declCount M, Within M i j ∧ ∃ r, Within M i r ∧ gcAt M r 1 = 4 ∧ rd M .dw (gcAt M r 5) = rd M .dw (gcAt M j 5) + 1

def EtaRow (M : Mem) (j np : Nat) : Prop :=
  flag M j 2 = true ∧ flag M j 5 = true ∧ flag M j 6 = true ∨
    flag M j 2 = false ∧ flag M j 1 = false ∧ gcAt M j 9 = 0 ∧ (LargeSort M j np ∨ IntoData M j)

def KRow (M : Mem) (j np : Nat) : Prop :=
  flag M j 2 = true ∧ flag M j 4 = true ∨
    ∃ t, down M (gcAt M j 6) (np + gcAt M j 9) = some t ∧ rd M .nd t / 2 ^ 58 = 49 ∧ row (rd M .nd t) = 0

structure TypeRow (M : Mem) (j c1 c2 c3 : Nat) : Prop where
  one : ∃ k, One M j k c2 ∧ gcAt M k 0 + 1 = c1 ∧ (c3 / 2 ≠ 0 → c3 / 2 = gcAt M k 12 + 1)
  eta : c3 / 2 ≠ 0 → EtaRow M j c2
  projects : flag M j 2 = true → flag M j 5 = true
  large : c3 % 2 = 1 → Large M j c2

def Shut (M : Mem) (t : Nat) : Prop := rd M .mk t % 2 ^ 31 = 0

structure RecursorRow (M : Mem) (j c0 c1 c2 c3 : Nat) (ru : Nat → Nat → Nat) : Prop where
  kind : gcAt M j 1 = 4
  count : c1 = gcAt M j 8 + gcAt M j 11 + gcAt M j 12
  major : ∃ t, down M (gcAt M j 6) (c1 + gcAt M j 9) = some t ∧ c0 = c1 + gcAt M j 9 + 1 ∧ rd M .nd t / 2 ^ 62 = 2 ∧
    (c3 % 4 = 1 → HeadOf M (c3 / 4) (left (rd M .nd t))) ∧ (c3 % 4 = 2 → c3 / 4 = left (rd M .nd t))
  shut : Shut M (gcAt M j 6)
  rule : ∀ z < gcAt M j 7, ru (c2 + z) 1 = grAt M (gcAt M j 4 + z) 0 ∧ ru (c2 + z) 2 = grAt M (gcAt M j 4 + z) 1 ∧
    ru (c2 + z) 3 = grAt M (gcAt M j 4 + z) 2 + 1 ∧ Shut M (grAt M (gcAt M j 4 + z) 2) ∧
    ∃ k < constCount M, gcAt M k 0 = grAt M (gcAt M j 4 + z) 0 ∧ gcAt M k 9 = z
  eta : c3 % 4 = 1 → 0 < gcAt M j 7 ∧ ∃ s k np, One M s k np ∧ EtaRow M s np ∧ gcAt M s 0 = c3 / 4 ∧
    gcAt M k 0 = grAt M (gcAt M j 4) 0 ∧ gcAt M k 12 = grAt M (gcAt M j 4) 1
  k : c3 % 4 = 2 → 0 < gcAt M j 7 ∧ grAt M (gcAt M j 4) 1 = 0 ∧ ∃ s k np, Of M s k np ∧ KRow M s np ∧
    gcAt M s 0 = ru c2 6 ∧ np = ru c2 7 ∧
    gcAt M k 0 = grAt M (gcAt M j 4) 0 ∧ Shut M (gcAt M k 6) ∧ down M (gcAt M k 6) np = some (ru c2 5)

section
variable (h : Stores M w ds)
include h

theorem Within.count {i j : Nat} (hi : i < declCount M) (hj : Within M i j) : j < constCount M := by
  have := first_le h (i := i + 1) hi
  rw [(h.wf i hi).next] at this
  have := hj.2; omega

theorem type_block {i j : Nat} (hi : i < declCount M) (hw : Within M i j) (hk : gcAt M j 1 = 2) : gdAt M i 0 = 2 := by
  refine Classical.byContradiction fun g => ?_
  have := ((h.wf i hi).plain g).kind
  obtain ⟨a, b⟩ := hw
  simp only [size, g, ite_false] at b
  rw [show gdAt M i 1 = j by omega] at this
  split at this <;> omega

theorem first_mono {a b : Nat} (hab : a < b) (hb : b ≤ declCount M) : gdAt M a 1 + size M a ≤ gdAt M b 1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    have e := (h.wf b (by omega)).next
    by_cases c : a = b
    · subst c; omega
    · have := ih (by omega) (by omega); omega

theorem Within.unique {a b j : Nat} (ha : a < declCount M) (hb : b < declCount M) (h1 : Within M a j) (h2 : Within M b j) :
    a = b := by
  obtain ⟨p, q⟩ := h1
  obtain ⟨r, s⟩ := h2
  rcases Nat.lt_trichotomy a b with c | c | c
  · have := first_mono h c (by omega); omega
  · exact c
  · have := first_mono h c (by omega); omega

theorem info_kind {j : Nat} (hj : j < constCount M) : (gcAt M j 1 = 2 → (infoAt M w j).2 = .type (typeOf M j) ∧ TypeWf M j) ∧
    (gcAt M j 1 = 3 → (infoAt M w j).2 = .ctor (ctorOf M j) ∧ CtorWf M j) ∧
    (gcAt M j 1 = 4 → (infoAt M w j).2 = .recursor (recOf M j) ∧ RecWf M j) ∧
    (gcAt M j 1 = 5 → ∃ i < declCount M, gdAt M i 1 = j ∧ gdAt M i 0 = 1 ∧ (infoAt M w j).2 = .quot (constOf M j) (quotKindOf (gdAt M i 5))) := by
  obtain ⟨i, hi, r, hr, rfl⟩ := owner h (Nat.le_refl _) (by rw [h.last]; exact hj)
  have hr' : r < (declOf M w i).infos.length := by rwa [infos_length]
  rw [infoAt_get h hi hr']
  have hx := List.getElem?_eq_getElem hr'
  generalize (declOf M w i).infos[r] = x at hx
  have w := h.wf i hi
  by_cases k2 : gdAt M i 0 = 2
  · simp only [declOf, k2, Nat.reduceEqDiff, ite_true, ite_false, Decl.infos, List.map_map,
      List.getElem?_append, List.getElem?_map, List.length_append, List.length_map, List.length_range] at hx
    split at hx
    · split at hx
      · next h1 =>
        simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        subst hx
        have w := w.types k2 r h1
        have := w.kind
        exact ⟨fun _ => ⟨rfl, w⟩, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
      · have h1 : r - gdAt M i 2 < gdAt M i 3 := by omega
        simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
        subst hx
        have w := w.ctors k2 _ h1
        have e : gdAt M i 1 + gdAt M i 2 + (r - gdAt M i 2) = gdAt M i 1 + r := by omega
        rw [e] at w
        have := w.kind
        exact ⟨fun _ => by omega, fun _ => ⟨by simp only [Function.comp_apply, e], w⟩, fun _ => by omega, fun _ => by omega⟩
    · have h1 : r - (gdAt M i 2 + gdAt M i 3) < gdAt M i 4 := by simp only [size, k2, ite_true] at hr; omega
      simp only [List.getElem?_range h1, Option.map_some, Option.some.injEq] at hx
      subst hx
      have w := w.recs k2 _ h1
      have e : gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + (r - (gdAt M i 2 + gdAt M i 3)) = gdAt M i 1 + r := by omega
      rw [e] at w
      have := w.kind
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => ⟨by simp only [Function.comp_apply, e], w⟩, fun _ => by omega⟩
  · have r0 : r = 0 := by simp only [size, k2, ite_false] at hr; omega
    subst r0
    rw [Nat.add_zero]
    have k := (w.plain k2).kind
    by_cases k1 : gdAt M i 0 = 1
    · rw [ite_eq_left k1] at k
      refine ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => ⟨i, hi, rfl, k1, ?_⟩⟩
      simp only [declOf, k1, Nat.reduceEqDiff, Nat.one_ne_zero, ite_true, ite_false, Decl.infos, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx; rfl
    · rw [ite_eq_right k1] at k
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

theorem block_range {i j : Nat} (hi : i < declCount M) (g : gdAt M i 0 = 2) (hj : Within M i j) :
    (gcAt M j 1 = 2 ↔ ∃ r < gdAt M i 2, j = gdAt M i 1 + r) ∧ (gcAt M j 1 = 3 ↔ ∃ r < gdAt M i 3, j = gdAt M i 1 + gdAt M i 2 + r) ∧
    (gcAt M j 1 = 4 ↔ ∃ r < gdAt M i 4, j = gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + r) := by
  have w := h.wf i hi
  obtain ⟨h1, h2⟩ := hj
  simp only [size, g, ite_true] at h2
  by_cases c1 : j < gdAt M i 1 + gdAt M i 2
  · have k := (w.types g (j - gdAt M i 1) (by omega)).kind
    rw [show gdAt M i 1 + (j - gdAt M i 1) = j by omega] at k
    exact ⟨⟨fun _ => ⟨j - gdAt M i 1, by omega, by omega⟩, fun _ => k⟩, ⟨fun _ => by omega, fun ⟨r, _, _⟩ => by omega⟩,
      ⟨fun _ => by omega, fun ⟨r, _, _⟩ => by omega⟩⟩
  · by_cases c2 : j < gdAt M i 1 + gdAt M i 2 + gdAt M i 3
    · have k := (w.ctors g (j - (gdAt M i 1 + gdAt M i 2)) (by omega)).kind
      rw [show gdAt M i 1 + gdAt M i 2 + (j - (gdAt M i 1 + gdAt M i 2)) = j by omega] at k
      exact ⟨⟨fun _ => by omega, fun ⟨r, _, _⟩ => by omega⟩, ⟨fun _ => ⟨j - (gdAt M i 1 + gdAt M i 2), by omega, by omega⟩, fun _ => k⟩,
        ⟨fun _ => by omega, fun ⟨r, _, _⟩ => by omega⟩⟩
    · have k := (w.recs g (j - (gdAt M i 1 + gdAt M i 2 + gdAt M i 3)) (by omega)).kind
      rw [show gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + (j - (gdAt M i 1 + gdAt M i 2 + gdAt M i 3)) = j by omega] at k
      exact ⟨⟨fun _ => by omega, fun ⟨r, _, _⟩ => by omega⟩, ⟨fun _ => by omega, fun ⟨r, _, _⟩ => by omega⟩,
        ⟨fun _ => ⟨j - (gdAt M i 1 + gdAt M i 2 + gdAt M i 3), by omega, by omega⟩, fun _ => k⟩⟩

omit h in
theorem down_ok : ∀ {n t t' : Nat}, down M t n = some t' → Wf M t → Wf M t' ∧ (treeOf M t).strip n = some (treeOf M t')
  | 0, t, _, e, ht => by cases e; exact ⟨ht, rfl⟩
  | n + 1, t, t', e, ht => by
    unfold down at e
    split at e
    · next k =>
      cases ht with
      | pair _ _ h2 h3 _ hr => rw [tree_pi k h2 h3]; exact down_ok e hr
      | letE _ k' => omega
      | proj _ k' => omega
      | leaf _ k' => omega
    · cases e

omit h in
theorem down_le : ∀ {n t t' : Nat}, down M t n = some t' → Wf M t → t' ≤ t
  | 0, _, _, e, _ => by cases e; exact Nat.le_refl _
  | n + 1, t, t', e, ht => by
    unfold down at e
    split at e
    · cases ht with
      | pair _ _ _ h3 _ hr => exact Nat.le_trans (down_le e hr) (Nat.le_of_lt h3)
      | letE _ k' | proj _ k' | leaf _ k' => omega
    · cases e

omit h in
theorem HeadOf.tree {s t : Nat} (H : HeadOf M s t) (ht : Wf M t) : ∃ us as, treeOf M t = .apps (.const (nameOf M s) us) as := by
  induction H with
  | @const t k e =>
    rw [tree_leaf (by omega) (by omega) (by omega), leafOf, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left k, e]
    exact ⟨_, [], rfl⟩
  | @app t k _ ih =>
    cases ht with
    | pair _ _ h2 h3 hl _ =>
      obtain ⟨us, as, e⟩ := ih hl
      exact ⟨us, as ++ [treeOf M (right (rd M .nd t))], by rw [tree_app k h2 h3, e, apps_last]⟩
    | letE _ k' => omega
    | proj _ k' => omega
    | leaf _ k' => omega

variable (hf : f.decls = ds) (hP : Passed f Φ) (F : GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M))
  (K : GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f)

include F in
theorem id_inj {a b : Nat} (ha : a ≤ lastName M) (hb : b ≤ lastName M) (e : nameOf M a = nameOf M b) : a = b := by
  have s := h.small.1
  have va : (BitVec.ofNat 32 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have vb : (BitVec.ofNat 32 b).toNat = b := Nat.mod_eq_of_lt (by omega)
  have := F.injective (.ofNat 32 a) (.ofNat 32 b) (by rw [va, (sizes h).1]; exact ha) (by rw [vb, (sizes h).1]; exact hb) (by rw [va, vb, e])
  rw [← va, ← vb, this]

include hf hP F K in
theorem block_at {i j : Nat} (hi : i < declCount M) (g : gdAt M i 0 = 2) (hj : Within M i j) (hc : flag M j 0 = false) :
    ∃ b, Φ.decl (Φ.home (constName M j)) = some (.block b) ∧
      b.types.Perm ((List.range (gdAt M i 2)).map fun k => typeOf M (gdAt M i 1 + k)) ∧
      b.ctors.Perm ((List.range (gdAt M i 3)).map fun k => ctorOf M (gdAt M i 1 + gdAt M i 2 + k)) ∧
      b.recs.Perm ((List.range (gdAt M i 4)).map fun k => recOf M (gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + k)) ∧
      b.nparams = gcAt M (gdAt M i 1) 8 := by
  have ed : declOf M w i = .inductive ((List.range (gdAt M i 2)).map fun k => typeOf M (gdAt M i 1 + k))
      ((List.range (gdAt M i 3)).map fun k => ctorOf M (gdAt M i 1 + gdAt M i 2 + k))
      ((List.range (gdAt M i 4)).map fun k => recOf M (gdAt M i 1 + gdAt M i 2 + gdAt M i 3 + k)) := by
    simp only [declOf, g, Nat.reduceEqDiff, ite_true, ite_false]
  have hjc := hj.count h hi
  have hd : declOf M w i ∈ f.decls := hf ▸ mem_decls h hi
  have member : ∀ {j'}, Within M i j' → infoAt M w j' ∈ (declOf M w i).infos := fun {j'} hj' => by
    have := info_mem h hi (r := j' - gdAt M i 1) (by have := hj'.1; have := hj'.2; omega)
    rwa [show gdAt M i 1 + (j' - gdAt M i 1) = j' by have := hj'.1; omega] at this
  have hs : ∀ x ∈ (declOf M w i).infos, x.1 = true := by
    refine (hP.whole _ hd).2.resolve_right fun hx => ?_
    have := hx _ (member hj)
    rw [info_flag h hjc, hc] at this; cases this
  have safe : (declOf M w i).isSafe = true := by
    rw [ed] at hs ⊢
    simp only [Decl.infos, List.mem_append, List.mem_map, forall_eq_or_imp] at hs
    simp only [Decl.isSafe, Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false]
    refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
    · simpa using hs (!t.isUnsafe, .type t) (.inl (.inl ⟨t, List.mem_map.mp ht, rfl⟩))
    · simpa using hs (!t.isUnsafe, .ctor t) (.inl (.inr ⟨t, List.mem_map.mp ht, rfl⟩))
    · simpa using hs (!t.isUnsafe, .recursor t) (.inr ⟨t, List.mem_map.mp ht, rfl⟩)
  rw [ed] at safe
  have cons : (infoAt M w j).2.const ∈ (declOf M w i).consts := by
    rw [Decl.infos_const]; exact List.mem_map.mpr ⟨_, member hj, rfl⟩
  rw [ed] at hd cons
  obtain ⟨q, b, h1, h2, h3, h4, t, h5, h6⟩ := hP.block_of hd safe cons
  have home : ∀ {j'}, Within M i j' → flag M j' 0 = false ∧ Φ.home (constName M j') = constName M (gdAt M i 1) := fun {j'} hj' => by
    have hj'c := hj'.count h hi
    have fl : flag M j' 0 = false := by
      have := hs _ (member hj')
      rw [info_flag h hj'c] at this; simpa using this
    obtain ⟨k, -, e1, -, -, e3, -⟩ := home_row h hf hP F K hj'c fl
    obtain ⟨i', hi', ei, -, ⟨r, hr, e⟩, -⟩ := decl_at h hf F hj'c
    rw [ei] at e3
    have : i' = i := Within.unique h hi' hi (j := j') ⟨by omega, by omega⟩ hj'
    subst this
    exact ⟨fl, by rw [e1, e3 (by omega)]⟩
  have ht := h2.mem_iff.mp (List.mem_of_mem_head? h5)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  have hr := List.mem_range.mp hr
  have w0 : Within M i (gdAt M i 1 + r) := ⟨by omega, by simp only [size, g, ite_true]; omega⟩
  have own : Φ.home (constName M (gdAt M i 1 + r)) = q := by
    refine Φ.home_of_mem h1 ?_
    simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨_, List.mem_of_mem_head? h5, rfl⟩)
  have e0 : q = constName M (gdAt M i 1) := own.symm.trans (home w0).2
  have r0 : gdAt M i 1 + r = gdAt M i 1 := name_inj h F (w0.count h hi) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (w0.count h hi)) (h6.trans e0)
  refine ⟨b, by rw [(home hj).2, ← e0]; exact hP.decl_iff.mpr h1, h2, h3, h4, ?_⟩
  rw [RawBlock.nparams, h5, r0]; rfl

include hf hP F K in
theorem Of.ctor_ok {j k np : Nat} (H : Of M j k np) :
    ∃ b, IsCtor Φ (constName M j) b (typeOf M j) (ctorOf M k) ∧ b.nparams = np ∧ j < constCount M ∧ k < constCount M ∧
      flag M k 0 = false := by
  obtain ⟨i, hi, g, hj, hk, e⟩ := H.decl
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := block_at h hf hP F K hi g hj H.checked
  obtain ⟨r, hr, ej⟩ := (block_range h hi g hj).1.mp H.type
  obtain ⟨x, hx, ek⟩ := (block_range h hi g hk).2.1.mp H.ctor
  have hkc := hk.count h hi
  have hc : ctorOf M k ∈ b.ctors := h3.mem_iff.mpr (List.mem_map.mpr ⟨x, List.mem_range.mpr hx, by rw [ek]⟩)
  have hi' : (ctorOf M k).induct = constName M j := by show nameOf M (gcAt M k 3) = _; rw [H.induct]
  refine ⟨b, ⟨h1, h2.mem_iff.mpr (List.mem_map.mpr ⟨r, List.mem_range.mpr hr, by rw [ej]⟩), rfl, hc, hi'⟩,
    h5.trans e.symm, hj.count h hi, hkc, ?_⟩
  obtain ⟨-, b2, -⟩ := (hP.block (Φ.mem_of_decl h1)).2
  obtain ⟨k', hk', fl, e1, -⟩ := index h hf (b2 _ hc)
  rwa [← name_inj h F hk' hkc e1]

include hf hP F K in
theorem One.ctor_ok {j k np : Nat} (H : One M j k np) :
    ∃ b, OneCtor Φ (constName M j) b (typeOf M j) (ctorOf M k) ∧ b.nparams = np ∧ j < constCount M ∧ k < constCount M ∧
      flag M k 0 = false := by
  obtain ⟨b, hC, e0, hjc, hkc, fl⟩ := H.toOf.ctor_ok h hf hP F K
  obtain ⟨i, hi, g, hj, hk, e⟩ := H.decl
  obtain ⟨b', h1, h2, h3, h4, h5⟩ := block_at h hf hP F K hi g hj H.checked
  cases hC.decl.symm.trans h1
  obtain ⟨x, hx, ek⟩ := (block_range h hi g hk).2.1.mp H.ctor
  refine ⟨b, { hC with one := ?_ }, e0, hjc, hkc, fl⟩
  rw [RawBlock.ctorsOf, (h3.filter _).length_eq, List.filter_map, List.length_map]
  refine (List.Perm.length_eq ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_singleton x)).mpr fun y => ?_))
  simp only [List.mem_filter, List.mem_range, Function.comp_apply, decide_eq_true_eq, List.mem_singleton]
  refine ⟨fun ⟨hy, e'⟩ => ?_, fun e' => ⟨e' ▸ hx, by rw [e', ← ek]; exact hC.induct⟩⟩
  have wy : Within M i (gdAt M i 1 + gdAt M i 2 + y) := ⟨by omega, by simp only [size, g, ite_true]; omega⟩
  have ky := (block_range h hi g wy).2.1.mpr ⟨y, hy, rfl⟩
  have wf := ((info_kind h (wy.count h hi)).2.1 ky).2
  have := H.only i hi hj _ wy ky (id_inj h F wf.induct (info_name h hjc).2 e')
  omega

end

end Soulgem.GateR.Red
