module

public import Soulgem.Checker.Blocks.RecTerms

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l : Loc} {b : Nat → Nat} {q : Nat} {r : RawBlock}

theorem wp_unseq {I : Mem → Prop} {n : Nat} {s t : Stmt} {Q : Mem → Loc → Prop} (h : wp P I n (s ;; t) Q m l) : wp P I n s (wp P I n t Q) m l := by
  cases n with
  | zero => simp [wp, Stmt.exec]
  | succ n => simp only [wp, Stmt.exec, Stmt.step] at *; split <;> simp_all

theorem Shows.assoc {k : Nat} {s t u : Stmt} {F : Prop} (h : Shows P m k (s ;; (t ;; u)) l F) : Shows P m k ((s ;; t) ;; u) l F :=
  fun n => wp_seq (wp_seq (wp_mono (wp_unseq (h n)) fun _ _ h => wp_unseq h))

theorem Shows.ite_seq {k : Nat} {c : Cnd} {s t u : Stmt} {F : Prop} (h : c.holds m l → Shows P m k (s ;; u) l F) (h' : ¬ c.holds m l → Shows P m k (t ;; u) l F) :
    Shows P m k (.ite c s t ;; u) l F :=
  fun n => wp_seq (wp_ite (fun hc => wp_unseq (h hc n)) fun hc => wp_unseq (h' hc n))

theorem Val.far {x v : Nat} {e : Exp} (h : Val m x l e v) (hb : ∀ i, rd m .bs i = b i) (hv : v < 2 ^ 41) (i : Nat) (hi : i < 64) : Val m x l (at' e i) (b (v + i)) :=
  (h.add .lit (by omega)).cell hb

theorem first_stated {c : Name} {t : IndType} (hd : Φ.decl c = some (.block r)) (h0 : r.types[0]? = some t) : Φ.typeOf t.name = some (r.params, t.type) := by
  obtain ⟨ts, ht⟩ : ∃ ts, r.types = t :: ts := by
    cases h : r.types with
    | nil => rw [h] at h0; cases h0
    | cons a ts => rw [h] at h0; cases h0; exact ⟨ts, rfl⟩
  have hc : Φ.home t.name = c := Φ.home_of_declares hd (List.mem_append_left _ (List.mem_append_left _ (by rw [ht]; exact .head _)))
  rw [Table.typeOf, hc, hd]
  simp [RawBlock.members, ht, RawBlock.params]

theorem Shows.classes (N : Naming) [CmpHost N B] [NameHost N B] {fl : File} [H : FileHost B M fl] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {ps : List Name} {us : List RawLevel}
    {s : Stmt} {F : Nat × Nat → Prop} (q32 : q < 2 ^ 32) (hL : Linked Φ M G.term b q r) (hH : HeadSays M b q) (hR : RecordsOK (skelAt G.term b q) Φ r)
    (hC : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r')
    (hlv : ∀ g < b (q + 6), let J := instAt G.term b (b (q + 7) + 16 * g); ((Tree.const .anonymous J.levels).apps J.params).levelsIn r.params)
    (own : ∀ {us}, N.own ps us → Whole ps us) (sub : r.params ⊆ ps)
    (h0 : l 0 = q) (h1 : l 1 = b (q + 1)) (h2 : l 2 = b (q + 9)) (h3 : l 3 = b (q + 1) + b (q + 9) + moAt b q (b (q + 9))) (h4 : N.at_ m (l 4) = ps)
    (O : OwnHead m G b q r (b (b (b (q + 19) + 1)))) (h : ∀ kk ∈ (skelAt G.term b q).classes Φ r, ∀ l', Below 5 l l' →
      Env N Φ m G (skelAt G.term b q) r ps b kk l' → l' 5 = kk.1 → l' 9 = groupTypes b q kk.1 + 16 * kk.2 → Shows P m 18 s l' (F kk)) :
    Shows P m 5 (classesP s) l (∀ kk ∈ (skelAt G.term b q).classes Φ r, F kk) := by
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hI.tabs .gc (by decide) _
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have np : (skelAt G.term b q).np = b (q + 1) := by rw [DSkel.np]; simp [skelAt, teleAt]
  have ni : (skelAt G.term b q).insts.length = b (q + 6) := by simp [skelAt]
  have cl := classes_length hL hH
  have cm := minors_length hL hH
  have v0 : Val m 5 l (&0) q := .loc h0 (by decide)
  have q6 := b32 (q + 6)
  have idx : ∀ k ∈ (skelAt G.term b q).classes Φ r, offAt b q k.1 + k.2 = ((skelAt G.term b q).classes Φ r).idxOf k := fun k hk =>
    have ⟨a1, a2⟩ := hL.mem_classes hk
    ((counts hL hH).class_idx (ni ▸ a1) a2).symm
  unfold classesP
  refine (Shows.all (C := fun g => ∀ s < groupCount b q g, F (g, s)) (N := b (q + 6) + 1) (Nat.le_refl 5) (fun l' L => (v0.at_ hb (by omega) 6).add .lit (by omega) l' L)
    (by omega) fun g hg l1 L1 e1 => ?_).weaken fun h kk hk => ?_
  swap
  · obtain ⟨a1, a2⟩ := hL.mem_classes hk
    exact h kk.1 (by omega) kk.2 a2
  have v0₁ : Val m 6 l1 (&0) q := (v0.on L1 (Nat.le_refl _)).up (by decide)
  obtain ⟨y, hy⟩ : ∃ y, y = if g = 0 then q else b (q + 7) + 16 * (g - 1) := ⟨_, rfl⟩
  have y40 : y < 2 ^ 40 := by have := b32 (q + 7); rw [hy]; split <;> omega
  unfold groupCellsP
  refine .pick (v := y) (fun hc => ?_) (fun hc => ?_) fun l2 L2 e2 => ?_
  · have hc : g = 0 := e1.symm.trans hc
    rw [hy, ite_eq_left hc]; exact v0₁.now
  · have hc : ¬ g = 0 := fun e => hc (e1.trans e)
    rw [hy, ite_eq_right hc]
    have a1 := (v0₁.at_ hb (by omega) 7).now
    have a2 := b32 (q + 7)
    simp only [Exp.eval, e1] at a1 ⊢
    rw [a1]; omega
  have y3 : b (y + 3) = groupCount b q g := by rw [hy]; cases g <;> rfl
  have y4 : b (y + 4) = groupTypes b q g := by rw [hy]; cases g <;> rfl
  have e2 : l2 6 = y := e2.self
  have v6 : Val m 7 l2 (&6) y := .loc e2 (by decide)
  refine .all (Nat.le_refl 7) (fun l' L => (y3 ▸ v6.at_ hb (by omega) 3) l' L) (Nat.lt_trans (y3 ▸ b32 _) (by decide)) fun s' hs l3 L3 e3 => ?_
  have hk : (g, s') ∈ (skelAt G.term b q).classes Φ r := DSkel.mem_classes.mpr ⟨by rw [ni]; omega, by rw [(hL.record (Nat.lt_succ_iff.mp hg)).length]; exact hs⟩
  have s32 : s' < 2 ^ 32 := Nat.lt_trans hs (y3 ▸ b32 _)
  have L03 : Below 5 l l3 := L1.trans ((L2.mono (by decide)).trans (L3.mono (by decide)))
  have w0 : Val m 8 l3 (&0) q := (v0.on L03 (Nat.le_refl _)).up (by decide)
  have w1 : Val m 8 l3 (&1) (b (q + 1)) := .loc ((L03 1 (by decide)).trans h1) (by decide)
  have w5 : Val m 8 l3 (&5) g := .loc ((L3 5 (by decide)).trans ((L2 5 (by decide)).trans e1)) (by decide)
  have w6 : Val m 8 l3 (&6) y := .loc ((L3 6 (by decide)).trans e2) (by decide)
  have w7 : Val m 8 l3 (&7) s' := .loc e3 (by decide)
  unfold classEnvP
  refine .assoc (.let_ (Nat.le_refl 8) fun l4 L4 e4 => .assoc (.let_ (Nat.le_refl 9) fun l5 L5 e5 => .assoc ?_))
  have L35 : Below 8 l3 l5 := L4.trans (L5.mono (by decide))
  have e4 : l5 8 = b (q + 17) := (L5 8 (by decide)).trans (e4.trans (w0.far hb (by omega) 17 (by decide)).now)
  have e5 : l5 9 = groupTypes b q g + 16 * s' := by
    have a1 := (w6.at_ hb (by omega) 4) l4 L4
    have a2 := w7 l4 L4
    have a3 := b32 (y + 4)
    rw [e5]; simp only [Exp.eval] at a1 a2 ⊢
    rw [a1, a2, ← y4]; omega
  have fin : ∀ l6, Below 10 l5 l6 → GroupKnown Φ G (skelAt G.term b q) r ps g (l6 12) (l6 13) (l6 14) → l6 14 < 2 ^ 32 →
      l6 15 = (skelAt G.term b q).ntypes Φ r g →
      Shows P m 16 ((16 ≔ gcE (at' (&9) 11) 9 ;; 17 ≔ L .bs (&8 ⊞ &5) ⊞ &7) ;; s) l6 (F (g, s')) := by
    intro l6 L6 K k14 k15
    have L36 : Below 8 l3 l6 := L35.trans (L6.mono (by decide))
    have x8 : Val m 16 l6 (&8) (b (q + 17)) := .loc ((L6 8 (by decide)).trans e4) (by decide)
    have x9 : Val m 16 l6 (&9) (groupTypes b q g + 16 * s') := .loc ((L6 9 (by decide)).trans e5) (by decide)
    have x5 : Val m 16 l6 (&5) g := (w5.on L36 (Nat.le_refl _)).up (by decide)
    have x7 : Val m 16 l6 (&7) s' := (w7.on L36 (Nat.le_refl _)).up (by decide)
    have g32 : groupTypes b q g < 2 ^ 32 := y4 ▸ b32 _
    refine .assoc (.let_ (Nat.le_refl 16) fun l7 L7 e7 => .let_ (Nat.le_refl 17) fun l8 L8 e8 => ?_)
    have L68 : Below 16 l6 l8 := L7.trans (L8.mono (by decide))
    have L08 : Below 5 l l8 := L03.trans ((L36.mono (by decide)).trans (L68.mono (by decide)))
    have o1 := idx _ hk
    have o2 := cl ▸ List.idxOf_lt_length_of_mem hk
    have e7 : l8 16 = ((skelAt G.term b q).typeAt Φ r (g, s')).nindices := by
      rw [L8 16 (by decide), e7, ((x9.at_ hb (by omega) 11).gc 9).now, hL.typeAt hk]; exact gc _ _
    have e8 : l8 17 = offAt b q g + s' := by
      have a0 := b32 (q + 17)
      have a1 := ((x8.add x5 (by omega)).cell hb) l7 L7
      have a2 := x7 l7 L7
      have a3 := b32 (b (q + 17) + g)
      rw [e8]; simp only [Exp.eval, offAt] at a1 a2 ⊢
      rw [a1, a2]; omega
    have k8 : l8 8 = b (q + 17) := (L68 8 (by decide)).trans x8.now
    refine h (g, s') hk l8 L08 ?_ ((L68 5 (by decide)).trans x5.now) ((L68 9 (by decide)).trans x9.now)
    refine ⟨?_, ?_, ?_, ?_, fun k hk' => ⟨?_, b32 _⟩, k8 ▸ b32 _, ?_, ?_, e7, e8.trans o1, hk, ⟨?_, ?_, ?_, ?_⟩, hR.toInstsOK, own, sub⟩
    · rw [L08 1 (by decide), h1, np]
    · rw [L08 2 (by decide), h2, cl]
    · rw [L08 3 (by decide), h3, DSkel.nbefore, np, cl, cm]
    · rw [L08 4 (by decide), h4]
    · rw [k8]; exact idx k hk'
    · rw [L68 12 (by decide), L68 13 (by decide), L68 14 (by decide)]; exact K
    · rw [L68 15 (by decide)]; exact k15
    · rw [DSkel.nbefore, np, cl, cm]
      have a1 := b32 (q + 1); have a2 := b32 (q + 9); have a3 := b32 (b (q + 16) + b (q + 9))
      simp only [moAt]; omega
    · have a1 := (hL.record (Nat.lt_succ_iff.mp hg)).length
      have a2 : (g, groupCount b q g - 1) ∈ (skelAt G.term b q).classes Φ r := DSkel.mem_classes.mpr ⟨by rw [ni]; omega, by rw [a1]; show _ - 1 < _; omega⟩
      have a3 := cl ▸ List.idxOf_lt_length_of_mem a2
      rw [← idx _ a2] at a3
      have a4 := (hL.record (Nat.zero_le _)).length
      have a4 : r.types.length = b (q + 3) := a4
      rw [DSkel.ntypes, a1, cl]
      dsimp only at a3 ⊢
      split
      · omega
      · next hg0 => have := hH.sums.first_le hg hg0; omega
    · rw [hL.typeAt hk]; exact rd_lt M .gc _
    · rw [L68 14 (by decide)]; exact k14
  have z0 : Val m 10 l5 (&0) q := (w0.on L35 (Nat.le_refl _)).up (by decide)
  have z1 : Val m 10 l5 (&1) (b (q + 1)) := (w1.on L35 (Nat.le_refl _)).up (by decide)
  have z5 : Val m 10 l5 (&5) g := (w5.on L35 (Nat.le_refl _)).up (by decide)
  have z6 : Val m 10 l5 (&6) y := (w6.on L35 (Nat.le_refl _)).up (by decide)
  have g0 : Val m 10 l5 groupsE (b (b (q + 19) + 1)) := (z0.far hb (by omega) 19 (by decide)).at_ hb (Nat.lt_trans (b32 _) (by decide)) 1
  have R0 : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))) := hL.record (Nat.zero_le _)
  refine .ite_seq (fun hc => ?_) fun hc => ?_
  · obtain rfl : g = 0 := (z5.now).symm.trans hc
    obtain rfl : y = q := hy
    refine .assoc (.let_ (by decide) fun a1 A1 d1 => .assoc (.let_ (Nat.le_refl 13) fun a2 A2 d2 => .assoc (.let_ (Nat.le_refl 14) fun a3 A3 d3 =>
      .let_ (Nat.le_refl 15) fun a4 A4 d4 => ?_)))
    have B2 := A1.trans (A2.mono (by decide))
    have B3 := B2.trans (A3.mono (by decide))
    have f12 : a4 12 = b (b (y + 14) + b (y + 1)) := by
      have c1 := b32 (y + 14); have c2 := b32 (y + 1)
      rw [A4 12 (by decide), A3 12 (by decide), A2 12 (by decide), d1]
      exact (((z0.at_ hb (by omega) 14).add z1 (by omega)).cell hb).now
    have f13 : a4 13 = b (b (b (y + 19) + 1)) := by
      rw [A4 13 (by decide), A3 13 (by decide), d2]; exact (g0.cell hb) a1 A1
    have f14 : a4 14 = b (y + 1) := by rw [A4 14 (by decide), d3]; exact z1 a2 B2
    have f15 : a4 15 = b (y + 3) := d4.trans ((z6.at_ hb (by omega) 3) a3 B3)
    obtain ⟨n, hd, -⟩ := hL.own
    have t0 := R0.type_get R0.pos
    refine fin a4 (B3.trans (A4.mono (by decide))) ?_ (f14 ▸ b32 _) ?_
    · rw [f12, f13, f14]
      exact O.group np sub (by rw [List.getD_eq_getElem?_getD, t0]; exact first_stated hd t0)
    · rw [f15, DSkel.ntypes, (hL.record (Nat.zero_le _)).length]; rfl
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := Nat.exists_eq_succ_of_ne_zero fun e => hc (z5.now.trans e)
    have hg' : g < b (q + 6) := Nat.lt_of_succ_lt_succ hg
    rw [ite_eq_right (Nat.succ_ne_zero g), Nat.add_sub_cancel] at hy
    refine .assoc (.let_ (by decide) fun a1 A1 d1 => .assoc (.let_ (Nat.le_refl 13) fun a2 A2 d2 => .assoc (.let_ (Nat.le_refl 14) fun a3 A3 d3 =>
      .assoc (.let_ (Nat.le_refl 15) fun a4 A4 d4 => ?_))))
    have B2 := A1.trans (A2.mono (by decide))
    have B3 := B2.trans (A3.mono (by decide))
    have B4 : Below 10 l5 a4 := B3.trans (A4.mono (by decide))
    obtain ⟨f, hf, raw⟩ := O.frm
    obtain ⟨c, ls, r', C⟩ := hC g hg'
    rw [← hy] at C
    have hJ : (skelAt G.term b q).insts[g]? = some (instAt G.term b y) := by
      rw [hy, skelAt, List.getElem?_map, List.getElem?_range hg']; rfl
    have lev := hlv g hg'
    rw [← hy] at lev
    have u6 : Val m 18 a4 (&6) y := .loc ((B4 6 (by decide)).trans z6.now) (by decide)
    have u0 : Val m 18 a4 (&0) q := .loc ((B4 0 (by decide)).trans z0.now) (by decide)
    refine .seq (.lower (instHeadP_ok N hI hb (wv := a4 12) (by decide) u6 (by omega) (.loc rfl (by decide)) (u0.at_ hb (by omega) 13) (b32 _) hf (np ▸ raw)
      hR.toInstsOK hJ C sub lev) (by decide)) fun a5 A5 K => ?_
    have f13 : a5 13 = b y := by rw [A5 13 (by decide), A4 13 (by decide), A3 13 (by decide), d2]; exact (z6.cell hb) a1 A1
    have f14 : a5 14 = b (y + 1) := by rw [A5 14 (by decide), A4 14 (by decide), d3]; exact (z6.at_ hb (by omega) 1) a2 B2
    have f15 : a5 15 = b (y + 3) + b (q + 3) := by
      have c1 := b32 (y + 3); have c2 := b32 (q + 3)
      rw [A5 15 (by decide), d4]; exact ((z6.at_ hb (by omega) 3).add (z0.at_ hb (by omega) 3) (by omega)) a3 B3
    refine fin a5 (B4.trans (A5.mono (by decide))) ?_ (f14 ▸ b32 _) ?_
    · rw [f13, f14, A5 12 (by decide)]; exact K
    · rw [f15, y3, DSkel.ntypes, (hL.record (Nat.lt_succ_iff.mp hg)).length, ite_eq_right (Nat.succ_ne_zero g), R0.length]

end Soulgem.R.Blk
