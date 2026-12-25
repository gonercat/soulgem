module

public import Soulgem.Checker.Blocks.RecTerms
public import Soulgem.Checker.Blocks.SelfNames

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

class TermsHost (N : Naming) {Φ : Table} (B : Blocks Φ) [Tabs B] (M : outParam Mem) : Prop where
  names : ∀ {m G o}, Tabs.holds B m G → NamesWf M o → N.at_ m o = namesOf M o
  own : ∀ {ps us}, N.own ps us → Params ps us
  zero : ∀ {m G t u}, Tabs.holds B m G → G.term t = some (.sort u) → idxOf (rd m .nd t) = 0 → u = .zero
  param : ∀ {m G t u}, Tabs.holds B m G → G.term t = some (.sort u) → idxOf (rd m .nd t) ≠ 0 → rd m .rl (idxOf (rd m .nd t)) / 2 ^ 62 = 1 →
    u = .param (nameOf M (fnOf (rd m .rl (idxOf (rd m .nd t)))))

variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l : Loc} {b : Nat → Nat} {q : Nat} {r : RawBlock}

theorem Val.recE (hb : ∀ i, rd m .bs i = b i) {x j : Nat} {e : Exp} (h : Val m x l (&0) q) (q32 : q < 2 ^ 32) (hj : Val m x l e j) (j32 : j < 2 ^ 32) :
    Val m x l (Blk.recE e) (recRow b (b (q + 10)) j) := by
  have key : ∀ {e' : Exp} {v : Nat}, Val m x l e' v → v < 2 ^ 32 → Val m x l (L .bs (e' ⊞ .shl 4 e ⊞ #2)) (b (v + 16 * j + 2)) := fun h h32 l' L => by
    simp only [Exp.eval, h l' L, hj l' L, hb]; congr 1; omega
  exact key (h.at_ hb (by omega) 10) (hb _ ▸ rd_lt m .bs _)

theorem termsAt_length {T : Nat → Option Tree} {D n : Nat} : (termsAt T b D n).length = n := by simp [termsAt]

theorem chain_inj {c : Tree → Tree → Tree} (hc : IsBinder c) : ∀ {ds ds' : List Tree} {e e' : Tree}, ds.length = ds'.length → chain c ds e = chain c ds' e' →
    ds = ds' ∧ e = e'
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | a :: ds, a' :: ds', e, e', hl, h => by
    have : a = a' ∧ chain c ds e = chain c ds' e' := by
      rcases hc with rfl | rfl <;> exact ⟨by injection h, by injection h⟩
    obtain ⟨h1, h2⟩ := chain_inj hc (Nat.succ.inj hl) this.2
    exact ⟨congrArg₂ _ this.1 h1, h2⟩

theorem chain_take {c : Tree → Tree → Tree} {ds : List Tree} {e : Tree} (n : Nat) : chain c ds e = chain c (ds.take n) (chain c (ds.drop n) e) := by
  rw [chain, chain, chain, ← List.foldr_append, List.take_append_drop]

section
variable (hL : Linked Φ M G.term b q r) (hH : HeadSays M b q)
include hL hH

omit hL in
theorem elimSort_eq : elimSort (elimNames M b q) = if rd M .dw (gcAt M (recRow b (b (q + 10)) 0) 5) = rd M .dw (gcAt M (typeRow b (b (q + 4)) 0) 5) then .zero
    else .param (nameOf M (rd M .dw (gcAt M (recRow b (b (q + 10)) 0) 5 + 1))) := by
  have h1 := elimNames_length (b := b) (q := q) hH
  have h2 := hH.first.length
  split
  · next h =>
    have : elimNames M b q = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this]; rfl
  · next h =>
    have h3 : (elimNames M b q)[0]? = some (nameOf M (rd M .dw (gcAt M (recRow b (b (q + 10)) 0) 5 + 1))) := by
      have : 0 < moreLevels M b q := by omega
      rw [elimNames, List.getElem?_map, List.getElem?_take_of_lt this, items, List.getElem?_map, List.getElem?_range (by omega)]; rfl
    cases h4 : elimNames M b q with
    | nil => rw [h4] at h3; cases h3
    | cons a as => rw [h4] at h3; cases h3; rfl

end

structure Started (Φ : Table) (m M : Mem) (G : Ghost) (b : Nat → Nat) (q : Nat) (r : RawBlock) (ps : List Name) (n : Nat) : Prop where
  own : OwnHead m G b q r (b (b (b (q + 19) + 1)))
  nodup : ps.Nodup
  list : b (b (q + 19) + 2) < 2 ^ 27 → ∀ us, G.list (b (b (q + 19) + 2)) = some us → us = ps.map .param
  sort : G.term (b (b (q + 19) + 3)) = some (.sort (elimSort (elimNames M b q)))
  params : ∀ {c : Tree → Tree → Tree}, IsBinder c → ∀ {g t}, Written (Ann Φ) ps g t → Written (Ann Φ) ps
    (((r.types.getD 0 default).type.instL (r.types.getD 0 default).params (selfLevels r.params)).atEnd c (b (q + 1)) fun _ => g)
      (chain c ((termsAt G.term b (b (b (q + 19))) n).take (b (q + 1))) t)

variable {fl : File} [H : FileHost B M fl] [CH : ContHost B M]
include H

omit [Stat B] [Need B] CH in
theorem motiveSortP_ok (N : Naming) [CmpHost N B] [TH : TermsHost N B M] (hI : Inv m G B) (hL : Linked Φ M G.term b q r) (hH : HeadSays M b q) {x U : Nat} {eU eo : Exp}
    (hU : Val m x l eU U) (ho : Val m x l eo (gcAt m (recRow b (b (q + 10)) 0) 5)) (hrow : Val m x l (rowE (&0)) (typeRow b (b (q + 4)) 0)) :
    Shows P m x (motiveSortP eU eo) l (G.term U = some (.sort (elimSort (elimNames M b q)))) := by
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hT .dw (by decide)
  refine .seq (F := ∃ u, G.term U = some (.sort u)) (.need fun g => ?_) fun l1 L1 ⟨u, hu⟩ => ?_
  · obtain ⟨tt, h4, h5⟩ := nodeE_ok N hI hU.now (by decide) g
    cases (hI.terms _ _ h4).node <;> first | exact ⟨_, h4⟩ | omega
  have hU := hU.on L1 (Nat.le_refl _); have ho := ho.on L1 (Nat.le_refl _); have hrow := hrow.on L1 (Nat.le_refl _)
  have vi : (idxE (L .nd eU)).eval m l1 = idxOf (rd m .nd U) := by simp only [idxE, Exp.eval, hU.now]; rfl
  have key : ((L .dw eo).eval m l1 = (L .dw (gcE (rowE (&0)) 5)).eval m l1) ↔
      rd M .dw (gcAt M (recRow b (b (q + 10)) 0) 5) = rd M .dw (gcAt M (typeRow b (b (q + 4)) 0) 5) := by
    rw [(ho.col .dw).now, ((hrow.gc 5).col .dw).now, dw, dw, gc, gc]
  rw [elimSort_eq hH, hu]
  refine .ite (fun c => .need fun g => ?_) fun c => .need fun ⟨g1, g2, g3⟩ => ?_
  · rw [ite_eq_left (key.mp c), TH.zero hT hu (vi.symm.trans g)]
  · have g1 : ¬ (idxE (L .nd eU)).eval m l1 = 0 := g1
    have g2 : rd m .rl ((idxE (L .nd eU)).eval m l1) / 2 ^ 62 = 1 := g2
    have g3 : fnOf (rd m .rl ((idxE (L .nd eU)).eval m l1)) = rd m .dw ((eo.eval m l1 + 1) % 2 ^ 64) := g3
    rw [vi] at g1 g2 g3
    rw [ho.now, Nat.mod_eq_of_lt (by have : gcAt m (recRow b (b (q + 10)) 0) 5 < 2 ^ 32 := rd_lt m .gc _; omega), dw, gc] at g3
    rw [ite_eq_right (fun e => c (key.mpr e)), TH.param hT hu g1 g2, g3]

theorem recStartP_ok (N : Naming) [CmpHost N B] [NameHost N B] [TH : TermsHost N B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (hL : Linked Φ M G.term b q r)
    (hH : HeadSays M b q) (hr : RecsAt b M r (b (q + 9)) (b (q + 10))) (hM : r.MembersOK) {n : Nat} (hn : b (q + 1) ≤ n) (n34 : n < 2 ^ 34) (q32 : q < 2 ^ 32)
    (h0 : l 0 = q) (h1 : l 1 = b (q + 1)) (h3 : l 3 = n) (h4 : l 4 = gcAt m (recRow b (b (q + 10)) 0) 5) :
    Shows P m 5 recStartP l (Started Φ m M G b q r (elimNames M b q ++ r.params) n) := by
  have hT := hI.tabs
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hT .dw (by decide)
  have hR := hL.record (g := 0) (Nat.zero_le _)
  have hR : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))) := hR
  have t0 : r.types[0]? = some (typeOf M (typeRow b (b (q + 4)) 0)) := hR.type_get hR.pos
  have t0' : r.types.getD 0 default = typeOf M (typeRow b (b (q + 4)) 0) := by rw [List.getD_eq_getElem?_getD, t0]; rfl
  obtain ⟨⟨p0, lv0⟩, -⟩ := hM _ (List.mem_of_getElem? t0)
  have N0 : 0 < b (q + 9) := by
    have := (counts hL hH).class_idx (g := 0) (s := 0) (Nat.zero_le _) hR.pos
    have h2 : (0, 0) ∈ (skelAt G.term b q).classes Φ r := (counts hL hH).mem.mpr ⟨Nat.zero_le _, hR.pos⟩
    rw [← classes_length hL hH]; exact List.length_pos_of_mem h2
  have W := hr.wf 0 N0
  have nm : N.at_ m (gcAt m (recRow b (b (q + 10)) 0) 5) = elimNames M b q ++ r.params := by
    rw [gc, TH.names hT W.params, ← first_levels hL hH]; rfl
  have v0 : Val m 5 l (&0) q := .loc h0 (by decide)
  have at0 := fun i hi => v0.at_ hb (by omega) i hi
  have v19 : Val m 5 l (at' (&0) 19) (b (q + 19)) := (v0.add .lit (by omega)).cell hb
  have a19 : ∀ i < 16, Val m 5 l (at' (at' (&0) 19) i) (b (b (q + 19) + i)) := fun i hi => v19.at_ hb (Nat.lt_trans (b32 _) (by decide)) i hi
  have vrow : Val m 5 l (rowE (&0)) (typeRow b (b (q + 4)) 0) := by
    have := (at0 4 (by decide)).at_ hb (Nat.lt_trans (b32 _) (by decide)) 11
    rwa [show b (b (q + 4) + 11) = typeRow b (b (q + 4)) 0 from rfl] at this
  have vrec : Val m 5 l (recE #0) (recRow b (b (q + 10)) 0) := .recE hb v0 q32 .lit (by decide)
  have v1 : Val m 5 l (&1) (b (q + 1)) := .loc h1 (by decide)
  have v3 : Val m 5 l (&3) n := .loc h3 (by decide)
  have v4 : Val m 5 l (&4) (gcAt m (recRow b (b (q + 10)) 0) 5) := .loc h4 (by decide)
  have tR : G.term (gcAt m (recRow b (b (q + 10)) 0) 6) = some (treeOf M (gcAt M (recRow b (b (q + 10)) 0) 6)) := by rw [gc]; exact H.term hT W.type
  have tT : G.term (gcAt m (typeRow b (b (q + 4)) 0) 6) = some (r.types.getD 0 default).type := by
    rw [gc, t0']; exact H.term hT (hR.typeWf 0 hR.pos).type
  have sub : r.params ⊆ elimNames M b q ++ r.params := List.subset_append_right _ _
  refine Shows.lower (k := 18) ?_ (by decide)
  refine .seq (ownHeadP_ok (CH := CH) N hI hb (v0.up (by decide)) (by omega) (((a19 1 (by decide)).cell hb).up (by decide)) hR) fun l1 L1 O => ?_
  refine .seq (F := b (b (q + 19) + 2) < 2 ^ 27 → ∀ us, G.list (b (b (q + 19) + 2)) = some us → us = (elimNames M b q ++ r.params).map .param)
    (.ite (fun _ => (levelsP_ok (H := CH) hT dw ((a19 2 (by decide)).on L1 (by decide)) (v4.on L1 (by decide)) (b32 _) (rd_lt m .gc _)).weaken fun h _ us hu => ?_)
      fun h => .skip fun h' => absurd ?_ h) fun l2 L2 hls => ?_
  · rw [h us hu, gc, ← first_levels hL hH]; rfl
  · show lvlsE.eval m l1 < 2 ^ 27
    rw [show lvlsE.eval m l1 = b (b (q + 19) + 2) from (a19 2 (by decide)) l1 (L1.mono (by decide))]; exact h'
  refine .hint (Nat.le_refl _) (by decide) fun e e32 l3 L3 r3 => .need' fun g => ?_
  have L13 : Below 18 l l3 := L1.trans (L2.trans L3)
  have on3 : ∀ {e : Exp} {v : Nat}, Val m 5 l e v → e.eval m l3 = v := fun h => h l3 (L13.mono (by decide))
  have hle := b32 (q + 14); have hl1 := b32 (q + 1)
  obtain ⟨f, Fr⟩ := frame_of N hI (ev := e) (kv := 0) (sv := 0) (vv := 0) (cv := 0) (show (&18 : Exp).eval m l3 = e from r3)
    (on3 (((at0 14 (by decide)).add v1 (by omega)).cell hb)) rfl rfl rfl rfl (on3 v4) O.first g
  rw [nm] at Fr
  obtain ⟨n', hn'⟩ := (r.types.getD 0 default).type.reads_bdd
  have Gv := Fr.up (fun h => (TH.own h).whole) (Tree.levelsIn_mono sub (Tree.ownApp_levels _ _)) sub n'
  have hfit : FitIn r.params n' (r.types.getD 0 default).type := ⟨by rw [t0']; exact lv0, hn'⟩
  have L18 : ∀ {l' : Loc}, Below 19 l3 l' → Below 5 l l' := fun L => (L13.trans (L.mono (by decide))).mono (by decide)
  have v18 : Val m 19 l3 (&18) e := .loc r3 (by decide)
  refine .tele2 N hI (Nat.le_refl _) (by decide) (.inr rfl) (by rw [on3 (vrec.gc 6)]; exact tR) (fun l' L => by rw [(vrow.gc 6) l' (L18 (L.mono (by decide)))]; exact tT)
    v18 e32 (fun l' L => v1 l' (L18 L)) (by omega) fun l4 ds ds' g₁ t₁ L4 _ _ n1 n2 e1 e2 R => ?_
  have L44 : Below 5 l l4 := L18 L4
  refine .along N hI hb (Nat.le_refl _) (.inr rfl) (by rw [(vrec.gc 6) l4 L44]; exact tR) (D := b (b (q + 19))) (n := n)
    (fun l' L => (v19.cell hb) l' (L44.trans (L.mono (by decide)))) (fun l' L => v3 l' (L44.trans (L.mono (by decide))))
    (by have := b32 (b (q + 19)); omega) fun l5 e₅ L5 _ e5 => ?_
  have L15 : Below 5 l l5 := L44.trans (L5.mono (by decide))
  refine (motiveSortP_ok (H := H) N hI hL hH (((a19 3 (by decide)).on L15 (Nat.le_refl _)).up (by decide)) ((v4.on L15 (Nat.le_refl _)).up (by decide))
    ((vrow.on L15 (Nat.le_refl _)).up (by decide))).weaken fun hs => ⟨O, (TH.own Fr.own).nodup, hls, hs, fun {c} hc {g₂ t₂} h => ?_⟩
  have e6 : ds' = (termsAt G.term b (b (b (q + 19))) n).take (b (q + 1)) := by
    refine (chain_inj (.inl rfl) ?_ ((e2.symm.trans e5).trans (chain_take (b (q + 1))))).1
    rw [n2, List.length_take, termsAt_length]; omega
  rw [e1] at hfit
  have := Gv.tele (q := fun _ => g₂) hfit R (n1.trans n2.symm) hc h
  rw [up_eq, Tree.lift_zero, n1, ← e1, e6] at this
  rw [show (r.types.getD 0 default).params = r.params by rw [t0']; exact p0, show ((r.types.getD 0 default).type.instL r.params (selfLevels r.params)) = _ from Tree.instL_self _ _]
  exact this

end Soulgem.R.Blk
