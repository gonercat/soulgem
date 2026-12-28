module

public import Soulgem.Checker.Blocks.RecGroup
public import Soulgem.Checker.Blocks.BlkSplits
public import Soulgem.Checker.Blocks.RecNum
public import Soulgem.Checker.Blocks.RecSmall
public import Soulgem.Checker.Blocks.BlkConds

@[expose] public section

namespace Soulgem

theorem Tree.ownApp_levels {ps : List Name} {np : Nat} (S : Name) (d : Nat) : (Tree.ownApp S ps np d).levelsIn ps := by
  refine Tree.levelsIn_apps ?_ fun a ha => ?_
  · simp only [Tree.levelsIn, List.all_map, List.all_eq_true]
    exact fun p hp => by simpa [RawLevel.levelsIn] using hp
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; rfl

namespace DSkel

variable {S : DSkel} {Φ : Table} {b : RawBlock}

theorem baseAt_own (hl : S.own.length = b.types.length) {i : Nat} (hi : i < S.np + S.own.length) :
    S.baseAt b (selfLevels b.params) S.np i = ownPut (b.types.map (·.name)) b.params S.np i := by
  rw [baseAt, ownPut, List.length_map]
  split
  · next h =>
    have h' : b.types.length - 1 - i < b.types.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h', Option.map_some, Option.getD_some, Tree.ownApp, varsAt, Nat.zero_add]
  · next h =>
    rw [argsAt_varsAt (by omega)]
    congr 1; omega

theorem group_params (h : S.InstsOK Φ b) {g : Nat} {J : DInst} (hJ : S.insts[g]? = some J) :
    (S.groupAt Φ b (selfLevels b.params) S.np (g + 1)).params = J.params.map (·.put (ownPut (b.types.map (·.name)) b.params S.np) 0) := by
  simp only [groupAt, hJ]
  refine List.map_congr_left fun t ht => ?_
  rw [Tree.instL_self]
  exact Tree.put_congr fun i hi => baseAt_own h.own ((h.params J (List.mem_of_getElem? hJ) t ht).2 i hi)

theorem group_levels {g : Nat} {J : DInst} (hJ : S.insts[g]? = some J) (D : Nat) : (S.groupAt Φ b (selfLevels b.params) D (g + 1)).levels = J.levels := by
  simp only [groupAt, hJ]
  exact (List.map_congr_left fun u _ => RawLevel.subst_self b.params u).trans (List.map_id _)

end DSkel

namespace R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l : Loc} {k x : Nat} {s : Stmt} {F : Prop} {b : Nat → Nat}
  {q : Nat} {r : RawBlock}

def nextSame (g t e : Exp) : Stmt :=
  need (L .bs (&99) ≺ C 160 ⋏ L .xg (L .bs (&99)) ≐ cell g t ⋏ L .xe (L .bs (&99)) ≐ .shl 32 e ⊞ #3) ;; 99 ≔ &99 ⊞ #1

omit [Stat B] [Need B] in
theorem Shows.nextSame (N : Naming) [CmpHost N B] (hI : Inv m G B) (hk : k ≤ 99) {g t e : Exp} {gv tv ev : Nat} {f : Frm} (hf : FrmAt m G ev f)
    (hg : g.eval m l = gv) (ht : t.eval m l = tv) (he : e.eval m l = ev) (g32 : gv < 2 ^ 32) (t32 : tv < 2 ^ 32) (e32 : ev < 2 ^ 32) :
    Shows P m k (nextSame g t e) l (∃ gg tt, G.term gv = some gg ∧ G.term tv = some tt ∧ gg.put f.raw 0 = tt) := by
  refine fun n => wp_seq (wp_need fun ⟨h1, h2, h3⟩ => wp_set ⟨rfl, .set hk, ?_⟩)
  simp only [Cnd.holds, Exp.eval, cell, hg, ht, he] at h1 h2 h3
  obtain ⟨-, gg, tt, f', e1, e2, e3, e4, -⟩ := (CmpHost.rows (N := N) hI.tabs).row _ h1
  generalize rd m .bs (l 99) = p at *
  generalize rd m .xg p = a at *
  generalize rd m .xe p = w at *
  rw [show a / 2 ^ 32 = gv by omega] at e1
  rw [show a % 2 ^ 32 = tv by omega] at e2
  rw [show w / 2 ^ 32 = ev by omega] at e3
  rw [show w % 4 = 3 by omega, show w / 4 % 2 ^ 15 = 0 by omega, show w / 2 ^ 17 % 2 ^ 15 = 0 by omega] at e4
  rw [← hf.inj e3] at e4
  exact ⟨gg, tt, e1, e2, Frm.Says.raw e4 (by decide)⟩

def putArgsP (x : Nat) (w z n e : Exp) : Stmt :=
  x ≔ w ;; upto (x + 1) n (need (L .nd (&x) ≺ #(2 ^ 62)) ;; nextSame (L .bs (z ⊞ (n ⊟ #1 ⊟ &(x + 1)))) (argE (L .nd (&x))) e ;; x ≔ fnE (L .nd (&x)))

omit [Stat B] [Need B] in
theorem Shows.putArgs (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {w z n e : Exp} {zv nv ev : Nat} {W : Tree} {f : Frm}
    (hx : x + 2 ≤ 99) (hf : FrmAt m G ev f) (hW : G.term (w.eval m l) = some W) (hz : Val m x l z zv) (hn : Val m x l n nv) (he : Val m x l e ev)
    (z32 : zv < 2 ^ 32) (n32 : nv < 2 ^ 32) (e32 : ev < 2 ^ 32)
    (h : ∀ l' c, Below x l l' → G.term (l' x) = some c → W = c.apps (((List.range nv).map fun i => tmAt G.term (b (zv + i))).map (·.put f.raw 0)) → Shows P m x s l' F) :
    Shows P m x (putArgsP x w z n e ;; s) l F := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine fun fu => wp_seq (wp_seq (wp_set (wp_upto (k := nv) (fun j l' => Below x l l' ∧ ∃ c, G.term (l' x) = some c ∧
    W = Tree.apps c (((List.range j).map fun i => tmAt G.term (b (zv + (nv - j + i)))).map (·.put f.raw 0))) ?_ (by omega) (fun j l' h _ => hn l' h.1) ?_ ?_)))
  · exact ⟨.trans (.set (Nat.le_refl _)) (.set (by omega)), W, by simpa [set] using hW, rfl⟩
  · rintro fu' - j hj l' ⟨La, c, h1, h2⟩ hi
    refine wp_seq (wp_need fun g => ?_)
    obtain ⟨u, a, rfl, a1, a2⟩ := app_of hI h1 g
    have eg : (L .bs (z ⊞ (n ⊟ #1 ⊟ &(x + 1))) : Exp).eval m l' = b (zv + (nv - (j + 1))) := by
      simp only [Exp.eval, hz l' La, hn l' La, hi, hb]; congr 1; omega
    refine wp_seq (wp_mono (Shows.nextSame (P := P) N hI (by omega : x + 2 ≤ 99) hf eg (show (argE (L .nd (&x)) : Exp).eval m l' = argOf (rd m .nd (l' x)) by
      simp only [argE, Exp.eval]; rfl) (he l' La) (b32 _) (Nat.lt_trans (hI.terms _ _ a2).id (by decide)) e32 fu') ?_)
    rintro _ l2 ⟨rfl, L2, gg, tt, r1, r2, r3⟩
    cases a2.symm.trans r2
    refine wp_set ⟨rfl, ?_, ?_, u, ?_, ?_⟩
    · simp only [set, show x + 1 ≠ x by omega, ite_false]; exact (L2 _ (by omega)).trans hi
    · exact La.trans ((L2.mono (by omega)).trans (.trans (.set (Nat.le_refl _)) (.set (by omega))))
    · simp only [set, show x ≠ x + 1 by omega, ite_false, ite_true, fnE, Exp.eval, L2 x (by omega)]; exact a1
    · rw [h2, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Tree.apps, List.foldl_cons, Nat.add_zero]
      rw [show tmAt G.term (b (zv + (nv - (j + 1)))) = gg by simp [tmAt, r1], r3]
      refine congrArg (List.foldl _ _) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply]
      rw [show nv - (j + 1) + (i + 1) = nv - j + i by omega]
  · rintro l' ⟨La, c, h1, h2⟩ -
    refine wp_mono (h l' c La h1 (by simpa only [Nat.sub_self, Nat.zero_add] using h2) fu) ?_
    rintro _ l2 ⟨rfl, L2, w⟩
    exact ⟨rfl, La.trans L2, w⟩

def rowE (q : Exp) : Exp := at' (at' q 4) 11

def ownHeadP (x : Nat) (q cv : Exp) : Stmt :=
  need (at' q 14 ⊞ at' q 1 ≺ #(2 ^ 32) ⋏ .not (cv ≐ #(2 ^ 31))) ;; levelsP x (at' q 15) (gcE (rowE q) 5) ;; varsP x (at' q 14) (at' q 1) ;;
    ownsP x (at' q 14) (at' q 1) (at' q 3) (at' q 4) (at' q 15) ;; putsP x (at' q 13) (at' q 3) (at' q 14) (at' q 1) ;;
    termP (L .bs (at' q 14 ⊞ at' q 1)) ;; constP cv (gcE (rowE q) 0) (at' q 15)

structure OwnHead (m : Mem) (G : Ghost) (b : Nat → Nat) (q : Nat) (r : RawBlock) (cv : Nat) : Prop where
  frm : ∃ f, FrmAt m G (b (q + 13)) f ∧ f.raw = ownPut (r.types.map (·.name)) r.params (b (q + 1))
  first : G.term (b (b (q + 14) + b (q + 1))) = some (Tree.ownApp (r.types.getD 0 default).name r.params (b (q + 1)) (b (q + 1)))
  const : G.term cv = some (.const (r.types.getD 0 default).name (selfLevels r.params))
  ne : cv ≠ 2 ^ 31

omit [Stat B] [Need B] in
theorem ownHeadP_ok (N : Naming) [CmpHost N B] {fl : File} [H : FileHost B M fl] [CH : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {eq ec : Exp} {cv : Nat}
    (hq : Val m x l eq q) (q41 : q < 2 ^ 40) (hc : Val m x l ec cv)
    (hR : RowsOf M r (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4)))) :
    Shows P m x (ownHeadP x eq ec) l (OwnHead m G b q r cv) := by
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hT .dw (by decide)
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have at0 := fun i hi => hq.at_ hb (by omega) i hi
  have v0 : Val m x l (rowE eq) (typeRow b (b (q + 4)) 0) := by
    have := (at0 4 (by decide)).at_ hb (by have := b32 (q + 4); omega) 11
    rwa [show b (b (q + 4) + 11) = typeRow b (b (q + 4)) 0 from rfl] at this
  have h0 := hR.type_get hR.pos
  have t0 : r.types.getD 0 default = typeOf M (typeRow b (b (q + 4)) 0) := by rw [List.getD_eq_getElem?_getD, h0]; rfl
  refine .need' fun ⟨g1, g2⟩ => ?_
  have z32 : b (q + 14) + b (q + 1) < 2 ^ 32 := by
    have g1 : (Blk.at' eq 14 ⊞ Blk.at' eq 1).eval m l < 2 ^ 32 := g1
    rwa [((at0 14 (by decide)).add (at0 1 (by decide)) (by have := b32 (q + 14); have := b32 (q + 1); omega)).now] at g1
  have g2 : cv ≠ 2 ^ 31 := fun e => g2 (hc.now.trans e)
  refine .seq (levelsP_ok (H := CH) hT dw (at0 15 (by decide)) (v0.gc 5) (b32 _) (rd_lt m .gc _)) fun l2 L2 h2 => ?_
  refine .seq (varsP_ok N hI hb ((at0 14 (by decide)).on L2 (Nat.le_refl _)) ((at0 1 (by decide)).on L2 (Nat.le_refl _)) (b32 _) (b32 _)) fun l3 L3 h3 => ?_
  have L3' := L2.trans L3
  have on3 : ∀ i (hi : i < 16), Val m x l3 (Blk.at' eq i) (b (q + i)) := fun i hi => (at0 i hi).on L3' (Nat.le_refl _)
  have lv : ∀ us, G.list (b (q + 15)) = some us → us = r.params.map .param := fun us hu => by rw [(rows_params hR).1, h2 us hu, gc]
  refine .seq (ownsP_ok (M := M) (qs := r.params) N hI hb (on3 14 (by decide)) (on3 1 (by decide)) (on3 3 (by decide)) (on3 4 (by decide)) (on3 15 (by decide))
    (b32 _) (b32 _) (b32 _) (b32 _) h3 lv fun s hs => ?_) fun l4 L4 h4 => ?_
  · rw [gc]; exact H.name hT (hR.typeWf s hs).name
  have L4' := L3'.trans L4
  have on4 : ∀ i (hi : i < 16), Val m x l4 (Blk.at' eq i) (b (q + i)) := fun i hi => (at0 i hi).on L4' (Nat.le_refl _)
  refine .seq (putsP_ok N hI hb (on4 13 (by decide)) (on4 14 (by decide)) (on4 1 (by decide)) (on4 3 (by decide)) (b32 _) z32 (b32 _)) fun l5 L5 h5 => ?_
  have L5' := L4'.trans L5
  have on5 : ∀ {e v}, Val m x l e v → e.eval m l5 = v := fun h => h l5 L5'
  refine .term N hI fun u hu => ?_
  rw [on5 (((at0 14 (by decide)).add (at0 1 (by decide)) (by omega)).cell hb)] at hu
  refine (constP_ok N hI (on5 hc) (on5 (v0.gc 0)) (on5 (at0 15 (by decide)))).weaken fun ⟨S, us, k1, k2, k3⟩ => ⟨?_, ?_, ?_, g2⟩
  · obtain ⟨f, F, ⟨g, hw⟩, hk, hs, hm⟩ := h5
    have hl : (r.types.map (·.name)).length = b (q + 3) := by rw [List.length_map, hR.length]
    refine ⟨f, F, (raw_puts (T := G.term) (b := b) hw hk hs hm).trans (hl ▸ typesPut_own fun s hs => ?_)⟩
    rw [hl] at hs
    rw [h4 s hs]
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hR.type_get hs]; rfl
  · have := h4 0 hR.pos
    rw [Nat.add_zero, tmAt, hu, Option.getD_some] at this
    rw [hu, this, t0]; rfl
  · rw [gc] at k2
    cases (H.name hT (hR.typeWf 0 hR.pos).name).symm.trans k2
    rw [k1, lv us k3, t0]; rfl

theorem OwnHead.group {S : DSkel} {cv : Nat} {A : Tree} {ps : List Name} (h : OwnHead m G b q r cv) (hn : S.np = b (q + 1)) (hs : r.params ⊆ ps)
    (ht : Φ.typeOf (r.types.getD 0 default).name = some (r.params, A)) : GroupKnown Φ G S r ps 0 (b (b (q + 14) + b (q + 1))) cv (b (q + 1)) where
  count := by simp [DSkel.groupAt, varsAt, hn]
  head := ⟨(r.types.getD 0 default).name, h.first.trans (congrArg some (by simp only [DSkel.groupAt, varsAt, Tree.ownApp, selfLevels, hn, Nat.zero_add]))⟩
  const := ⟨_, A, h.const, ht⟩
  ne := h.ne
  levels := by
    refine Tree.levelsIn_apps ?_ fun a ha => ?_
    · simp only [DSkel.groupAt, Tree.levelsIn, List.all_map, List.all_eq_true]
      exact fun p hp => by simpa [RawLevel.levelsIn] using hs hp
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; rfl

def instHeadP (x : Nat) (J w e : Exp) : Stmt :=
  need (.not (L .bs J ≐ #(2 ^ 31))) ;; termP w ;; putArgsP x w (at' J 2) (at' J 1) e ;; need (&x ≐ L .bs J)

theorem instHeadP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {S : DSkel} {eJ ew ee : Exp} {J wv ev g : Nat} {f : Frm} {ps : List Name}
    {us : List RawLevel} {c : Name} {ls : List RawLevel} {v : RawLevel} {r' : RawBlock}
    (hx : x + 2 ≤ 99) (hJ : Val m x l eJ J) (J41 : J < 2 ^ 40) (hw : Val m x l ew wv) (he : Val m x l ee ev) (e32 : ev < 2 ^ 32) (hf : FrmAt m G ev f)
    (raw : f.raw = ownPut (r.types.map (·.name)) r.params S.np) (hS : S.InstsOK Φ r) (hg : S.insts[g]? = some (instAt G.term b J))
    (C : ContOk Φ r.params us G.term b J v c ls r') (hs : r.params ⊆ ps)
    (lev : ((Tree.const .anonymous (instAt G.term b J).levels).apps (instAt G.term b J).params).levelsIn r.params) :
    Shows P m x (instHeadP x eJ ew ee) l (GroupKnown Φ G S r ps (g + 1) wv (b J) (b (J + 1))) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .need' fun g1 => .term N hI fun W hW => ?_
  have g1 : b J ≠ 2 ^ 31 := fun e => g1 ((hJ.cell hb).now.trans e)
  rw [hw.now] at hW
  refine .putArgs N hI hb hx hf (hw.now ▸ hW) (hJ.at_ hb (by omega) 2) (hJ.at_ hb (by omega) 1) he (b32 _) (b32 _) e32 fun l1 c' L1 h1 h2 => .need fun h3 => ?_
  have h3 : l1 x = b J := (show l1 x = (L .bs eJ).eval m l1 from h3).trans ((hJ.cell hb) l1 L1)
  rw [h3, C.head] at h1; cases h1
  have e1 : (instAt G.term b J).head = c := by rw [instAt, C.head]
  have e2 : (instAt G.term b J).levels = ls := by rw [instAt, C.head]
  have e3 : recordOf Φ r c = r' := by rw [recordOf, C.decl]
  have hrec : S.record Φ r (g + 1) = r' := by rw [DSkel.record, hg]; show recordOf Φ r _ = _; rw [e1, e3]
  obtain ⟨A, hA⟩ := C.stated
  have ep := S.group_params hS hg
  have el := S.group_levels (Φ := Φ) (b := r) hg S.np
  have l1 := Tree.levelsIn_args lev
  refine ⟨?_, ⟨c, ?_⟩, ⟨c, A, ?_, by rw [hrec]; exact hA⟩, g1, ?_⟩
  · rw [ep]; simp [instAt]
  · rw [hW, h2, ep, el, e2, raw]; rfl
  · rw [C.head, el, e2]
  · rw [ep, el]
    refine Tree.levelsIn_mono hs (Tree.levelsIn_apps l1.1 fun a ha => ?_)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    refine Tree.levelsIn_put (fun i => ?_) (l1.2 t ht) 0
    rw [ownPut]; split
    · exact Tree.ownApp_levels _ _
    · rfl

end R.Blk

end Soulgem
