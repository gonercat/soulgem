module

public import Soulgem.Checker.Blocks.BlkSplits
public import Soulgem.Checker.Blocks.BlkHere

@[expose] public section

namespace Soulgem.R.Blk

variable {Φ : Table} {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l l' : Loc} {k x y I : Nat} {b : Nat → Nat} {e e' : Exp}
  {F : Prop} {s : Stmt} {ps : List Name} {us : List RawLevel}

def recTypeP (x : Nat) (e : Exp) : Stmt :=
  let c := &(x + 3)
  x + 4 ≔ at' c 11 ;; need (gcE (&(x + 4)) 9 ≐ at' c 1 ⋏ belowE (gcE (&(x + 4)) 6) #0) ;;
    constP (at' c 13) (gcE (&(x + 4)) 0) (.low 27 (&x)) ;; dropP (x + 5) (gcE (&(x + 4)) 6) (at' e 1) ;; need (&(x + 5) ≐ at' c 12) ;;
    dropP (x + 6) (&(x + 5)) (at' c 1) ;; need (nodeE (&(x + 6)) 49)

def recSortP (x : Nat) (e q : Exp) : Stmt :=
  x ≔ at' e 4 ;; x + 1 ≔ at' e 9 ;; need (&(x + 1) ≺ C 161 ⋏ L .we (.shl 3 (&(x + 1)) ⊞ #4) ≐ me ⋏ L .we (.shl 3 (&(x + 1)) ⊞ #5) ≐ L .bs e) ;;
    dropP (x + 2) (at' (&x) 12) (at' (&x) 1) ;; need (nodeE (&(x + 2)) 49 ⋏ nodeE (at' q 5) 49) ;; rowP (at' (&x) 14) (&(x + 2)) (at' q 5) (&(x + 1))

def contP (x : Nat) (e q : Exp) : Stmt :=
  need (.not (L .bs e ≐ #(2 ^ 31)) ⋏ nodeE (L .bs e) 50) ;; x ≔ L .nd (L .bs e) ;; linkP (x + 1) (idxE (&x)) (at' e 3) (at' e 4) ;; splitsP (x + 1) e ;;
    x + 1 ≔ L .bs (at' e 4 ⊞ #11) ;; need (L .dw (.low 27 (&x)) ≐ L .dw (gcE (&(x + 1)) 5)) ;;
    forP (x + 2) (at' e 3) (x + 3 ≔ nth (at' e 4) (&(x + 2)) ;; recTypeP x e) ;; recSortP (x + 2) e q

def contsP : Stmt := forP 1 (at' (&0) 6) (2 ≔ nth (at' (&0) 7) (&1) ;; need (&2 ≺ #(2 ^ 32)) ;; contP 3 (&2) (&0))

theorem stated_first {r : RawBlock} {c : Name} {t : IndType} (hd : Φ.decl c = some (.block r)) (h0 : r.types[0]? = some t) (hn : t.name = c) :
    Φ.typeOf c = some (r.params, t.type) := by
  obtain ⟨ts, ht⟩ : ∃ ts, r.types = t :: ts := by
    cases h : r.types with
    | nil => rw [h] at h0; cases h0
    | cons a ts => rw [h] at h0; cases h0; exact ⟨ts, rfl⟩
  have hc : Φ.home c = c := Φ.home_of_declares hd (List.mem_append_left _ (List.mem_append_left _ (by rw [ht, ← hn]; exact .head _)))
  rw [Table.typeOf, hc, hd]
  simp [RawBlock.members, ht, hn, RawBlock.params]

theorem sort_node (hI : Inv m G B) {t : Nat} {tt : Tree} (h : G.term t = some tt) (hk : rd m .nd t / 2 ^ 58 = 49) : ∃ lv, tt = .sort lv := by
  cases (hI.terms _ _ h).node <;> first | exact ⟨_, rfl⟩ | omega

theorem spelt_level {l l' : RawLevel} (h : Spelt (.sort l) (.sort l')) : LevelEq l l' := by
  cases h with
  | refl => exact fun _ => rfl
  | sort h => exact h

def TypeRec (T : Nat → Option Tree) (b : Nat → Nat) (r : RawBlock) (ls : List RawLevel) (c : Nat) (t : IndType) : Prop :=
  t.params = r.params ∧ t.nindices = b (c + 1) ∧ T (b (c + 13)) = some (.const t.name ls) ∧ T (b (c + 12)) = some (r.rest t.type) ∧
    (r.rest t.type).atoms = ∅ ∧ (∀ i, (r.rest t.type).reads i → i < r.nparams) ∧ ∃ f l, ((t.type.cut r.nparams).bind fun x => x.2.cut t.nindices) = some (f, .sort l)

theorem recTypeP_ok (N : Naming) [CmpHost N B] {fl : File} [H : FileHost B M fl] [CH : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
    {j s c nd : Nat} {r : RawBlock} {ls : List RawLevel} (R : Ready Φ m M G b j r) (hs : s < b (j + 3)) (hj : j < 2 ^ 32) (hc : c = b (j + 4) + 16 * s)
    (he : Val m (x + 4) l e j) (h0 : l x = nd) (h3 : l (x + 3) = c) (hl : G.list (nd % 2 ^ 27) = some ls) :
    Shows P m (x + 4) (recTypeP x e) l (TypeRec G.term b r ls c (typeOf M (typeRow b (b (j + 4)) s))) := by
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hT .dw (by decide)
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have g32 : ∀ j i, gcAt m j i < 2 ^ 32 := fun j i => rd_lt m .gc _
  have c41 : c < 2 ^ 41 := by have := b32 (j + 4); have := b32 (j + 3); omega
  have W := R.rows.typeWf s hs
  have eS : typeRow b (b (j + 4)) s = b (c + 11) := by rw [typeRow, hc]
  rw [eS] at W ⊢
  have vc : Val m (x + 4) l (&(x + 3)) c := .loc h3 (by omega)
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => ?_
  rw [(vc.at_ hb c41 11).now] at e1
  have up : ∀ {e v}, Val m (x + 4) l e v → Val m (x + 5) l1 e v := fun h => (h.on L1 (Nat.le_refl _)).up (Nat.le_succ _)
  have vr : Val m (x + 5) l1 (&(x + 4)) (b (c + 11)) := .loc e1 (by omega)
  refine .need' fun ⟨h6, h7⟩ => ?_
  have h6 : _ = _ := h6
  rw [(vr.gc 9).now, ((up vc).at_ hb c41 1).now, gc] at h6
  have ht : G.term (gcAt M (b (c + 11)) 6) = some (treeOf M (gcAt M (b (c + 11)) 6)) := H.term hT W.type
  have low : ∀ i, (treeOf M (gcAt M (b (c + 11)) 6)).reads i → i < 0 := belowE_ok hI ((vr.gc 6).now.trans (gc _ _)) rfl ht h7
  have vn : Val m (x + 5) l1 (.low 27 (&x)) (nd % 2 ^ 27) := fun l' L => by
    have h : (&x).eval m l' = nd := (up (.loc h0 (by omega) : Val m (x + 4) l (&x) nd)) _ L
    show (&x).eval m l' % 2 ^ 27 = _; rw [h]
  refine .seq (constP_ok N hI ((up vc).at_ hb c41 13).now (vr.gc 0).now vn.now) fun l3 L3 h8 => ?_
  have on3 : ∀ {e v}, Val m (x + 5) l1 e v → Val m (x + 5) l3 e v := fun h => h.on L3 (Nat.le_refl _)
  refine .drop hI (Nat.le_refl _) ((on3 (vr.gc 6)).now.trans (gc _ _)) ht (on3 ((up he).at_ hb (by omega) 1)) (b32 _) fun l4 u g L4 hu cut => .need' fun h9 => ?_
  have on4 : ∀ {e v}, Val m (x + 5) l1 e v → Val m (x + 5) l4 e v := fun h => (on3 h).on L4 (Nat.le_refl _)
  have h9 : _ = _ := h9
  rw [(on4 ((up vc).at_ hb c41 12)).now] at h9
  have h9 : l4 (x + 5) = b (c + 12) := h9
  refine .drop hI (Nat.le_refl _) rfl hu ((on4 ((up vc).at_ hb c41 1)).up (Nat.le_succ _)) (b32 _) fun l5 u' g' L5 hu' cut' => .need fun h10 => ?_
  obtain ⟨t', h11, h12⟩ := nodeE_ok N hI rfl (by decide) h10
  obtain ⟨S, us, k1, k2, k3⟩ := h8
  cases hl.symm.trans k3
  rw [gc] at k2
  cases (H.name hT W.name).symm.trans k2
  have hrest : r.rest (treeOf M (gcAt M (b (c + 11)) 6)) = u := by rw [RawBlock.rest, R.nparams, cut]; rfl
  obtain ⟨a1, a2⟩ := cut_facts cut
  refine ⟨?_, h6, k1, ?_, ?_, ?_, ?_⟩
  · exact (filled_params (H.passed.filled _ _ (Φ.mem_of_decl R.decl))).1 _ (List.mem_of_getElem? (eS ▸ R.rows.type_get hs))
  · exact (h9 ▸ hu).trans (congrArg some hrest.symm)
  · exact hrest ▸ a1 (CH.atoms hT ht)
  · intro i hi
    have := a2 0 low i (hrest ▸ hi)
    rw [R.nparams]; omega
  · obtain ⟨lv, rfl⟩ := sort_node hI hu' h12
    refine ⟨g', lv, ?_⟩
    show ((treeOf M (gcAt M (b (c + 11)) 6)).cut r.nparams).bind _ = _
    rw [R.nparams, cut]; exact (congrArg (fun n => u.cut n) h6).trans cut'

theorem recSortP_ok (N : Naming) [CmpHost N B] [NameHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us))
    {j q : Nat} {c : Name} {ls : List RawLevel} {r : RawBlock} {t : IndType} (hj : j < 2 ^ 32) (hq : q < 2 ^ 41) (he : Val m x l e j) (hq' : Val m x l e' q)
    (h0 : b j ≠ 2 ^ 31) (hh : G.term (b j) = some (.const c ls)) (hs : ∃ A, Φ.typeOf c = some (r.params, A)) (hT : TypeRec G.term b r ls (b (j + 4)) t) :
    Shows P m x (recSortP x e e') l (∃ (f : Tree) (lv : RawLevel), ((t.type.cut r.nparams).bind fun x => x.2.cut t.nindices) = some (f, .sort lv) ∧
      LevelEq (lv.subst t.params (ls.map (·.subst ps us))) ((lvAt G.term (b (q + 5))).subst ps us)) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  obtain ⟨T1, T2, -, T4, -, -, f, lv, T7⟩ := hT
  obtain ⟨⟨g₀, w⟩, c1, c2⟩ := Option.bind_eq_some_iff.mp T7
  rw [show r.rest t.type = w by rw [RawBlock.rest, c1]; rfl] at T4
  have c2 : w.cut t.nindices = some (f, .sort lv) := c2
  have c41 : b (j + 4) < 2 ^ 41 := by have := b32 (j + 4); omega
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .need' fun ⟨g1, g2, g3⟩ => ?_
  have L2' : Below x l l2 := L1.trans (L2.mono (by omega))
  rw [(he.at_ hb (by omega) 4).now] at e1
  have e2 : l2 (x + 1) = b (j + 9) := e2.trans ((he.at_ hb (by omega) 9).on L1 (Nat.le_refl _)).now
  have vc : Val m (x + 1 + 1) l2 (&x) (b (j + 4)) := .loc ((L2 x (by omega)).trans e1) (by omega)
  have vE : Val m (x + 1 + 1) l2 (&(x + 1)) (b (j + 9)) := .loc e2 (by omega)
  have ad : ∀ i < 8, (L .we (.shl 3 (&(x + 1)) ⊞ #i)).eval m l2 = fcell m (b (j + 9)) i := fun i hi => by
    have := b32 (j + 9)
    simp only [Exp.eval, e2]; congr 1; omega
  have g1 : b (j + 9) < rd m .gl 161 := e2 ▸ g1
  have g2 : fcell m (b (j + 9)) 4 = rd m .gl 9 := (ad 4 (by decide)).symm.trans g2
  have g3 : fcell m (b (j + 9)) 5 = b j := (ad 5 (by decide)).symm.trans (Eq.trans g3 ((he.cell hb).on L2' (Nat.le_refl _)).now)
  obtain ⟨fr, F, -, -, F'⟩ := (CmpHost.rows (N := N) hI.tabs).frm _ g1
  refine .drop hI (Nat.le_refl _) (vc.at_ hb c41 12).now T4 (vc.at_ hb c41 1) (b32 _) fun l3 u g L3 hu cut => .need' fun ⟨h7, h8⟩ => ?_
  rw [T2, cut] at c2
  cases c2
  have vq5 : (Blk.at' e' 5).eval m l3 = b (q + 5) := ((hq'.at_ hb hq 5).on (L2'.trans (L3.mono (by omega))) (Nat.le_refl _)).now
  obtain ⟨t5, h9', h10⟩ := nodeE_ok N hI vq5 (by decide) h8
  obtain ⟨v, rfl⟩ := sort_node hI h9' h10
  refine .row N hI rfl vq5 ((vE.on L3 (Nat.le_refl _)).now) (Nat.lt_trans (hI.terms _ _ hu).id (by decide)) (b32 _) (b32 _) fun f' F2 _ sp => ⟨f, lv, ?_, ?_⟩
  · exact T7
  rw [← F.inj F2] at sp
  have i0 := F.inst₀
  rw [g2, h9, hi] at i0
  obtain ⟨e1', e2'⟩ := Prod.mk.inj (Option.some.inj i0)
  rw [g3, ← e1', ← e2'] at F'
  obtain ⟨F', -⟩ | ⟨-, a3, c', ls', a4, a5, a6, a7⟩ := F'
  · exact (h0 F').elim
  rw [hh] at a4; cases a4
  have nm : G.name (idxOf (rd m .nd (b j))) = some c := by cases (hI.terms _ _ hh).node with | const _ h _ => exact h
  obtain ⟨A, hA⟩ := hs
  have a5 : fr.ps = r.params := a5.trans (NameHost.params (N := N) hI.tabs nm a3 hA)
  have sp : Spelt (.sort (lv.subst fr.ps fr.us)) (.sort (v.subst fr.ps₀ fr.us₀)) := by
    have h1 : tmAt G.term ((&(x + 1 + 1)).eval m l3) = .sort lv := by rw [tmAt, show G.term ((&(x + 1 + 1)).eval m l3) = _ from hu]; rfl
    have h2 : tmAt G.term (b (q + 5)) = .sort v := by rw [tmAt, h9']; rfl
    rw [h2, h1] at sp; exact sp
  rw [T1, ← a5]
  rw [← e1', ← e2'] at sp
  have hv : lvAt G.term (b (q + 5)) = v := by rw [lvAt, h9']
  rw [hv]
  exact fun lv' => (LevelEq.subst a7 lv lv').trans (spelt_level sp lv')

theorem contP_ok (N : Naming) [CmpHost N B] [NameHost N B] {fl : File} [H : FileHost B M fl] [CH : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
    (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us)) {j q : Nat} (hj : j < 2 ^ 32) (hq : q < 2 ^ 41) (he : Val m x l e j) (hq' : Val m x l e' q) :
    Shows P m x (contP x e e') l ((∃ h ls, G.term (b j) = some (.const (nameOf M h) ls) ∧ LinkOk b Φ M h (b (j + 3)) (b (j + 4))) ∧
      ∃ c ls r, ContOk Φ ps us G.term b j (lvAt G.term (b (q + 5))) c ls r) := by
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hT .dw (by decide)
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have n3 := b32 (j + 3); have n4 := b32 (j + 4)
  refine .need' fun ⟨g0, g1⟩ => ?_
  have hj0 : (L .bs e).eval m l = b j := (he.cell hb).now
  have g0 : b j ≠ 2 ^ 31 := hj0 ▸ g0
  obtain ⟨tt, hh, hk⟩ := nodeE_ok N hI hj0 (by decide) g1
  obtain ⟨c, ls, rfl⟩ : ∃ c ls, tt = .const c ls := by cases (hI.terms _ _ hh).node <;> first | exact ⟨_, _, rfl⟩ | omega
  obtain ⟨nm, hl⟩ : G.name (idxOf (rd m .nd (b j))) = some c ∧ G.list (rd m .nd (b j) % 2 ^ 27) = some ls := by
    cases (hI.terms _ _ hh).node with | const _ h1 h2 => exact ⟨h1, h2⟩
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => ?_
  have e1 : l1 x = rd m .nd (b j) := e1.trans (congrArg (rd m .nd) hj0)
  have at1 : ∀ i (hi : i < 16), Val m (x + 1) l1 (Blk.at' e i) (b (j + i)) := fun i hi => ((he.at_ hb (by omega) i hi).on L1 (Nat.le_refl _)).up (Nat.le_succ x)
  have he1 : Val m (x + 1) l1 e j := (he.on L1 (Nat.le_refl _)).up (Nat.le_succ x)
  have vn : Val m (x + 1) l1 (&x) (rd m .nd (b j)) := .loc e1 (by omega)
  have vi : Val m (x + 1) l1 (idxE (&x)) (idxOf (rd m .nd (b j))) := fun l' L => by
    have := vn l' L
    simp only [idxE, Exp.eval] at this ⊢; rw [this]; rfl
  refine .seq (linkP_ok hT hb (Nat.le_refl _) vi (at1 3 (by decide)) (at1 4 (by decide)) n3) fun l2 L2 h2 => ?_
  refine .seq (splitsP_ok N hI hb hj (he1.on L2 (Nat.le_refl _)) h2) fun l3 L3 ⟨r, R, h3⟩ => ?_
  obtain ⟨i0, -⟩ := h2
  have L3' := L2.trans L3
  refine .let_ (Nat.le_refl _) fun l4 L4 e4 => .need' fun g4 => ?_
  have e4 : l4 (x + 1) = typeRow b (b (j + 4)) 0 := by
    rw [e4, ((((at1 4 (by decide)).on L3' (Nat.le_refl _)).add .lit (by omega)).cell hb).now, typeRow]
  have L4' := L3'.trans L4
  have L : Below x l l4 := L1.trans (L4'.mono (Nat.le_succ x))
  have g4 : rd m .dw (rd m .nd (b j) % 2 ^ 27) = rd M .dw (gcAt M (typeRow b (b (j + 4)) 0) 5) := by
    have g4 : _ = _ := g4
    have a := ((vn.on L4' (Nat.le_refl _))).now
    have a' : (Exp.low 27 (&x)).eval m l4 = rd m .nd (b j) % 2 ^ 27 := by show (&x).eval m l4 % 2 ^ 27 = _; rw [a]
    simp only [Exp.eval] at g4 a'
    rw [a'] at g4
    rw [g4, ← dw, ← gc]
    exact congrArg (rd m .dw) ((gcE_eval _ _).trans (congrArg (gcAt m · 5) e4))
  have t0 := R.rows.type_get R.rows.pos
  have hc : (typeOf M (typeRow b (b (j + 4)) 0)).name = c := by
    have := H.name hT (R.rows.typeWf 0 R.rows.pos).name
    rw [i0, nm] at this
    exact (congrArg (nameOf M) i0).trans (Option.some.inj this).symm
  have hd : Φ.decl c = some (.block r) := by rw [← hc]; exact R.decl
  have st := stated_first hd t0 hc
  refine .seq (F := ∀ s < b (j + 3), TypeRec G.term b r ls (b (j + 4) + 16 * s) (typeOf M (typeRow b (b (j + 4)) s)))
    (.all (Nat.le_refl _) (((at1 3 (by decide)).on L4' (Nat.le_refl _)).up (Nat.le_succ _)) (by omega) fun s hs l5 L5 e5 => ?_) fun l5 L5 h5 => ?_
  · refine .let_ (Nat.le_refl _) fun l6 L6 e6 => ?_
    have e6 := e6.trans (((((at1 4 (by decide)).on (L4'.trans (L5.mono (by omega))) (Nat.le_refl _)).up (by omega : x + 1 ≤ x + 3)).nth (.loc e5 (by omega)) n4 (by omega))).now
    have L6' : Below (x + 1 + 1) l4 l6 := L5.trans (L6.mono (by omega))
    exact recTypeP_ok N hI hb R hs hj rfl ((he.on (L.trans (L6'.mono (by omega))) (Nat.le_refl _)).up (by omega))
      ((L6' x (by omega)).trans ((L4' x (by omega)).trans e1)) e6 hl
  have L5' : Below x l l5 := L.trans (L5.mono (by omega))
  refine .weaken (recSortP_ok N hI hb h9 hi hj hq ((he.on L5' (Nat.le_refl _)).up (by omega)) ((hq'.on L5' (Nat.le_refl _)).up (by omega)) g0 hh
    ⟨_, st⟩ (h5 0 R.rows.pos)) fun ⟨f, lv, k1, k2⟩ => ⟨⟨_, ls, hh.trans (by rw [← hc]; rfl), R.link⟩, c, ls, r, ?_⟩
  have tg : ∀ {s t}, r.types[s]? = some t → s < b (j + 3) ∧ t = typeOf M (typeRow b (b (j + 4)) s) := fun {s t} h => by
    have hs : s < b (j + 3) := R.rows.length ▸ (List.getElem?_eq_some_iff.mp h).1
    exact ⟨hs, Option.some.inj (h.symm.trans (R.rows.type_get hs))⟩
  refine ⟨hh, hd, ⟨_, st⟩, R.nparams, R.rows.length, ?_, ?_, ?_, ⟨0, _, f, lv, t0, k1, k2⟩⟩
  · rw [(rows_params R.rows).1, namesOf, items, List.length_map, List.length_map, List.length_range, ← g4]
    exact (CH.list hT hl).1
  · intro s t ht
    obtain ⟨hs, rfl⟩ := tg ht
    exact h5 s hs
  · intro s t i k ht hk
    obtain ⟨hs, rfl⟩ := tg ht
    rw [R.rows.ctorsOf hs, List.getElem?_map, Option.map_eq_some_iff] at hk
    obtain ⟨i', h7, rfl⟩ := hk
    obtain ⟨h8, h9⟩ := List.getElem?_eq_some_iff.mp h7
    rw [List.length_range] at h8
    simp only [List.getElem_range] at h9
    subst h9
    obtain ⟨k1, D, k2, k3, k4, -⟩ := h3 s hs i h8
    exact ⟨k1, h8, D, k2, k3, k4⟩

theorem contsP_ok (N : Naming) [CmpHost N B] [NameHost N B] {fl : File} [H : FileHost B M fl] [CH : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
    (h9 : rd m .gl 9 = I) (hi : G.inst I = some (ps, us)) {q : Nat} (hq : q < 2 ^ 41) (h0 : l 0 = q) :
    Shows P m 1 contsP l ((∀ g < b (q + 6), ∃ h ls, G.term (b (b (q + 7) + 16 * g)) = some (.const (nameOf M h) ls) ∧
        LinkOk b Φ M h (b (b (q + 7) + 16 * g + 3)) (b (b (q + 7) + 16 * g + 4))) ∧
      ∀ g < b (q + 6), ∃ c ls r, ContOk Φ ps us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have v0 : Val m 1 l (&0) q := .loc h0 (by omega)
  have b6 := b32 (q + 6)
  refine Shows.weaken (F := ∀ g < b (q + 6), _ ∧ _) ?_ fun h => ⟨fun g hg => (h g hg).1, fun g hg => (h g hg).2⟩
  refine .all (Nat.le_refl _) (v0.at_ hb hq 6) (by omega) fun g hg l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .need' fun h => ?_
  have e2 := e2.trans ((((v0.at_ hb hq 7).on L1 (Nat.le_refl _)).up (Nat.le_succ _)).nth (.loc e1 (by omega)) (b32 _) (by omega)).now
  have h : l2 2 < 2 ^ 32 := h
  exact .lower (contP_ok N hI hb h9 hi (e2 ▸ h) hq (.loc e2 (by omega)) ((v0.on (L1.trans (L2.mono (by omega))) (Nat.le_refl _)).up (by omega))) (by omega)

end Soulgem.R.Blk
