module

public import Soulgem.Checker.Blocks.BlkTerms

/-! A stored constructor type is a term `G` with the record's types at the parameters put for its first variables; `G`
does not name them. Cells of the block or listed instance `e`: 1 number of parameters, 3 number of types, 4 types, 11 12
length and start of a table of the subterms of all `G` (4 cells: term, places of its parts), 13 the frame that puts the
types, 14 the parameters as variables and then the types at the parameters, 15 the levels of the record. -/

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {k x y : Nat} {b : Nat → Nat} {e e' : Exp}
  {v v' : Nat} {F : Prop} {s : Stmt}

def olderC (j a : Exp) : Cnd := .not (L .ci a ≐ #0) ⋏ .not (j ≺ L .ci a)

def freeP (x : Nat) (n o j : Exp) : Stmt := listP x n o (need (olderC j (idxE (&(x + 3))))) (olderC j) .skip

abbrev FreeAt (Φ : Table) (T : Nat → Option Tree) (b : Nat → Nat) (h : Name) : (o i : Nat) → Prop := StepAt Tree.names (fun S => Φ.home S ≠ h) T b

theorem olderC_ok {M : Mem} [H : ContHost B M] (hT : Tabs.holds B m G) {ej ea : Exp} {j a : Nat} {S : Name} (h1 : ej.eval m l = j) (h2 : ea.eval m l = a)
    (hj : j < constCount M) (hd : (Φ.decl (nameOf M (gcAt M j 0))).isSome) (h : (olderC ej ea).holds m l) (hS : G.name a = some S) :
    Φ.home S ≠ nameOf M (gcAt M j 0) := by
  obtain ⟨g1, g2⟩ := h
  simp only [Cnd.holds, Exp.eval, h1, h2] at g1 g2
  exact H.old hT hS g1 (Nat.not_lt.mp g2) hj hd

theorem freeP_ok (N : Naming) [CmpHost N B] {M : Mem} [H : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {en eo ej : Exp} {n o j : Nat}
    (h1 : Val m x l en n) (h2 : Val m x l eo o) (h3 : Val m x l ej j) (hn : n < 2 ^ 32) (ho : o < 2 ^ 32) (hj : j < constCount M)
    (hd : (Φ.decl (nameOf M (gcAt M j 0))).isSome) : Shows P m x (freeP x en eo ej) l (∀ i < n, FreeAt Φ G.term b (nameOf M (gcAt M j 0)) o i) := by
  refine listP_ok N names_collects hI hb h1 h2 hn ho (fun i _ t l' S us Z _ hS => .need fun g _ a ha => ?_)
    (fun i _ t l' e S Z g hS _ a ha => ?_) fun i _ t l' tt _ ht _ c2 c3 c4 => .skip fun _ a ha => ?_
  · cases ha
    exact olderC_ok hI.tabs (h3 _ Z.below) (show _ = idxOf (rd m .nd t) by simp only [idxE, Exp.eval, Z.nd]; rfl) hj hd g hS
  · cases ha
    exact olderC_ok hI.tabs (h3 _ Z.below) rfl hj hd g hS
  · cases (hI.terms _ _ ht).node with
    | bvar | sort | nat | str | bytes => exact ha.elim
    | _ => omega

def varsP (x : Nat) (z np : Exp) : Stmt :=
  forP x np (x + 1 ≔ L .bs (z ⊞ &x) ;; need (nodeE (&(x + 1)) 48 ⋏ idxE (L .nd (&(x + 1))) ≐ np ⊟ #1 ⊟ &x))

theorem varsP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {z np : Nat} (h1 : Val m x l e z) (h2 : Val m x l e' np)
    (hz : z < 2 ^ 32) (hn : np < 2 ^ 32) : Shows P m x (varsP x e e') l (∀ i < np, G.term (b (z + i)) = some (.bvar (np - 1 - i))) := by
  refine .all (Nat.le_refl _) h2 (by omega) fun i hi l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .need fun ⟨g1, g2⟩ => ?_
  have hi' : Val m (x + 1) l1 (&x) i := .loc e1 (by omega)
  have e2 : l2 (x + 1) = b (z + i) := e2.trans ((((h1.on L1 (Nat.le_refl _)).up (Nat.le_succ x)).add hi' (by omega)).cell hb).now
  obtain ⟨tt, h4, h5⟩ := nodeE_ok N hI (show (&(x + 1)).eval m l2 = _ from e2) (by decide) g1
  have g2 : idxOf (rd m .nd (l2 (x + 1))) = (e' ⊟ #1 ⊟ &x).eval m l2 := g2
  rw [e2, ((((h2.on L1 (Nat.le_refl _)).up (Nat.le_succ x)).back hi' hn hi).on L2 (Nat.le_refl _)).now] at g2
  cases (hI.terms _ _ h4).node with
  | bvar _ => rw [h4, g2]
  | _ => omega

def ownsP (x : Nat) (z np nt p c : Exp) : Stmt :=
  forP x nt (x + 1 ≔ L .bs (z ⊞ np ⊞ &x) ;; need (&(x + 1) ≺ #(2 ^ 31) ⋏ keptE (&(x + 1)) ⋏ .not (L .nd (&(x + 1)) ≐ #0)) ;;
    unappP (x + 1) (x + 1 + 1) (x + 1 + 2) np z ;; constP (&(x + 1)) (gcE (at' (nth p (&x)) 11) 0) c)

theorem ownsP_ok (N : Naming) [CmpHost N B] {M : Mem} [H : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {ez en et ep ec : Exp}
    {z np nt p c : Nat} {qs : List Name} (h1 : Val m x l ez z) (h2 : Val m x l en np) (h3 : Val m x l et nt) (h4 : Val m x l ep p) (h5 : Val m x l ec c)
    (hz : z < 2 ^ 32) (hn : np < 2 ^ 32) (ht : nt < 2 ^ 32) (hp : p < 2 ^ 32) (hv : ∀ i < np, G.term (b (z + i)) = some (.bvar (np - 1 - i)))
    (hc : ∀ us, G.list c = some us → us = qs.map .param) (hw : ∀ s < nt, G.name (gcAt m (typeRow b p s) 0) = some (nameOf M (gcAt M (typeRow b p s) 0))) :
    Shows P m x (ownsP x ez en et ep ec) l (∀ s < nt, tmAt G.term (b (z + np + s)) = Tree.ownApp (nameOf M (gcAt M (typeRow b p s) 0)) qs np np) := by
  refine .all (Nat.le_refl _) h3 (by omega) fun s hs l1 L1 e1 => .set' (Nat.le_refl _) fun l2 L2 e2 => .need' fun ⟨g1, g2, g3⟩ => ?_
  have hi' : Val m (x + 1) l1 (&x) s := .loc e1 (by omega)
  have up : ∀ {e v}, Val m x l e v → Val m (x + 1) l1 e v := fun h => (h.on L1 (Nat.le_refl _)).up (Nat.le_succ x)
  have e2 : l2 (x + 1) = b (z + np + s) := e2.trans ((((up h1).add (up h2) (by omega)).add hi' (by omega)).cell hb).now
  obtain ⟨u, hu⟩ := CmpHost.used N hI.tabs g1 (keptE_ok g2) g3
  have hu : G.term (l2 (x + 1)) = some u := hu
  refine .head hI hb (Nat.le_refl _) hu ((up h2).on L2 (Nat.le_refl _)) ((up h1).on L2 (Nat.le_refl _)) hn hz fun l3 t L3 h6 h7 => ?_
  have L := L2.trans L3
  refine (constP_ok N hI (show (&(x + 1)).eval m l3 = _ from rfl) ((((((up h4).nth hi' hp (by omega)).at_ hb (by omega) 11).gc 0).on L (Nat.le_refl _)).now)
    (((up h5).on L (Nat.le_refl _)).now)).weaken ?_
  rintro ⟨S, us, k1, k2, k3⟩
  cases h6.symm.trans k1
  cases (hw s hs).symm.trans k2
  rw [tmAt, ← e2, hu, Option.getD_some, h7, hc us k3, Tree.ownApp]
  exact congrArg _ (List.map_congr_left fun j hj => by rw [tmAt, hv j (List.mem_range.mp hj)]; rfl)

def putsP (x : Nat) (E nt z np : Exp) : Stmt :=
  need (E ≺ C 161) ;; x ≔ L .we (.shl 3 E) ;; unappP x (x + 1) (x + 2) nt (z ⊞ np) ;;
    need (L .we (.shl 3 E ⊞ #1) ≐ nt ⋏ L .we (.shl 3 E ⊞ #2) ≐ #0 ⋏ L .we (.shl 3 E ⊞ #7) ≐ #0)

theorem putsP_ok (N : Naming) [CmpHost N B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i) {eE en et ez : Exp} {E z np nt : Nat} (h0 : Val m x l eE E)
    (h1 : Val m x l ez z) (h2 : Val m x l en np) (h3 : Val m x l et nt) (hE : E < 2 ^ 32) (hz : z + np < 2 ^ 32) (ht : nt < 2 ^ 32) :
    Shows P m x (putsP x eE et ez en) l (∃ f, FrmAt m G E f ∧ (∃ g : Tree, f.w = g.apps ((List.range nt).map fun s => tmAt G.term (b (z + np + s)))) ∧
      f.k = nt ∧ f.sh = 0 ∧ f.mv = 0) := by
  refine .need' fun g => .set' (Nat.le_refl _) fun l1 L1 e1 => ?_
  have g : E < rd m .gl 161 := h0.now ▸ g
  obtain ⟨f, F, -⟩ := (CmpHost.rows (N := N) hI.tabs).frm E g
  have w : ∀ {l' : Loc}, Below x l l' → ∀ i < 8, (L .we (.shl 3 eE ⊞ #i)).eval m l' = fcell m E i := fun L i hi => by
    simp only [Exp.eval, h0 _ L]; congr 1; omega
  have e1 : l1 x = fcell m E 0 := by rw [e1]; simp only [Exp.eval, h0.now]; congr 1; omega
  refine .head hI hb (Nat.le_refl _) (e1 ▸ F.w) (h3.on L1 (Nat.le_refl _)) ((h1.add h2 (by omega)).on L1 (Nat.le_refl _)) ht hz fun l2 t L2 _ h7 =>
    .need fun ⟨g1, g2, g3⟩ => ⟨f, F, ⟨t, h7⟩, ?_, ?_, ?_⟩
  · have g1 : _ = _ := g1
    rw [w (L1.trans L2) 1 (by decide), h3 _ (L1.trans L2)] at g1; exact F.k.symm.trans g1
  · have g2 : _ = _ := g2
    rw [w (L1.trans L2) 2 (by decide)] at g2; exact F.sh.symm.trans g2
  · have g3 : _ = _ := g3
    rw [w (L1.trans L2) 7 (by decide)] at g3; exact F.mv.symm.trans g3

def typesPut (T : Nat → Option Tree) (b : Nat → Nat) (V n i : Nat) : Tree := if i < n then tmAt T (b (V + (n - 1 - i))) else .bvar (i - n)

theorem raw_puts {T : Nat → Option Tree} {f : Frm} {g : Tree} {n V : Nat} (hw : f.w = g.apps ((List.range n).map fun s => tmAt T (b (V + s)))) (hk : f.k = n)
    (hs : f.sh = 0) (hm : f.mv = 0) : f.raw = typesPut T b V n := by
  funext i
  simp only [Frm.raw, Frm.place, Frm.cut, hm, hs, hk, Nat.zero_div, Nat.not_lt_zero, ite_false, Nat.sub_zero, Tree.lift_zero, typesPut, Nat.add_zero]
  split
  · next hi =>
    rw [hw, argR_argsAt _ _ i (by simpa using hi), argsAt, List.getElem?_eq_getElem (by simpa using hi)]
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range, Option.getD_some]
  · rfl

theorem typesPut_own {T : Nat → Option Tree} {Ss qs : List Name} {np V : Nat} (h : ∀ s < Ss.length, tmAt T (b (V + s)) = Tree.ownApp (Ss.getD s .anonymous) qs np np) :
    typesPut T b V Ss.length = ownPut Ss qs np := by
  funext i
  unfold typesPut ownPut
  split
  · exact h _ (by omega)
  · rfl

def splitP (x : Nat) (e : Exp) : Stmt :=
  let c := &(x + 4)
  x + 5 ≔ at' c 12 ;; need (belowE (gcE (&(x + 5)) 6) #0) ;; dropP (x + 6) (gcE (&(x + 5)) 6) (at' e 1) ;;
    need ((at' c 9 ≺ C 160 ⋏ L .xg (at' c 9) ≐ Soulgem.R.cell (at' c 7) (&(x + 6)) ⋏ L .xe (at' c 9) ≐ .shl 32 (at' e 13) ⊞ #3) ⋏
      belowE (at' c 7) (at' e 3 ⊞ at' e 1) ⋏ at' c 13 ≺ at' e 11 ⋏ L .bs (at' e 12 ⊞ .shl 2 (at' c 13)) ≐ at' c 7)

def OwnTerms (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) (r : RawBlock) : Prop :=
  ∀ s < b (q + 3), tmAt T (b (b (q + 14) + b (q + 1) + s)) = Tree.ownApp (r.typeNames.getD s .anonymous) r.params r.nparams r.nparams

structure Ready (Φ : Table) (m M : Mem) (G : Ghost) (b : Nat → Nat) (e : Nat) (r : RawBlock) : Prop where
  link : LinkOk b Φ M (gcAt M (typeRow b (b (e + 4)) 0) 0) (b (e + 3)) (b (e + 4))
  decl : Φ.decl (nameOf M (gcAt M (typeRow b (b (e + 4)) 0) 0)) = some (.block r)
  rows : RowsOf M r (b (e + 3)) (typeRow b (b (e + 4))) (ctorCount b (b (e + 4))) (ctorRow b (b (e + 4)))
  nparams : r.nparams = b (e + 1)
  frm : ∃ f, FrmAt m G (b (e + 13)) f ∧ f.raw = ownPut (r.types.map (·.name)) r.params r.nparams
  owns : OwnTerms G.term b e r
  free : ∀ i < b (e + 11), FreeAt Φ G.term b (nameOf M (gcAt M (typeRow b (b (e + 4)) 0) 0)) (b (e + 12)) i

def SplitAt (T : Nat → Option Tree) (b : Nat → Nat) (M : Mem) (e : Nat) (r : RawBlock) (s i : Nat) : Prop :=
  let k := ctorOf M (ctorRow b (b (e + 4)) s i)
  k.params = r.params ∧ ∃ G, T (b (b (b (e + 4) + 16 * s + 4) + 16 * i + 7)) = some G ∧ r.Splits k.params k.type G ∧
    (∀ j, G.reads j → j < r.types.length + r.nparams) ∧ G.put (ownPut (r.types.map (·.name)) k.params r.nparams) 0 = r.rest k.type ∧
    ∀ T ∈ r.types, T.name ∉ G.names

theorem filled_params {r : RawBlock} (h : r.filled = r) : (∀ t ∈ r.types, t.params = r.params) ∧ ∀ k ∈ r.ctors, k.params = r.params := by
  refine ⟨fun t ht => ?_, fun k hk => ?_⟩
  · rw [← congrArg RawBlock.types h] at ht
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ht
    rfl
  · rw [← congrArg RawBlock.ctors h] at hk
    obtain ⟨_, -, hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.mp hk
    rfl

theorem rows_params {M : Mem} {r : RawBlock} {n : Nat} {R k : Nat → Nat} {Q : Nat → Nat → Nat} (h : RowsOf M r n R k Q) :
    r.params = namesOf M (gcAt M (R 0) 5) ∧ r.nparams = gcAt M (R 0) 8 := by
  have h0 := h.type_get h.pos
  have : r.types.head? = some (typeOf M (R 0)) := by rw [← h0, List.head?_eq_getElem?]
  rw [RawBlock.params, RawBlock.nparams, this]; exact ⟨rfl, rfl⟩

theorem splitP_ok (N : Naming) [CmpHost N B] {M : Mem} {fl : File} [H : FileHost B M fl] [CH : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
    {j s i : Nat} {r : RawBlock} (R : Ready Φ m M G b j r) (hs : s < b (j + 3)) (hi : i < ctorCount b (b (j + 4)) s) (hj : j < 2 ^ 32)
    (he : Val m (x + 5) l e j) (h4 : l (x + 4) = b (b (j + 4) + 16 * s + 4) + 16 * i) :
    Shows P m (x + 5) (splitP x e) l (SplitAt G.term b M j r s i) := by
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hT .dw (by decide)
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have g32 : ∀ j i, gcAt m j i < 2 ^ 32 := fun j i => rd_lt m .gc _
  have c32 := b32 (b (j + 4) + 16 * s + 4)
  have i32 : i < 2 ^ 32 := Nat.lt_trans hi (b32 _)
  obtain ⟨c, hc⟩ : ∃ c, c = b (b (j + 4) + 16 * s + 4) + 16 * i := ⟨_, rfl⟩
  rw [← hc] at h4
  have hc41 : c < 2 ^ 41 := by omega
  have eQ : ctorRow b (b (j + 4)) s i = b (c + 12) := by rw [ctorRow, hc]
  have cW := R.rows.ctorWf s hs i hi
  rw [eQ] at cW
  have t0 : r.types.length = b (j + 3) := R.rows.length
  have vc : Val m (x + 5) l (&(x + 4)) c := .loc h4 (by omega)
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => ?_
  rw [(vc.at_ hb hc41 12).now] at e1
  have up : ∀ {e v}, Val m (x + 5) l e v → Val m (x + 6) l1 e v := fun h => (h.on L1 (Nat.le_refl _)).up (Nat.le_succ _)
  have vq : Val m (x + 6) l1 (&(x + 5)) (b (c + 12)) := .loc e1 (by omega)
  refine .need' fun h6 => ?_
  have ht : G.term (gcAt M (b (c + 12)) 6) = some (treeOf M (gcAt M (b (c + 12)) 6)) := H.term hT cW.type
  have low := belowE_ok hI ((vq.gc 6).now) rfl (gc _ _ ▸ ht) h6
  refine .drop hI (Nat.le_refl _) ((vq.gc 6).now.trans (gc _ _)) ht ((up he).at_ hb (by omega) 1) (b32 _) fun l3 u g L3 hu cut => .need fun ⟨⟨g1, g2, g3⟩, g4, g5, g6⟩ => ?_
  have on3 : ∀ {e v}, Val m (x + 6) l1 e v → e.eval m l3 = v := fun h => (h.on L3 (Nat.le_refl _)).now
  have vj := fun i hi => on3 ((up he).at_ hb (by omega) i hi)
  have v7 := on3 ((up vc).at_ hb hc41 7)
  have v7' := v7
  have vs : (at' e 3 ⊞ at' e 1).eval m l3 = b (j + 3) + b (j + 1) := by
    have h1 := vj 3 (by decide); have h2 := vj 1 (by decide)
    have := b32 (j + 3); have := b32 (j + 1)
    simp only [Exp.eval] at h1 h2 ⊢; rw [h1, h2]; omega
  have v9 := on3 ((up vc).at_ hb hc41 9)
  have v13 := on3 ((up vc).at_ hb hc41 13)
  simp only [Cnd.holds, Soulgem.R.cell, Exp.eval] at g1 g2 g3 g5 g6
  simp only [Exp.eval] at vj v7 v9 v13
  simp only [vj 13 (by decide), vj 11 (by decide), vj 12 (by decide), v7, v9, v13, hb] at g1 g2 g3 g5 g6
  have u32 : l3 (x + 6) < 2 ^ 32 := Nat.lt_trans (hI.terms _ _ hu).id (by decide)
  have b7 := b32 (c + 7); have b13 := b32 (j + 13); have b12 := b32 (j + 12); have b13' := b32 (c + 13)
  obtain ⟨-, D, t, f', k1, k2, k3, k4, -⟩ := (CmpHost.rows (N := N) hT).row _ g1
  rw [show rd m .xg (b (c + 9)) / 2 ^ 32 = b (c + 7) by omega] at k1
  rw [show rd m .xg (b (c + 9)) % 2 ^ 32 = l3 (x + 6) by omega] at k2
  generalize rd m .xe (b (c + 9)) = w at *
  rw [show w / 2 ^ 32 = b (j + 13) by omega] at k3
  rw [show w % 4 = 3 by omega, show w / 4 % 2 ^ 15 = 0 by omega, show w / 2 ^ 17 % 2 ^ 15 = 0 by omega] at k4
  obtain ⟨f, F, hf⟩ := R.frm
  rw [← F.inj k3] at k4
  cases hu.symm.trans k2
  have put : D.put f.raw 0 = u := Frm.Says.raw k4 (by decide)
  have hrest : r.rest (treeOf M (gcAt M (b (c + 12)) 6)) = u := by rw [RawBlock.rest, R.nparams, cut]; rfl
  have psame : (ctorOf M (b (c + 12))).params = r.params := by
    refine (filled_params (H.passed.filled _ _ (Φ.mem_of_decl R.decl))).2 _ ?_
    rw [R.rows.ctors, ← eQ]
    exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩
  have fr := before_of_steps R.free _ g5 D (by rw [show b (b (j + 12) + 4 * b (c + 13)) = b (c + 7) by rw [← g6]; congr 1; omega]; exact k1)
  show (ctorOf M (ctorRow b (b (j + 4)) s i)).params = _ ∧ _
  rw [eQ, ← hc]
  have free : ∀ T ∈ r.types, T.name ∉ D.names := fun T hT' hn =>
    fr _ hn (Φ.home_of_declares R.decl (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hT'))))
  have back : D.put (ownPut (r.types.map (·.name)) (ctorOf M (b (c + 12))).params r.nparams) 0 = r.rest (ctorOf M (b (c + 12))).type := by
    rw [psame, ← hf, put]; exact hrest.symm
  refine ⟨psame, D, k1, .of_put R.rows.names (CH.atoms hT k1) free back, fun j' hj' => ?_, back, free⟩
  · have := belowE_ok hI v7' vs k1 g4 _ hj'
    rw [t0, R.nparams]; exact this

def splitsP (x : Nat) (e : Exp) : Stmt :=
  x ≔ L .bs (at' e 4 ⊞ #11) ;; need (&x ≺ C 145 ⋏ gcE (&x) 8 ≐ at' e 1 ⋏ at' e 14 ⊞ at' e 1 ≺ #(2 ^ 32)) ;; levelsP (x + 1) (at' e 15) (gcE (&x) 5) ;;
    varsP (x + 1) (at' e 14) (at' e 1) ;; ownsP (x + 1) (at' e 14) (at' e 1) (at' e 3) (at' e 4) (at' e 15) ;;
    putsP (x + 1) (at' e 13) (at' e 3) (at' e 14) (at' e 1) ;; freeP (x + 1) (at' e 11) (at' e 12) (&x) ;;
    forP (x + 1) (at' e 3) (x + 2 ≔ nth (at' e 4) (&(x + 1)) ;; forP (x + 3) (at' (&(x + 2)) 3) (x + 4 ≔ nth (at' (&(x + 2)) 4) (&(x + 3)) ;; splitP x e))

theorem splitsP_ok (N : Naming) [CmpHost N B] {M : Mem} {f : File} [H : FileHost B M f] [CH : ContHost B M] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
    {j h : Nat} (hj : j < 2 ^ 32) (he : Val m x l e j) (hL : LinkOk b Φ M h (b (j + 3)) (b (j + 4))) :
    Shows P m x (splitsP x e) l (∃ r, Ready Φ m M G b j r ∧ ∀ s < b (j + 3), ∀ i < ctorCount b (b (j + 4)) s, SplitAt G.term b M j r s i) := by
  obtain ⟨rfl, r, hd, hR⟩ := hL
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hT .dw (by decide)
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have g32 : ∀ j i, gcAt m j i < 2 ^ 32 := fun j i => rd_lt m .gc _
  have at' := fun {y l'} (L : Below x l l') (hy : x ≤ y) i hi => (he.on (y := x) L (Nat.le_refl _)).at_ hb (by omega) i hi |>.up hy
  have n1 := b32 (j + 1); have n3 := b32 (j + 3); have n4 := b32 (j + 4); have n14 := b32 (j + 14)
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .need' fun ⟨g1, g2, g3⟩ => ?_
  have e1 : l1 x = typeRow b (b (j + 4)) 0 := by
    rw [e1, (((he.at_ hb (by omega) 4).add .lit (by omega)).cell hb).now, typeRow]
  have v0 : Val m (x + 1) l1 (&x) (typeRow b (b (j + 4)) 0) := .loc e1 (by omega)
  have at1 := fun i hi => at' L1 (Nat.le_succ x) i hi
  have np : r.nparams = b (j + 1) := by
    have g2 : _ = _ := g2
    rw [(v0.gc 8).now, (at1 1 (by decide)).now, gc] at g2
    exact (rows_params hR).2.trans g2
  have z32 : b (j + 14) + b (j + 1) < 2 ^ 32 := by
    have g3 : (Blk.at' e 14 ⊞ Blk.at' e 1).eval m l1 < 2 ^ 32 := g3
    rwa [((at1 14 (by decide)).add (at1 1 (by decide)) (by omega)).now] at g3
  have hj0 : typeRow b (b (j + 4)) 0 < constCount M := by
    have g1 : l1 x < rd m .gl 145 := g1
    rw [e1] at g1; exact H.count hT ▸ g1
  refine .seq (levelsP_ok (H := CH) hT dw (at1 15 (by decide)) (v0.gc 5) (b32 _) (g32 _ _)) fun l2 L2 h2 => ?_
  refine .seq (varsP_ok N hI hb ((at1 14 (by decide)).on L2 (Nat.le_refl _)) ((at1 1 (by decide)).on L2 (Nat.le_refl _)) n14 n1) fun l3 L3 h3 => ?_
  have L3' := L2.trans L3
  have on3 : ∀ i (hi : i < 16), Val m (x + 1) l3 (Blk.at' e i) (b (j + i)) := fun i hi => (at1 i hi).on L3' (Nat.le_refl _)
  refine .seq (ownsP_ok (M := M) (qs := r.params) N hI hb (on3 14 (by decide)) (on3 1 (by decide)) (on3 3 (by decide)) (on3 4 (by decide)) (on3 15 (by decide))
    n14 n1 n3 n4 h3 (fun us hu => ?_) fun s hs => ?_) fun l4 L4 h4 => ?_
  · rw [(rows_params hR).1, h2 us hu, gc]
  · rw [gc]; exact H.name hT (hR.typeWf s hs).name
  have L4' := L3'.trans L4
  have on4 : ∀ i (hi : i < 16), Val m (x + 1) l4 (Blk.at' e i) (b (j + i)) := fun i hi => (at1 i hi).on L4' (Nat.le_refl _)
  refine .seq (putsP_ok N hI hb (on4 13 (by decide)) (on4 14 (by decide)) (on4 1 (by decide)) (on4 3 (by decide)) (b32 _) z32 n3) fun l5 L5 h5 => ?_
  have L5' := L4'.trans L5
  refine .seq (freeP_ok N hI hb ((at1 11 (by decide)).on L5' (Nat.le_refl _)) ((at1 12 (by decide)).on L5' (Nat.le_refl _)) (v0.on L5' (Nat.le_refl _))
    (b32 _) (b32 _) hj0 (by rw [hd]; rfl)) fun l6 L6 h6 => ?_
  have L6' := L5'.trans L6
  have R : Ready Φ m M G b j r := by
    have hn : OwnTerms G.term b j r := fun s hs => by
      rw [h4 s hs, np]
      congr 1
      rw [RawBlock.typeNames, List.getD_eq_getElem?_getD, List.getElem?_map, hR.type_get hs]; rfl
    refine ⟨⟨rfl, r, hd, hR⟩, hd, hR, np, ?_, hn, h6⟩
    obtain ⟨f, F, ⟨g, hw⟩, hk, hs, hm⟩ := h5
    have hl : (r.types.map (·.name)).length = b (j + 3) := by rw [List.length_map, hR.length]
    refine ⟨f, F, (raw_puts (T := G.term) (b := b) hw hk hs hm).trans (hl ▸ typesPut_own fun s hs => ?_)⟩
    exact hn s (hl ▸ hs)
  refine Shows.weaken (F := ∀ s < b (j + 3), ∀ i < ctorCount b (b (j + 4)) s, SplitAt G.term b M j r s i) ?_ fun h => ⟨r, R, h⟩
  refine .all (Nat.le_refl _) ((at1 3 (by decide)).on L6' (Nat.le_refl _)) (by omega) fun s hs l7 L7 e7 => ?_
  have L7' := L6'.trans L7
  refine .let_ (Nat.le_refl _) fun l8 L8 e8 => ?_
  have e8 : l8 (x + 2) = b (j + 4) + 16 * s := e8.trans ((((at1 4 (by decide)).on L7' (Nat.le_refl _)).up (Nat.le_succ _)).nth (.loc e7 (by omega)) n4 (by omega)).now
  have v8 : Val m (x + 3) l8 (&(x + 2)) (b (j + 4) + 16 * s) := .loc e8 (by omega)
  have c32 : b (b (j + 4) + 16 * s + 3) < 2 ^ 32 := b32 _
  refine .all (k := x + 1 + 1 + 1) (Nat.le_refl _) (v8.at_ hb (by omega) 3) (by unfold ctorCount; omega) fun i hi l9 L9 e9 => ?_
  have hi : i < b (b (j + 4) + 16 * s + 3) := hi
  refine .let_ (k := x + 3 + 1) (Nat.le_refl _) fun l10 L10 e10 => ?_
  have e10 := e10.trans ((((v8.at_ hb (by omega) 4).on L9 (Nat.le_refl _)).up (Nat.le_succ _)).nth (.loc e9 (by omega)) (b32 _) (by omega)).now
  have L : Below (x + 1) l1 l10 := L6'.trans (L7.trans ((L8.mono (by omega)).trans ((L9.mono (by omega)).trans (L10.mono (by omega)))))
  exact splitP_ok N hI hb R hs hi hj ((he.on (L1.trans (L.mono (by omega))) (Nat.le_refl _)).up (by omega)) e10

end Soulgem.R.Blk
