module

public import Soulgem.Checker.Blocks.FlatLink

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {B : Blocks Φ} [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l l' : Loc} {k x y : Nat} {b : Nat → Nat} {fl : File} {T : Nat → Option Tree} {nm : Nat → Name}

theorem Val.shl {e : Exp} {v : Nat} (h : Val m x l e v) (i : Nat) (hv : v * 2 ^ i < 2 ^ 64) : Val m x l (.shl i e) (v * 2 ^ i) := fun _ L => by
  simp only [Exp.eval, h _ L, Nat.mod_eq_of_lt hv]

theorem Val.low {e : Exp} {v : Nat} (h : Val m x l e v) (i : Nat) : Val m x l (.low i e) (v % 2 ^ i) := fun _ L => by simp only [Exp.eval, h _ L]

theorem Val.is {e : Exp} {v : Nat} (h : Val m x l e v) : Is m l x e v := ⟨h⟩

theorem Val.more {e : Exp} {v : Nat} (h : Val m x l e v) (hb : ∀ i, rd m .bs i = b i) (hv : v < 2 ^ 41) (i : Nat) (hi : i < 32) : Val m x l (at' e i) (b (v + i)) :=
  (h.add .lit (by omega)).cell hb

structure LevelTabs (nm : Nat → Name) (m : Mem) (b : Nat → Nat) (X : Nat) : Prop where
  tab : LevTab.Ok b (b (X + 10)) (b (X + 11))
  ids : ∀ j < b (X + 14), IdOk nm m b (b (X + 10)) (b (X + 11)) (b (X + 13)) j
  one : b (X + 12) < b (X + 11) ∧ LevTab.at_ b (b (X + 10)) (b (X + 12)) 0 = 2 ∧ LevTab.at_ b (b (X + 10)) (b (X + 12)) 1 = 0

def levelTabsP (x : Nat) (X : Exp) : Stmt :=
  let o : Exp := at' X 10 ⊞ .shl 3 (at' X 12)
  need (#0 ≺ at' X 11 ⋏ at' X 12 ≺ at' X 11 ⋏ L .bs o ≐ #2 ⋏ at' o 1 ≐ #0) ;; x ≔ at' X 10 ;; levTabP x (at' X 11) ;; x + 1 ≔ at' X 13 ;; x + 2 ≔ at' X 11 ;; idsP x (at' X 14)

def movesP (x : Nat) (X p c u v t mk k : Exp) : Stmt :=
  (x ≔ at' X 10 ;; x + 1 ≔ at' X 11 ;; x + 2 ≔ at' X 12 ;; x + 3 ≔ p ;; x + 4 ≔ c ;; x + 5 ≔ u ;; x + 6 ≔ v ;; levPutsP x) ;;
    x ≔ t ;; x + 1 ≔ p ;; x + 2 ≔ at' X 13 ;; x + 3 ≔ at' X 14 ;; x + 4 ≔ mk ;; mapP x k

section
variable (hb : ∀ i, rd m .bs i = b i) {X : Nat} {eX : Exp}
include hb

omit [Tabs B] in
theorem levelTabsP_ok (vX : Val m x l eX X) (X41 : X < 2 ^ 41) : Shows P m x (levelTabsP x eX) l (LevelTabs nm m b X) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have a : ∀ {y l'} (_ : Below x l l') (_ : x ≤ y) (i : Nat) (_ : i < 16), Val m y l' (at' eX i) (b (X + i)) := fun L h i hi => ((vX.at_ hb X41 i hi).on L (Nat.le_refl _)).up h
  have a0 := fun i hi => a (.refl _ _) (Nat.le_refl _) i hi
  have w1 := b32 (X + 10); have w2 := b32 (X + 12)
  refine .need' fun ⟨g1, g2, g3, g4⟩ => ?_
  have vo := ((a0 10 (by decide)).add ((a0 12 (by decide)).shl 3 (by omega)) (by omega))
  have g1 : 0 < _ := g1
  have g2 : _ < _ := g2
  have g3 : _ = 2 := g3
  have g4 : _ = 0 := g4
  rw [(a0 11 (by decide)).now] at g1 g2
  rw [(a0 12 (by decide)).now] at g2
  rw [(vo.cell hb).now] at g3
  rw [(vo.at_ hb (by omega) 1).now] at g4
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => ?_
  have e1 := e1.trans (a0 10 (by decide)).now
  refine Shows.weaken (F := LevTab.Ok b (b (X + 10)) (b (X + 11)) ∧ ∀ j < b (X + 14), IdOk nm m b (b (X + 10)) (b (X + 11)) (b (X + 13)) j) ?_ fun h =>
    ⟨h.1, h.2, g2, by rw [← g3, Nat.mul_comm] <;> rfl, by rw [← g4, Nat.mul_comm] <;> rfl⟩
  refine .both (levTabP_ok hb e1 (b32 _) g1 (b32 _) (a L1 (by omega) 11 (by decide))) fun l2 L2 T => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
  have L2' := L1.trans (L2.mono (by omega))
  have e3 := e3.trans (a L2' (by omega : x ≤ x + 1) 13 (by decide)).now
  have L3' := L2'.trans (L3.mono (by omega))
  have e4 := e4.trans (a L3' (by omega : x ≤ x + 1 + 1) 11 (by decide)).now
  have L4' := L3'.trans (L4.mono (by omega))
  exact idsP_ok hb T ((L4 _ (by omega)).trans ((L3 _ (by omega)).trans ((L2 _ (by omega)).trans e1))) ((L4 _ (by omega)).trans e3) e4 (b32 _) (b32 _)
    (a L4' (by omega) 14 (by decide)) (b32 _)

theorem movesP_ok (N : Naming) [CmpHost N B] [LH : LevHost nm B] (hI : Inv m G B) (vX : Val m x l eX X) (X41 : X < 2 ^ 41) (S : LevelTabs nm m b X) {ep ec eu ev et er ek : Exp}
    {p c u v t w k : Nat} (vp : Val m x l ep p) (vc : Val m x l ec c) (vu : Val m x l eu u) (vv : Val m x l ev v) (vt : Val m x l et t) (vw : Val m x l er w) (vk : Val m x l ek k)
    {r : Option Name} (hr : w = 0 ∧ r = none ∨ w ≠ 0 ∧ r = some (nm w)) (p32 : p < 2 ^ 32) (t32 : t < 2 ^ 32) (k32 : k < 2 ^ 32) {ps : List Name} {ls : List RawLevel}
    (hp : ps.length = c) (hl : ls.length = c) (hA : ∀ i < c, ps[i]? = some (nm (rd m .dw (u + i)))) (hE : ∀ i < c, ls[i]? = some (LevTab.lev nm b (b (X + 10)) (b (v + i)))) :
    Shows P m x (movesP x eX ep ec eu ev et er ek) l (ps.Nodup → MapOk G.term b t (Moves r ps ls) k) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have on : ∀ {e v y l'}, Val m x l e v → Below x l l' → x ≤ y → Val m y l' e v := fun h L hy => (h.on L (Nat.le_refl _)).up hy
  have a : ∀ (i : Nat) (_ : i < 16), Val m x l (at' eX i) (b (X + i)) := fun i hi => vX.at_ hb X41 i hi
  refine .seq (F := ∀ i < b (X + 11), LevTab.PutStep b (b (X + 10)) (b (X + 11)) (b (X + 12)) p c (fun k => rd m .dw (u + k)) (fun k => b (v + k)) i) ?_ fun l' L h => ?_
  · refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 =>
      .let_ (Nat.le_refl _) fun l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => .let_ (Nat.le_refl _) fun l7 L7 e7 => ?_
    have K2 := L1.trans (L2.mono (by omega)); have K3 := K2.trans (L3.mono (by omega)); have K4 := K3.trans (L4.mono (by omega)); have K5 := K4.trans (L5.mono (by omega))
    have K6 := K5.trans (L6.mono (by omega))
    have e1 := e1.trans (a 10 (by decide)).now
    have e2 := e2.trans (on (a 11 (by decide)) L1 (Nat.le_succ _)).now
    have e3 := e3.trans (on (a 12 (by decide)) K2 (Nat.le_refl _)).now
    have e4 := e4.trans (on vp K3 (Nat.le_refl _)).now
    have e5 := e5.trans (on vc K4 (Nat.le_refl _)).now
    have e6 := e6.trans (on vu K5 (Nat.le_refl _)).now
    have e7 := e7.trans (on vv K6 (Nat.le_refl _)).now
    have T6 := L7; have T5 := (L6.trans (L7.mono (by omega))); have T4 := L5.trans (T5.mono (by omega)); have T3 := L4.trans (T4.mono (by omega))
    have T2 := L3.trans (T3.mono (by omega)); have T1 := L2.trans (T2.mono (by omega))
    exact levPutsP_ok hb ((T1 _ (by omega)).trans e1) ((T2 _ (by omega)).trans e2) ((T3 _ (by omega)).trans e3) ((T4 _ (by omega)).trans e4) ((T5 _ (by omega)).trans e5)
      ((T6 _ (by omega)).trans e6) e7 (b32 _) (b32 _)
  · refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 =>
      .let_ (Nat.le_refl _) fun l5 L5 e5 => ?_
    have K1 := L.trans L1; have K2 := K1.trans (L2.mono (by omega)); have K3 := K2.trans (L3.mono (by omega)); have K4 := K3.trans (L4.mono (by omega)); have K5 := K4.trans (L5.mono (by omega))
    have e1 := e1.trans (on vt L (Nat.le_refl _)).now
    have e2 := e2.trans (on vp K1 (Nat.le_refl _)).now
    have e3 := e3.trans (on (a 13 (by decide)) K2 (Nat.le_refl _)).now
    have e4 := e4.trans (on (a 14 (by decide)) K3 (Nat.le_refl _)).now
    have e5 := e5.trans (on vw K4 (Nat.le_refl _)).now
    have T4 := L5; have T3 := L4.trans (T4.mono (by omega)); have T2 := L3.trans (T3.mono (by omega)); have T1 := L2.trans (T2.mono (by omega))
    refine (mapP_ok N (nm := nm) (r := r) (ps := ps) (ls := ls) ⟨(T1 _ (by omega)).trans e1, (T2 _ (by omega)).trans e2, (T3 _ (by omega)).trans e3, (T4 _ (by omega)).trans e4,
      by rw [e5]; exact hr, t32, p32, b32 _, b32 _⟩ (on vk K5 (by omega)) k32 hI hb).weaken fun g nd => g ?_
    exact lev_of_tabs S.tab LH.inj S.one.1 S.one.2 hp hl nd hA hE h S.ids

end

def unmarkP (x : Nat) (q X : Exp) : Stmt :=
  when (.not (at' X 16 ≐ #0)) (need (.not (at' q 6 ≐ #0) ⋏ .not (gcE (at' (at' q 10) 2) 0 ≐ #0)) ;; movesP x X (at' X 17) #0 #0 #0 (at' X 15) (gcE (at' (at' q 10) 2) 0) (at' X 16))

def contTabsP (x : Nat) (X J Y w : Exp) : Stmt :=
  let u : Exp := gcE (at' (at' J 4) 11) 5; let ls : Exp := .low 27 (L .nd (L .bs J)); let e : Exp := at' X 13 ⊞ .shl 2 (&(x + 1))
  forP x (L .dw u) (x + 1 ≔ L .bs (at' Y 8 ⊞ &x) ;; need (&(x + 1) ≺ at' X 14 ⋏ L .bs e ≐ L .dw (ls ⊞ #1 ⊞ &x) ⋏ at' e 1 ≐ L .bs (at' Y 7 ⊞ &x))) ;;
  movesP x X (at' Y 6) (L .dw u) (u ⊞ #1) (at' Y 7) (at' Y 9) #0 (at' Y 10) ;;
  forP x (at' J 1) (x + 1 ≔ L .bs (at' Y 1 ⊞ &x) ;; x + 2 ≔ L .bs (L .bs Y ⊞ &x) ;;
    need (rawC (L .bs (at' Y 2 ⊞ &x)) (L .bs (at' J 2 ⊞ &x)) (&(x + 1)) w ⋏ usedC (&(x + 2)) ⋏
      (&(x + 2) ≐ &(x + 1) ⋎ pairRowC (at' X 15) (at' X 16) (L .bs (at' Y 3 ⊞ &x)) (&(x + 2)) (&(x + 1))))) ;;
  putsP x (at' Y 4) (at' J 1) (L .bs Y) #0

structure ContTabs (T : Nat → Option Tree) (b : Nat → Nat) (r : Name) (J Y : Nat) (qs : List Name) (ls : List RawLevel) (Z : Nat → Tree) : Prop where
  map : qs.Nodup → MapOk T b (b (Y + 9)) (Moves none qs ls) (b (Y + 10))
  args : ∀ i < b (J + 1), Unmarks r (tmAt T (b (b Y + i))) ((tmAt T (b (b (J + 2) + i))).put Z 0) ∧ tmAt T (b (b (Y + 1) + i)) = (tmAt T (b (b (J + 2) + i))).put Z 0

structure LevNames (M : Mem) (b : Nat → Nat) (T : Nat → Option Tree) (J : Nat) (c : Name) (qs : List Name) (ls : List RawLevel) : Prop where
  head : T (b J) = some (.const c ls)
  names : qs = namesOf M (gcAt M (b (b (J + 4) + 11)) 5)
  length : qs.length = ls.length
  low : NamesWf M (gcAt M (b (b (J + 4) + 11)) 5)

section
variable (N : Naming) [CmpHost N B] [H : FileHost B M fl] [LH : LevHost nm B] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
include N H LH hI hb

omit H in
theorem unmarkP_ok {eq eX : Exp} {q X w : Nat} (vq : Val m x l eq q) (vX : Val m x l eX X) (q32 : q < 2 ^ 32) (X41 : X < 2 ^ 41) (hw : gcAt m (b (b (q + 10) + 2)) 0 = w)
    (S : b (q + 6) ≠ 0 → LevelTabs nm m b X) : Shows P m x (unmarkP x eq eX) l (MapOk G.term b (b (X + 15)) (Moves (some (nm w)) ([]) ([])) (b (X + 16))) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have a : ∀ i (_ : i < 32), Val m x l (at' eX i) (b (X + i)) := fun i hi => vX.more hb X41 i hi
  have w1 := b32 (q + 10)
  have vg : Val m x l (gcE (at' (at' eq 10) 2) 0) w := hw ▸ ((vq.at_ hb (by omega) 10).at_ hb (by omega) 2).gc 0
  refine .ite (fun _ => .need' fun ⟨g1, g2⟩ => ?_) fun h => .skip ?_
  · have g1 : ¬ _ = 0 := g1
    have g2 : ¬ _ = 0 := g2
    rw [(vq.at_ hb (by omega) 6).now] at g1
    rw [vg.now] at g2
    exact (movesP_ok hb N hI vX X41 (S g1) (a 17 (by decide)) .lit .lit .lit (a 15 (by decide)) vg (a 16 (by decide)) (.inr ⟨g2, rfl⟩) (b32 _) (b32 _) (b32 _) rfl rfl
      (fun _ h => absurd h (Nat.not_lt_zero _)) fun _ h => absurd h (Nat.not_lt_zero _)).weaken fun h => h .nil
  · have h : ¬ ¬ _ = 0 := h
    have h := Classical.not_not.mp h
    rw [(a 16 (by decide)).now] at h
    rw [h]
    exact fun _ h => absurd h (Nat.not_lt_zero _)

theorem contTabsP_ok {eX eJ eY ew : Exp} {X J Y w : Nat} {c : Name} {qs : List Name} {ls : List RawLevel} {f : Frm} {r : Name} (vX : Val m x l eX X) (vJ : Val m x l eJ J)
    (vY : Val m x l eY Y) (vw : Val m x l ew w) (w32 : w < 2 ^ 32) (F : FrmAt m G w f) (X32 : X < 2 ^ 32) (J41 : J < 2 ^ 41) (Y41 : Y < 2 ^ 41) (S : LevelTabs nm m b X)
    (R : LevNames M b G.term J c qs ls) (MT : MapOk G.term b (b (X + 15)) (Moves (some r) ([]) ([])) (b (X + 16))) :
    Shows P m x (contTabsP x eX eJ eY ew) l (ContTabs G.term b r J Y qs ls f.raw ∧ ∃ f', FrmAt m G (b (Y + 4)) f' ∧ f'.raw = typesPut G.term b (b Y) (b (J + 1))) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have on : ∀ {e v y l'}, Val m x l e v → Below x l l' → x ≤ y → Val m y l' e v := fun h L hy => (h.on L (Nat.le_refl _)).up hy
  have aX : ∀ i (_ : i < 32), Val m x l (at' eX i) (b (X + i)) := fun i hi => vX.more hb (by omega) i hi
  have aY : ∀ i (_ : i < 16), Val m x l (at' eY i) (b (Y + i)) := fun i hi => vY.at_ hb Y41 i hi
  have aJ : ∀ i (_ : i < 16), Val m x l (at' eJ i) (b (J + i)) := fun i hi => vJ.at_ hb J41 i hi
  obtain ⟨u, hu⟩ : ∃ u, u = gcAt M (b (b (J + 4) + 11)) 5 := ⟨_, rfl⟩
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hI.tabs .gc (by decide) _
  have dw : ∀ i, rd m .dw i = rd M .dw i := H.cells hI.tabs .dw (by decide)
  have w1 := b32 (J + 4)
  have vu : Val m x l (gcE (at' (at' eJ 4) 11) 5) u := by rw [hu, ← gc]; exact ((aJ 4 (by decide)).at_ hb (by omega) 11).gc 5
  have u32 : u < 2 ^ 32 := by rw [hu, ← gc]; exact rd_lt m .gc _
  have cL : qs.length = rd m .dw u := by rw [R.names, dw, ← hu]; simp [namesOf, items]
  have c32 : rd m .dw u < 2 ^ 32 := rd_lt m .dw _
  have nth_name : ∀ i < rd m .dw u, qs[i]? = some (nm (rd m .dw (u + 1 + i))) := fun i hi => by
    have hi' := dw u ▸ hi
    rw [R.names, ← hu, namesOf, items, List.map_map, List.getElem?_map, List.getElem?_range hi', Option.map_some, dw]
    refine congrArg some (LH.name hI.tabs (H.name hI.tabs (R.low _ ?_)))
    rw [← hu]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi', rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = rd m .nd (b J) % 2 ^ 27 := ⟨_, rfl⟩
  have p27 : p < 2 ^ 27 := hp ▸ Nat.mod_lt _ (by decide)
  have vp : Val m x l (.low 27 (L .nd (L .bs eJ))) p := hp ▸ ((vJ.cell hb).col .nd).low 27
  have hls : ls = (List.range (rd m .dw p)).map fun j => (Levels.flev m (rd m .dw (p + (j + 1)))).raw nm := by
    cases (hI.terms _ _ R.head).node with
    | const _ _ h => exact LH.list hI.tabs (hp ▸ h)
  have nth_lev : ∀ i < rd m .dw u, ls[i]? = some ((Levels.flev m (rd m .dw (p + 1 + i))).raw nm) := fun i hi => by
    have hi' : i < rd m .dw p := by rw [← cL, R.length, hls] at hi; simpa using hi
    rw [hls, List.getElem?_map, List.getElem?_range hi', Option.map_some, show p + (i + 1) = p + 1 + i by omega]
  have vc := vu.col .dw
  have x14 := b32 (X + 14); have x13 := b32 (X + 13); have y7 := b32 (Y + 7); have y8 := b32 (Y + 8); have x15 := b32 (X + 15); have y1 := b32 (Y + 1); have y0 := b32 Y; have y2 := b32 (Y + 2)
  have y3 := b32 (Y + 3); have j1 := b32 (J + 1); have j2 := b32 (J + 2)
  refine .seq (F := ∀ i < rd m .dw u, ls[i]? = some (LevTab.lev nm b (b (X + 10)) (b (b (Y + 7) + i)))) ?_ fun l1 L1 h1 => ?_
  · refine .all (Nat.le_refl _) vc (by omega) fun i hi l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .need fun ⟨g1, g2, g3⟩ => ?_
    have K2 := L1.trans (L2.mono (by omega))
    have e2 := e2.trans (((on (aY 8 (by decide)) L1 (Nat.le_succ _)).add (.loc e1 (by omega)) (by omega)).cell hb).now
    obtain ⟨j, hj⟩ : ∃ j, j = b (b (Y + 8) + i) := ⟨_, rfl⟩
    have j32 : j < 2 ^ 32 := hj ▸ b32 _
    rw [← hj] at e2
    have vj : Val m (x + 1 + 1) l2 (&(x + 1)) j := .loc e2 (by omega)
    have vi : Val m (x + 1 + 1) l2 (&x) i := .loc ((L2 _ (by omega)).trans e1) (by omega)
    have ve := (on (aX 13 (by decide)) K2 (by omega : x ≤ x + 1 + 1)).add (vj.shl 2 (by omega)) (by omega)
    have g1 : _ < _ := g1
    have g2 : _ = _ := g2
    have g3 : _ = _ := g3
    rw [vj.now, (on (aX 14 (by decide)) K2 (by omega : x ≤ x + 1 + 1)).now] at g1
    rw [(ve.cell hb).now, ((((on vp K2 (by omega : x ≤ x + 1 + 1)).add .lit (by omega)).add vi (by omega)).col .dw).now] at g2
    rw [(ve.at_ hb (by omega) 1).now, (((on (aY 7 (by decide)) K2 (by omega : x ≤ x + 1 + 1)).add vi (by omega)).cell hb).now] at g3
    have k := (S.ids j g1).2
    rw [show b (X + 13) + 4 * j = b (X + 13) + j * 2 ^ 2 by omega] at k
    rw [g2, g3] at k
    rw [nth_lev i hi, k]
  refine Shows.weaken (F := (qs.Nodup → MapOk G.term b (b (Y + 9)) (Moves none qs ls) (b (Y + 10))) ∧
    (∀ i < b (J + 1), Unmarks r (tmAt G.term (b (b Y + i))) ((tmAt G.term (b (b (J + 2) + i))).put f.raw 0) ∧ tmAt G.term (b (b (Y + 1) + i)) = (tmAt G.term (b (b (J + 2) + i))).put f.raw 0) ∧
    ∃ f', FrmAt m G (b (Y + 4)) f' ∧ f'.raw = typesPut G.term b (b Y) (b (J + 1))) ?_
    fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  refine .both (movesP_ok hb N hI (on vX L1 (Nat.le_refl _)) (by omega) S (on (aY 6 (by decide)) L1 (Nat.le_refl _)) (on vc L1 (Nat.le_refl _)) ((on vu L1 (Nat.le_refl _)).add .lit (by omega))
    (on (aY 7 (by decide)) L1 (Nat.le_refl _)) (on (aY 9 (by decide)) L1 (Nat.le_refl _)) .lit (on (aY 10 (by decide)) L1 (Nat.le_refl _)) (.inl ⟨rfl, rfl⟩) (b32 _) (b32 _) (b32 _) cL
    (R.length ▸ cL) nth_name h1) fun l2 L2 _ => ?_
  have L2 := L1.trans L2
  refine .both ?_ fun l3 L3 _ => ?_
  · refine .all (Nat.le_refl _) (on (aJ 1 (by decide)) L2 (Nat.le_refl _)) (by omega) fun i hi l1 L1 e1 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 =>
      .need fun ⟨g1, g2, g3⟩ => ?_
    have K1 := L2.trans L1; have K3 := K1.trans (L3.mono (by omega)); have K4 := K3.trans (L4.mono (by omega))
    have e3 := e3.trans (((on (aY 1 (by decide)) K1 (Nat.le_succ _)).add (.loc e1 (by omega)) (by omega)).cell hb).now
    have i3 : l3 x = i := (L3 _ (by omega)).trans e1
    have e4 := e4.trans (((on (vY.cell hb) K3 (by omega : x ≤ x + 1 + 1)).add (.loc i3 (by omega)) (by omega)).cell hb).now
    have vi : Val m (x + 3) l4 (&x) i := .loc ((L4 _ (by omega)).trans i3) (by omega)
    have e3 := (L4 (x + 1) (by omega)).trans e3
    obtain ⟨D, v, k1, k2, k3⟩ := rawC_ok N hI (((on (aJ 2 (by decide)) K4 (by omega : x ≤ x + 3)).add vi (by omega)).cell hb).now (show (&(x + 1)).eval m l4 = _ from e3)
      (on vw K4 (by omega : x ≤ x + 3)).now (b32 _) (b32 _) w32 F g1
    obtain ⟨v', k4⟩ := usedC_ok N hI (show (&(x + 2)).eval m l4 = _ from e4) g2
    simp only [tmAt, k1, k2, k4, Option.getD_some, k3, and_true]
    rcases g3 with g3 | g3
    · have g3 : l4 (x + 2) = l4 (x + 1) := g3
      rw [e3, e4] at g3
      rw [g3, k2] at k4; cases k4
      exact .inl rfl
    · exact .inr (pairRowC_ok hb (on (aX 15 (by decide)) K4 (by omega : x ≤ x + 3)).now (on (aX 16 (by decide)) K4 (by omega : x ≤ x + 3)).now
        (((on (aY 3 (by decide)) K4 (by omega : x ≤ x + 3)).add vi (by omega)).cell hb).now (show (&(x + 2)).eval m l4 = _ from e4) (show (&(x + 1)).eval m l4 = _ from e3) (b32 _) (b32 _) g3 MT k4 k2)
  · have K3 := L2.trans L3
    exact puts_raw N hI hb (on (aY 4 (by decide)) K3 (Nat.le_refl _)) (on (vY.cell hb) K3 (Nat.le_refl _)) .lit (on (aJ 1 (by decide)) K3 (Nat.le_refl _)) (b32 _) (by omega) (b32 _)

end

end Soulgem.R.Blk
