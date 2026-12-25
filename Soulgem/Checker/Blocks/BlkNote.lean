module

public import Soulgem.Checker.Blocks.BlkRecs
public import Soulgem.Checker.Blocks.BlkTerms
public import Soulgem.Checker.Blocks.RecHead
public import Soulgem.Checker.Records.RecOk

/-! Cells 3 and 4 of `bs` are the length and start of the list of the record's terms, 4 cells an entry: the term and the
places of its parts. For a constant, cell 1 is 0 for an older one, else its member of this block: 1 a type, 2 a
constructor, 3 a recursor, numbered in cell 2. Cell 5 starts the places of the stored terms, in the order in which
`notesP` reads them. -/

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

variable {Φ : Table} {C : Fixed Φ} {nm : Nat → Name} [Tabs C.B] {P : Fn → Stmt} {m : Mem} {G : Ghost} {l l' : Loc} {k x y : Nat} {b : Nat → Nat} {e e' : Exp}
  {F : Prop} {s : Stmt}

def olderNameC (r a : Exp) : Cnd := .not (L .ci a ≐ #0) ⋏ L .ci a ≺ r ⋏ (L .co (L .ci a) ≐ #0 ⋎ .not (L .co r ≐ #0))

def ownOrOldP (x : Nat) (q r : Exp) : Stmt :=
  x + 4 ≔ at' (&(x + 1)) 1 ;; x + 5 ≔ at' (&(x + 1)) 2 ;; x + 6 ≔ idxE (&(x + 3)) ;;
  .ite (&(x + 4) ≐ #0) (need (olderNameC r (&(x + 6)))) (
  .ite (&(x + 4) ≐ #3) (need (&(x + 5) ≺ at' q 9 ⋏ gcE (at' (nth (at' q 10) (&(x + 5))) 2) 0 ≐ &(x + 6))) (
  need (&(x + 5) ≺ at' q 3) ;; x + 7 ≔ nth (at' q 4) (&(x + 5)) ;;
  .ite (&(x + 4) ≐ #1) (need (gcE (at' (&(x + 7)) 11) 0 ≐ &(x + 6))) (
    x + 8 ≔ at' (&(x + 1)) 3 ;; need (&(x + 8) ≺ at' (&(x + 7)) 3 ⋏ gcE (at' (nth (at' (&(x + 7)) 4) (&(x + 8))) 12) 0 ≐ &(x + 6)))))

def oldLitP (x : Nat) (r : Exp) : Stmt :=
  x + 4 ≔ L .gl (#100 ⊞ (.shr 58 (&(x + 3)) ⊟ #53)) ;;
    need (.not (.low 31 (&(x + 4)) ≐ #0) ⋏ .not (r ≺ .low 31 (&(x + 4))) ⋏ (.shr 31 (&(x + 4)) ≐ #0 ⋎ .not (L .co r ≐ #0)))

def rootP (x : Nat) (t : Exp) : Stmt := hint x ;; need (&x ≺ L .bs #3 ⋏ L .bs (L .bs #4 ⊞ .shl 2 (&x)) ≐ t)

def notesP (x : Nat) (q r : Exp) : Stmt :=
  listP x (L .bs #3) (L .bs #4) (ownOrOldP x q r) (olderNameC r) (.ite (&(x + 3) ≺ #(53 * 2 ^ 58)) .skip (oldLitP x r)) ;; 99 ≔ L .bs #5 ;;
  forP x (at' q 3) (x + 1 ≔ nth (at' q 4) (&x) ;; rootP (x + 2) (gcE (at' (&(x + 1)) 11) 6) ;;
    forP (x + 2) (at' (&(x + 1)) 3) (rootP (x + 3) (gcE (at' (nth (at' (&(x + 1)) 4) (&(x + 2))) 12) 6))) ;;
  forP x (at' q 9) (x + 1 ≔ at' (nth (at' q 10) (&x)) 2 ;; rootP (x + 2) (gcE (&(x + 1)) 6) ;;
    forP (x + 2) (gcE (&(x + 1)) 7) (rootP (x + 3) (grE (gcE (&(x + 1)) 4 ⊞ &(x + 2)) 2)))

def OldOr (C : Fixed Φ) (m : Mem) (r : Nat) (c a : Name) : Prop := a = c ∨ a ∈ Φ.safe ∧ C.rank a < r ∧ (C.out a = true → rd m .co r ≠ 0)

theorem olderNameC_ok (H : RecHost nm C) (hT : Tabs.holds C.B m G) {er ea : Exp} {r a : Nat} {S c : Name} (h1 : er.eval m l = r) (h2 : ea.eval m l = a)
    (hS : G.name a = some S) (h : (olderNameC er ea).holds m l) : OldOr C m r c (Φ.home S) := by
  obtain ⟨g1, g2, g3⟩ := h
  simp only [Cnd.holds, Exp.eval, h1, h2] at g1 g2 g3
  obtain ⟨h3, h4, h5⟩ := (H.get hT).home a S hS g1
  exact .inr ⟨h3, Nat.lt_of_le_of_lt h4 g2, fun h => g3.resolve_left (h5.mp h)⟩

theorem names_home {c : Name} {r : RawBlock} (hd : Φ.decl c = some (.block r)) {S : Name} (h : S ∈ r.names) : Φ.home S = c :=
  Φ.home_of_declares hd h

variable {M : Mem} {fl : File} {q h r : Nat} {rb : RawBlock} {eq er : Exp}

theorem ownOrOldP_ok [H : FileHost C.B M fl] (R : RecHost nm C) (hI : Inv m G C.B) (hb : ∀ i, rd m .bs i = b i) (h1 : Val m x l eq q) (h2 : Val m x l er r) (hq : q < 2 ^ 32)
    (hd : Φ.decl (nameOf M h) = some (.block rb)) (hR : RowsOf M rb (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))))
    (hr : RecsAt b M rb (b (q + 9)) (b (q + 10))) {o i t : Nat} (ho : o < 2 ^ 32) (hi : i < 2 ^ 32) (Z : Entry m b l x o i t l') {S : Name}
    (hS : G.name (idxOf (rd m .nd t)) = some S) : Shows P m (x + 4) (ownOrOldP x eq er) l' (OldOr C m r (nameOf M h) (Φ.home S)) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hI.tabs .gc (by decide) _
  have own : ∀ {j : Nat}, gcAt m j 0 = idxOf (rd m .nd t) → gcAt M j 0 ≤ lastName M → nameOf M (gcAt M j 0) ∈ rb.names → OldOr C m r (nameOf M h) (Φ.home S) :=
    fun e h3 h4 => by
      have h5 := H.name hI.tabs h3
      rw [← gc, e] at h5
      cases hS.symm.trans h5
      rw [← e, gc]
      exact .inl (names_home hd h4)
  have q1 := (h1.on Z.below (Nat.le_refl _)).up (Nat.le_add_right x 4)
  have r1 := (h2.on Z.below (Nat.le_refl _)).up (Nat.le_add_right x 4)
  have z1 : Val m (x + 4) l' (&(x + 1)) (o + 4 * i) := .loc Z.at_ (by omega)
  have z3 : Val m (x + 4) l' (idxE (&(x + 3))) (idxOf (rd m .nd t)) := fun _ L => by simp only [idxE, Exp.eval, L (x + 3) (by omega), Z.nd]; rfl
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (by omega) fun l2 L2 e2 => .let_ (by omega) fun l3 L3 e3 => ?_
  have L13 : Below (x + 4) l' l3 := L1.trans ((L2.mono (by omega)).trans (L3.mono (by omega)))
  replace e3 : l3 (x + 6) = idxOf (rd m .nd t) := e3.trans (z3 _ (L1.trans (L2.mono (by omega))))
  have v5 : ∃ v < 2 ^ 32, l3 (x + 5) = v := ⟨_, (e2.trans ((z1.at_ hb (by omega) 2) _ L1)) ▸ b32 _, L3 _ (by omega)⟩
  obtain ⟨v, v32, v5⟩ := v5
  have w5 : Val m (x + 7) l3 (&(x + 5)) v := .loc v5 (by omega)
  have w6 : Val m (x + 7) l3 (&(x + 6)) (idxOf (rd m .nd t)) := .loc e3 (by omega)
  have q3 := (q1.on L13 (Nat.le_refl _)).up (Nat.le_add_right _ 3)
  have q9 := q3.at_ hb (by omega) 9
  have q10 := q3.at_ hb (by omega) 10
  have q03 := q3.at_ hb (by omega) 3
  have q04 := q3.at_ hb (by omega) 4
  refine Shows.lower (k := x + 7) ?_ (by omega)
  refine .ite (fun _ => .need fun g => olderNameC_ok R hI.tabs (r1.on L13 (Nat.le_refl _)).now w6.now hS g) fun _ =>
    .ite (fun _ => .need fun ⟨g1, g2⟩ => ?_) fun _ => .need' fun g1 => .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
  · have g1 : _ < _ := g1
    rw [w5.now, q9.now] at g1
    have g2 : _ = _ := g2
    have := b32 (q + 10)
    rw [(((q10.nth w5 (b32 _) v32).at_ hb (by omega) 2).gc 0).now, w6.now] at g2
    refine own g2 (hr.wf v g1).name (List.mem_append_right _ (hr.names ▸ List.mem_map.mpr ⟨recOf M (recRow b (b (q + 10)) v), ?_, rfl⟩))
    rw [hr.recs]; exact List.mem_map_of_mem (List.mem_range.mpr g1)
  · have g1 : _ < _ := g1
    rw [w5.now, q03.now] at g1
    have p32 := b32 (q + 4)
    rw [(q04.nth w5 (b32 _) v32).now] at e4
    have w7 : Val m (x + 8) l4 (&(x + 7)) (b (q + 4) + 16 * v) := .loc e4 (by omega)
    have w6' := (w6.on L4 (Nat.le_refl _)).up (Nat.le_succ _)
    refine Shows.lower (k := x + 8) ?_ (by omega)
    refine .ite (fun _ => .need fun g2 => ?_) fun _ => .let_ (Nat.le_refl _) fun l5 L5 e5 => .need fun ⟨g2, g3⟩ => ?_
    · have g2 : _ = _ := g2
      rw [((w7.at_ hb (by omega) 11).gc 0).now, w6'.now] at g2
      exact own g2 (hR.typeWf v g1).name (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_of_getElem? (hR.type_get g1), rfl⟩)))
    · obtain ⟨c, hc⟩ : ∃ c, l5 (x + 8) = c := ⟨_, rfl⟩
      have w8 : Val m (x + 9) l5 (&(x + 8)) c := .loc hc (by omega)
      have w7 := (w7.on L5 (Nat.le_refl _)).up (Nat.le_succ _)
      have g2 : _ < _ := g2
      have g3 : _ = _ := g3
      rw [w8.now, (w7.at_ hb (by omega) 3).now] at g2
      have c32 := b32 (b (q + 4) + 16 * v + 3)
      have := b32 (b (q + 4) + 16 * v + 4)
      rw [((((w7.at_ hb (by omega) 4).nth w8 (b32 _) (by omega)).at_ hb (by omega) 12).gc 0).now, (w6'.on L5 (Nat.le_refl _)).now] at g3
      refine own g3 (hR.ctorWf v g1 c g2).name (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨ctorOf M (ctorRow b (b (q + 4)) v c), ?_, rfl⟩)))
      rw [hR.ctors]
      exact List.mem_flatMap.mpr ⟨v, List.mem_range.mpr g1, List.mem_map.mpr ⟨c, List.mem_range.mpr g2, rfl⟩⟩

theorem oldLitP_ok (R : RecHost nm C) (hI : Inv m G C.B) (h2 : Val m x l er r) {o i t : Nat} (Z : Entry m b l x o i t l') {tt : Tree} (ht : G.term t = some tt)
    (hk : 53 ≤ rd m .nd t / 2 ^ 58) {c : Name} : Shows P m (x + 4) (oldLitP x er) l' (∀ a ∈ tt.consts Φ, OldOr C m r c a) := by
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .need fun ⟨g1, g2, g3⟩ => ?_
  obtain ⟨w, rfl, hw⟩ : ∃ w : Literal, tt = .lit w ∧ rd m .nd t / 2 ^ 58 = 53 + w.kind := by
    have node := (hI.terms _ _ ht).node
    cases node <;> first | omega | (refine ⟨_, rfl, ?_⟩; simp only [Literal.kind]; omega)
  have k3 : w.kind < 3 := by cases w <;> simp [Literal.kind]
  have e1 : l1 (x + 4) = litRow m w.kind := by
    rw [e1]; simp only [Exp.eval, Z.nd, hw]; exact congrArg (rd m .gl) (by omega)
  have r1 := ((h2.on Z.below (Nat.le_refl _)).up (Nat.le_add_right x 4)).on L1 (Nat.le_refl _)
  simp only [Cnd.holds, Exp.eval, e1, r1.now] at g1 g2 g3
  rintro a ⟨a', ha, rfl⟩
  obtain ⟨h3, h4, h5⟩ := (R.get hI.tabs).lits w g1 a' ha
  exact .inr ⟨h3, by omega, fun h => g3.resolve_left fun h' => by have := h5 h; omega⟩

def InList (b : Nat → Nat) (t : Nat) : Prop := ∃ p < b 3, b (b 4 + 4 * p) = t

omit [Tabs C.B] in
theorem rootP_ok (hb : ∀ i, rd m .bs i = b i) (hx : x < 99) {et : Exp} {t : Nat} (h : Val m x l et t) : Shows P m x (rootP x et) l (InList b t) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  refine .hint (Nat.le_refl _) hx fun v hv l1 L1 e1 => .need fun ⟨g1, g2⟩ => ?_
  simp only [Cnd.holds, Exp.eval, e1, hb, h _ L1] at g1 g2
  have := b32 4
  exact ⟨v, g1, by rw [← g2]; congr 1; omega⟩

theorem notesP_ok (N : Naming) [CmpHost N C.B] [H : FileHost C.B M fl] (R : RecHost nm C) (hI : Inv m G C.B) (hb : ∀ i, rd m .bs i = b i) (h1 : Val m x l eq q) (h2 : Val m x l er r) (hx : x < 90) (hq : q < 2 ^ 32)
    (hd : Φ.decl (nameOf M h) = some (.block rb)) (hR : RowsOf M rb (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))))
    (hr : RecsAt b M rb (b (q + 9)) (b (q + 10))) : Shows P m x (notesP x eq er) l (∀ a ∈ ext Φ (nameOf M h) none, a ∈ Φ.safe ∧ C.rank a < r ∧
      (C.out a = true → rd m .co r ≠ 0)) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hI.tabs .gc (by decide) _
  have gr : ∀ j i, grAt m j i = grAt M j i := fun j i => H.cells hI.tabs .gr (by decide) _
  have q3 := b32 (q + 3); have q4 := b32 (q + 4); have q9 := b32 (q + 9); have q10 := b32 (q + 10)
  refine Shows.weaken (F := Before (Tree.consts Φ) (OldOr C m r (nameOf M h)) G.term b (b 4) (b 3) ∧
    (∀ s < b (q + 3), InList b (gcAt M (typeRow b (b (q + 4)) s) 6) ∧ ∀ c < ctorCount b (b (q + 4)) s, InList b (gcAt M (ctorRow b (b (q + 4)) s c) 6)) ∧
    ∀ y < b (q + 9), InList b (gcAt M (recRow b (b (q + 10)) y) 6) ∧ ∀ z < gcAt M (recRow b (b (q + 10)) y) 7,
      InList b (grAt M (gcAt M (recRow b (b (q + 10)) y) 4 + z) 2)) (.both ?_ fun l1 L1 _ => .set' (by omega) fun l2 L2 _ => .both ?_ fun l3 L3 _ => ?_) ?_
  · have c3 : Val m x l (L .bs #3) (b 3) := fun _ _ => by simp [Exp.eval, hb]
    have c4 : Val m x l (L .bs #4) (b 4) := fun _ _ => by simp [Exp.eval, hb]
    refine (listP_ok N (consts_collects Φ) hI hb c3 c4 (b32 _) (b32 _) (fun i hi t l' S us Z ht hS => ?_) (fun i hi t l' e S Z g hS => ?_)
      fun i hi t l' tt Z ht k0 k1 k2 k3 => ?_).weaken before_of_steps
    · exact (ownOrOldP_ok R hI hb h1 h2 hq hd hR hr (b32 _) (Nat.lt_trans hi (b32 _)) Z hS).weaken fun h _ a ha => by cases ha; exact h
    · exact fun _ a ha => by cases ha; exact olderNameC_ok R hI.tabs (h2 _ Z.below) rfl hS g
    · refine .ite (fun c1 => .skip fun _ a ha => ?_) fun c1 => ?_
      · simp only [Cnd.holds, Exp.eval, Z.nd] at c1
        cases (hI.terms _ _ ht).node with
        | bvar | sort => exact ha.elim
        | _ => omega
      · simp only [Cnd.holds, Exp.eval, Z.nd] at c1
        exact (oldLitP_ok R hI h2 Z ht (by omega)).weaken fun h _ => h
  · have L := L1.trans L2
    refine .all (Nat.le_refl _) ((h1.on L (Nat.le_refl _)).at_ hb (by omega) 3) (by omega) fun s hs l3 L3 e3 => ?_
    have q' := (h1.on (L.trans L3) (Nat.le_refl _)).up (Nat.le_succ x)
    have es : Val m (x + 1) l3 (&x) s := .loc e3 (by omega)
    refine .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
    rw [((q'.at_ hb (by omega) 4).nth es (b32 _) (by omega)).now] at e4
    have w : Val m (x + 2) l4 (&(x + 1)) (b (q + 4) + 16 * s) := .loc e4 (by omega)
    refine (Shows.both (gc _ 6 ▸ rootP_ok hb (by omega) ((w.at_ hb (by omega) 11).gc 6)) fun l5 L5 _ => ?_).lower (by omega)
    have w := w.on L5 (Nat.le_refl _)
    refine .all (Nat.le_refl _) (w.at_ hb (by omega) 3) (Nat.lt_trans (b32 _) (by decide)) fun c hc l6 L6 e6 => ?_
    have hc32 := Nat.lt_trans hc (b32 _)
    have := b32 (b (q + 4) + 16 * s + 4)
    have w := (w.on L6 (Nat.le_refl _)).up (Nat.le_succ _)
    exact gc _ 6 ▸ rootP_ok hb (by omega) ((((w.at_ hb (by omega) 4).nth (.loc e6 (by omega)) (b32 _) hc32).at_ hb (by omega) 12).gc 6)
  · have L := (L1.trans L2).trans L3
    refine .all (Nat.le_refl _) ((h1.on L (Nat.le_refl _)).at_ hb (by omega) 9) (by omega) fun s hs l3 L3 e3 => ?_
    have q' := (h1.on (L.trans L3) (Nat.le_refl _)).up (Nat.le_succ x)
    have es : Val m (x + 1) l3 (&x) s := .loc e3 (by omega)
    refine .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
    rw [(((q'.at_ hb (by omega) 10).nth es (b32 _) (by omega)).at_ hb (by omega) 2).now] at e4
    have w : Val m (x + 2) l4 (&(x + 1)) (recRow b (b (q + 10)) s) := .loc e4 (by omega)
    refine (Shows.both (gc _ 6 ▸ rootP_ok hb (by omega) (w.gc 6)) fun l5 L5 _ => ?_).lower (by omega)
    have w := w.on L5 (Nat.le_refl _)
    have g32 : ∀ i, gcAt m (recRow b (b (q + 10)) s) i < 2 ^ 32 := fun i => rd_lt m .gc _
    rw [← gc _ 7, ← gc _ 4]
    refine .all (Nat.le_refl _) (w.gc 7) (Nat.lt_trans (g32 _) (by decide)) fun c hc l6 L6 e6 => ?_
    have := g32 4; have := g32 7
    have w := (w.on L6 (Nat.le_refl _)).up (Nat.le_succ _)
    have w' := (w.gc 4).add (.loc e6 (by omega) : Val m (x + 3) l6 (&(x + 2)) c) (by omega)
    exact rootP_ok hb (by omega) fun l' L' => by rw [grE_eval, w' _ L', gr]
  · rintro ⟨B0, T0, R0⟩ a ha
    simp only [ext, hd] at ha
    obtain ⟨⟨A, hA, haA⟩, hne⟩ := ha
    suffices key : ∃ t, SharedTerm M t ∧ A = treeOf M t ∧ InList b t by
      obtain ⟨t, h3, rfl, p, hp, e⟩ := key
      exact (B0 p hp _ (by rw [e]; exact H.term hI.tabs h3) a haA).resolve_left hne
    simp only [RawBlock.trees, RawBlock.members, List.mem_append, List.mem_map, List.mem_flatMap] at hA
    rcases hA with ⟨_, (⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨ρ, hρ, rfl⟩, rfl⟩ | ⟨ρ, hρ, u, hu, rfl⟩
    · rw [hR.types] at ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      have hs := List.mem_range.mp hs
      exact ⟨_, (hR.typeWf s hs).type, rfl, (T0 s hs).1⟩
    · rw [hR.ctors] at hk
      obtain ⟨s, hs, hk⟩ := List.mem_flatMap.mp hk
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
      have hs := List.mem_range.mp hs; have hc := List.mem_range.mp hc
      exact ⟨_, (hR.ctorWf s hs c hc).type, rfl, (T0 s hs).2 c hc⟩
    · rw [hr.recs] at hρ
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hρ
      have hy := List.mem_range.mp hy
      exact ⟨_, (hr.wf y hy).type, rfl, (R0 y hy).1⟩
    · rw [hr.recs] at hρ
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hρ
      have hy := List.mem_range.mp hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
      have hz := List.mem_range.mp hz
      exact ⟨_, ((hr.wf y hy).rules z hz).2, rfl, (R0 y hy).2 z hz⟩

end Soulgem.R.Blk
