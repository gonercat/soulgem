module

public import Soulgem.Checker.Blocks.BlkCheck
public import Soulgem.Checker.Blocks.BlkBlock
public import Soulgem.Checker.Blocks.BlkOwn
public import Soulgem.Checker.Blocks.BlkConts
public import Soulgem.Checker.Blocks.BlkNote
public import Soulgem.Checker.Blocks.BlkNums
public import Soulgem.Checker.Blocks.BlkRecs
public import Soulgem.Checker.Blocks.SelfNames

/-! Cells 6 and 7 of `bs` are the block and its row; 8 and 9 the type and 0 or 1 plus the constructor whose stored type
leads to a name outside the block. -/

@[expose] public section

namespace Soulgem.R.Blk

def staticP (std : Stmt) : Stmt :=
  linkP 3 (gcE (&2) 0) (at' (&0) 3) (at' (&0) 4) ;; recsP 3 (at' (&0) 3) (at' (&0) 4) (at' (&0) 9) (at' (&0) 10) ;; splitsP 3 (&0) ;; numsP 3 (&0) ;;
    forP 3 (at' (&0) 6) (4 ≔ nth (at' (&0) 7) (&3) ;; need (&4 ≺ #(2 ^ 32)) ;; numsP 5 (&4)) ;; needP 3 (&0) ;; notesP 3 (&0) (&1) ;; std

def startP : Stmt :=
  need (L .bs #8 ≺ at' (&1) 3) ;; 8 ≔ nth (at' (&1) 4) (L .bs #8) ;; 9 ≔ L .bs #9 ;;
    .ite (&9 ≐ #0) (8 ≔ gcE (at' (&8) 11) 6)
      (need (&9 ⊟ #1 ≺ at' (&8) 3) ;; 8 ≔ gcE (at' (nth (at' (&8) 4) (&9 ⊟ #1)) 12) 6)

def sideP : Stmt :=
  .ite (L .co (&0) ≐ #0) (need (.not (R.C 97 ≐ R.C 4))) (need (R.C 97 ≐ R.C 4) ;; startP ;; pathP ;; need (&11 ≺ &0))

def blockP (std recs : Stmt) : Stmt :=
  noPair ;; 0 ≔ L .bs #6 ;; 1 ≔ L .bs #7 ;; 2 ≔ at' (at' (&0) 4) 11 ;;
  need (&2 ⊞ #1 ≐ &1 ⋏ L .ck (&1) ≐ #2 ⋏ L .ci (gcE (&2) 0) ≐ &1 ⋏ gcE (&2) 5 ≐ at' (&0) 0 ⋏ .not (epochRowE (&1) ≺ R.C 96)) ;;
  .store .gl #96 (epochRowE (&1)) ;; when (.not (L .co (&1) ≐ #0)) (.store .gl #97 (R.C 4)) ;;
  staticP std ;; .call 1 .self ([L .cl (&1)]) ;; .call 2 .base ([&1]) ;; (bblockP contsP ownP ;; recs) ;;
  0 ≔ L .bs #7 ;; 1 ≔ L .bs #6 ;; need (R.C 96 ≐ epochRowE (&0) ⋏ L .ck (&0) ≐ #2 ⋏ .not (R.C 145 ≺ &0)) ;;
  sideP ;; .store .gl #98 (&0) ;; .store .gl #99 (R.C 4)

section
variable {Φ : Table}

structure Passes (Φ : Table) (B : Judge Φ) (M : Mem) (T : Nat → Option Tree) (b : Nat → Nat) (q h : Nat) (r : RawBlock) : Prop where
  decl : Φ.decl (nameOf M h) = some (.block r)
  link : LinkOk b Φ M h (b (q + 3)) (b (q + 4))
  recs : RecsAt b M r (b (q + 9)) (b (q + 10))
  splits : ∀ s < b (q + 3), ∀ i < ctorCount b (b (q + 4)) s, SplitAt T b M q r s i
  nums : ∀ g ≤ b (q + 6), NumsOk b M (groupCell b q g)
  owns : OwnTerms T b q r
  need : ∀ p < b 1, ∀ u, T (b (b 2 + 4 * p)) = some u → u.consts Φ ⊆ Needs B (nameOf M h)

variable {B : Judge Φ} [B.Lawful] [Tabs B] {P : Fn → Stmt} {n : Nat} {m M : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn} {fl : File} {q : Nat}

section steps
variable [Stat B] [Need B]

theorem BlockSays.stays (T : Nat → Option Tree) : Stays B (BlockSays B ps us I T b q) := by
  intro _ _ _ _ _ _ hI Y h
  exact { h with
    params := TeleOk.stays _ _ _ _ hI Y h.params
    types := fun s hs => have ⟨a, c, d, e⟩ := h.types s hs; ⟨TeleOk.stays _ _ _ _ hI Y a, c, d, SortedAt.stays _ _ _ hI Y e⟩
    own := GroupSays.stays _ _ _ _ _ hI Y h.own
    insts := fun g hg => PlaceSays.stays _ _ _ _ hI Y (h.insts g hg) }

def RestSpec (B : Judge Φ) [Tabs B] [Stat B] [Need B] (P : Fn → Stmt) (n : Nat) (M : Mem) (recs : Stmt)
    (D : List RawLevel → (Nat → Option Tree) → (Nat → Nat) → Nat → RawBlock → Nat → Mem → Ghost → Prop) : Prop :=
  ∀ {ps us I b m G l q h r}, (∀ {m G}, In B ps us I b ([]) m G → ∀ t, Sees B m G I t → t.levelsIn ps = true) → In B ps us I b ([]) m G → r.params = ps → Whole ps us → b 6 = q → Passes Φ B M G.term b q h r →
    (∀ g < b (q + 6), ∃ c ls r', ContOk Φ ps us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r') → Linked Φ M G.term b q r →
    OwnOk B ps us I G.term b M q m G → BlockSays B ps us I G.term b q m G →
    wp P (fun _ => True) n recs (fun m' _ => Ends B ps us I b m G ([]) (D us G.term b q r I) m') m l

variable (N : Naming) [CmpHost N B] [NameHost N B] [H : FileHost B M fl] [CH : ContHost B M] (T : Terms B) (C : ∀ k < n, StepCalls B P k)
  (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP) (hF : P .bform = bformP) (hG : P .bgroup = bgroupP)
  (hL : P .bplace = bplaceP) (hK : P .bcont = bcontP) (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) (hS : Fn.linst ∈ S)
include N H CH T C hO hP hF hG hL hK hb hbS hS

theorem wp_steps {recs : Stmt} {D : List RawLevel → (Nat → Option Tree) → (Nat → Nat) → Nat → RawBlock → Nat → Mem → Ghost → Prop} {r : RawBlock} {h : Nat}
    (hR : RestSpec B P n M recs D) (hV : ∀ {m G}, In B ps us I b ([]) m G → ∀ t, Sees B m G I t → t.levelsIn ps = true) (h0 : In B ps us I b ([]) m G) (hl : l 0 = q) (h6 : b 6 = q)
    (hp : r.params = ps) (W : Whole ps us) (R : Passes Φ B M G.term b q h r) {Q : Mem → Loc → Prop}
    (hQ : ∀ m' l', Ends B ps us I b m G ([]) (fun m' G' => D us G.term b q r I m' G' ∧ Linked Φ M G.term b q r ∧
      (∀ g < b (q + 6), ∃ c ls r', ContOk Φ ps us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r') ∧
      OwnOk B ps us I G.term b M q m' G' ∧ BlockSays B ps us I G.term b q m' G') m' → Q m' l') :
    wp P (fun _ => True) n (bblockP contsP ownP ;; recs) Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h0.bs i ▸ rd_lt m .bs i
  have hq : q < 2 ^ 32 := h6 ▸ b32 6
  obtain ⟨g0, r', hd, hR'⟩ := R.link
  cases R.decl.symm.trans hd
  let K : Prop := (∀ g < b (q + 6), ∃ h ls, G.term (b (b (q + 7) + 16 * g)) = some (.const (nameOf M h) ls) ∧
        LinkOk b Φ M h (b (b (q + 7) + 16 * g + 3)) (b (b (q + 7) + 16 * g + 4))) ∧
      ∀ g < b (q + 6), ∃ c ls r', ContOk Φ ps us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r'
  refine wp_seq (wp_mono (wp_bblock (F := K) (W := fun m G' => K ∧ OwnOk B ps us I G.term b M q m G') N T C hO hP hb hbS
    (Stays.and (Stays.pure _) (OwnOk.stays _)) hF hG hL hK hS h0 hq hl ?_ ?_) ?_)
  · intro m' G' l' h1 h2 h3
    have := contsP_ok (P := P) (l := l') N h1.inv h1.bs h1.me h1.inst (q := q) (by omega) h3
    rw [h2] at this
    exact this.weaken fun h => ⟨h, h.2⟩
  · intro m' G' l' hK h1 h2 h3 h4
    rw [← h2] at h1 ⊢
    refine wp_own N T C hO hP hb hbS h1 hq h3 h4 (fun s hs => (hR'.typeWf s hs).type) (fun s hs c hc => ⟨(hR'.ctorWf s hs c hc).type, ?_⟩) fun m'' l'' V E => ?_
    · obtain ⟨-, g, h5, -⟩ := R.splits s hs c hc
      rw [h2, h5]; rfl
    · obtain ⟨G₂, S₂, i₂, o⟩ := E
      exact ⟨V, G₂, S₂, i₂, hK, o⟩
  · rintro m₁ l₁ ⟨-, G₁, S₁, i₁, ⟨hK, o⟩, s⟩
    have T₁ := S₁.step.grow.ghost.term
    have L : Linked Φ M G.term b q r := ⟨⟨h, hd, R.link⟩, hK.1⟩
    refine wp_mono (hR (h := h) (r := r) (q := q) hV i₁ hp W h6 (by rw [T₁]; exact R) (by rw [T₁]; exact hK.2) (by rw [T₁]; exact L) (by rw [T₁]; exact o)
      (by rw [T₁]; exact s)) ?_
    rintro m₂ l₂ ⟨G₂, S₂, i₂, e⟩
    rw [T₁] at e
    exact hQ _ _ ⟨G₂, S₁.trans S₂ (Nat.le_refl _) (Nat.le_refl _), i₂, e, L, hK.2, OwnOk.stays _ i₁.inv S₂ o, BlockSays.stays _ i₁.inv S₂ s⟩

end steps

section whole
variable {C : Fixed Φ} {nm : Nat → Name} [Tabs C.B] {r₀ h : Nat}

theorem staticP_ok (N : Naming) [CmpHost N C.B] [H : FileHost C.B M fl] [CH : ContHost C.B M] (R : RecHost nm C) (hI : Inv m G C.B)
    (hb : ∀ i, rd m .bs i = b i) (h0 : l 0 = q) (h1 : l 1 = r₀) (h2 : gcAt M (l 2) 0 = h) (hq : q < 2 ^ 32) {std : Stmt} {F : RawBlock → Prop}
    (hs : ∀ l' rb, Below 3 l l' → Φ.decl (nameOf M h) = some (.block rb) → LinkOk b Φ M h (b (q + 3)) (b (q + 4)) →
      RecsAt b M rb (b (q + 9)) (b (q + 10)) → Shows P m 3 std l' (F rb)) :
    Shows P m 3 (staticP std) l (∃ rb, Passes Φ C.B M G.term b q h rb ∧ F rb ∧
      ∀ a ∈ ext Φ (nameOf M h) none, a ∈ Φ.safe ∧ C.rank a < r₀ ∧ (C.out a = true → rd m .co r₀ ≠ 0)) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have v0 : Val m 3 l (&0) q := .loc h0 (by omega)
  have v1 : Val m 3 l (&1) r₀ := .loc h1 (by omega)
  have a0 := fun {l'} (L : Below 3 l l') i hi => (v0.on L (Nat.le_refl _)).at_ hb (by omega) i hi
  have n6 := b32 (q + 6)
  refine .seq (linkP_ok (H := H) hT hb (h := h) (Nat.le_refl _) (fun l' L => ?_) (a0 (.refl _ _) 3 (by decide)) (a0 (.refl _ _) 4 (by decide)) (b32 _)) fun l1 L1 hL => ?_
  · rw [gcE_eval, gc]; simp only [Exp.eval, L 2 (by decide), h2]
  refine .seq (recsP_ok (H := H) hT hb (Nat.le_refl _) (a0 L1 3 (by decide)) (a0 L1 4 (by decide)) (a0 L1 9 (by decide)) (a0 L1 10 (by decide)) (b32 _) (b32 _) hL)
    fun l2 L2 hR => ?_
  have L2 := L1.trans L2
  obtain ⟨g0, rb, hd, hW⟩ := id hL
  have hR := hR rb hd
  refine .seq (splitsP_ok N hI hb hq (v0.on L2 (Nat.le_refl _)) hL) fun l3 L3 hS => ?_
  have L3 := L2.trans L3
  refine .seq (numsP_ok (M := M) (H.cells hT .gc (by decide)) hb (v0.on L3 (Nat.le_refl _)) hq) fun l4 L4 hN => ?_
  have L4 := L3.trans L4
  refine .seq (F := ∀ g < b (q + 6), NumsOk b M (b (q + 7) + 16 * g)) ?_ fun l5 L5 hN' => ?_
  · refine .all (Nat.le_refl _) (a0 L4 6 (by decide)) (by omega) fun g hg l5 L5 e5 => .let_ (Nat.le_refl _) fun l6 L6 e6 => .need' fun g6 => ?_
    have e6 := e6.trans (((a0 L4 7 (by decide)).on L5 (Nat.le_refl _) |>.up (Nat.le_succ _)).nth (.loc e5 (by omega)) (b32 _) (by omega)).now
    have g6 : l6 4 < 2 ^ 32 := g6
    exact numsP_ok (M := M) (H.cells hT .gc (by decide)) hb (.loc e6 (by omega)) (e6 ▸ g6)
  have L5 := L4.trans L5
  refine .seq (needP_ok N C.facts hI hb (v0.on L5 (Nat.le_refl _)) hq hL) fun l6 L6 hP => ?_
  have L6 := L5.trans L6
  refine .seq (notesP_ok N R hI hb (v0.on L6 (Nat.le_refl _)) (v1.on L6 (Nat.le_refl _)) (by decide) hq hd hW hR) fun l7 L7 hO => ?_
  have L7 := L6.trans L7
  refine (hs l7 rb L7 hd hL hR).weaken fun hF => ⟨rb, ⟨hd, hL, hR, ?_, ?_, ?_, hP⟩, hF, hO⟩
  · obtain ⟨r', h3, h4⟩ := hS
    cases hd.symm.trans (hL.1 ▸ h3.decl)
    exact h4
  · rintro (_ | g) hg
    · exact hN
    · exact hN' g hg
  · obtain ⟨r', h3, -⟩ := hS
    cases hd.symm.trans (hL.1 ▸ h3.decl)
    exact h3.owns

theorem term_noBound (hI : Inv m G B) : G.term noBound = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun _ h => absurd (hI.terms _ _ h).id (by decide)

structure RowHost (C : Fixed Φ) (M : Mem) : Prop where
  name : ∀ {r c}, C.record r = some c → c = nameOf M (gcAt M (r - 1) 0)
  proof : ∀ {c r}, Φ.decl c = some (.block r) → C.pf c = none

theorem mem_ext {rb : RawBlock} {c : Name} (hd : Φ.decl c = some (.block rb)) {t : Tree} (ht : t ∈ rb.trees) {a : Name} (ha : a ∈ t.consts Φ) (hn : a ≠ c) :
    a ∈ ext Φ c none := by
  simp only [ext, hd]
  exact ⟨⟨t, ht, ha⟩, hn⟩

theorem startP_ok [H : FileHost C.B M fl] (hI : Inv m G C.B) (hb : ∀ i, rd m .bs i = b i) (h1 : l 1 = q) (hq : q < 2 ^ 32) {rb : RawBlock}
    (hd : Φ.decl (nameOf M h) = some (.block rb)) (hW : RowsOf M rb (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))))
    {Q : Mem → Loc → Prop} (hQ : ∀ l', l' 0 = l 0 → (∃ t ∈ rb.trees, G.term (l' 8) = some t) → Q m l') :
    wp P (fun _ => True) n startP Q m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have q4 := b32 (q + 4)
  have a1 : ∀ i < 16, (at' (&1) i).eval m l = b (q + i) := fun i hi => ev_at hb (ev_loc h1) (by omega) hi
  have e8 : (L .bs #8).eval m l = b 8 := by simp [Exp.eval, hb]
  have fin : ∀ {l' : Loc} {er : Exp} {j : Nat} {t : Tree}, l' 0 = l 0 → er.eval m l' = j → SharedTerm M (gcAt M j 6) → t = treeOf M (gcAt M j 6) → t ∈ rb.trees →
      Q m (set l' 8 ((gcE er 6).eval m l')) := fun e0 e w ht hm =>
    hQ _ (by simpa [set] using e0) ⟨_, hm, by simp only [set, ite_true, gcE_eval, e, gc]; rw [H.term hT w, ht]⟩
  refine wp_seq (wp_need fun g1 => wp_seq (wp_set (wp_seq (wp_set ?_))))
  have g1 : b 8 < b (q + 3) := by have : (L .bs #8).eval m l < (at' (&1) 3).eval m l := g1; rwa [e8, a1 3 (by decide)] at this
  have s32 := b32 8
  have ep : (nth (at' (&1) 4) (L .bs #8)).eval m l = b (q + 4) + 16 * b 8 := by
    have := a1 4 (by decide)
    simp only [Exp.eval] at this e8 ⊢
    rw [this, e8]; omega
  rw [ep]
  generalize hl : set (set l 8 _) 9 _ = l1
  have z8 : l1 8 = b (q + 4) + 16 * b 8 := by subst hl; simp [set]
  have z0 : l1 0 = l 0 := by subst hl; simp [set]
  clear hl
  have a8 : ∀ i < 16, (at' (&8) i).eval m l1 = b (b (q + 4) + 16 * b 8 + i) := fun i hi => ev_at hb (ev_loc z8) (by omega) hi
  refine wp_ite (fun _ => wp_set ?_) fun _ => wp_seq (wp_need fun g2 => wp_set ?_)
  · exact fin z0 (a8 11 (by decide)) (hW.typeWf _ g1).type rfl (List.mem_append_left _ (List.mem_map.mpr ⟨_,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? (hW.type_get g1)))), rfl⟩))
  · obtain ⟨c, hc⟩ : ∃ c, c = (&9 ⊟ #1 : Exp).eval m l1 := ⟨_, rfl⟩
    have g2 : c < b (b (q + 4) + 16 * b 8 + 3) := by have : (&9 ⊟ #1 : Exp).eval m l1 < _ := g2; rwa [a8 3 (by decide), ← hc] at this
    have c32 := b32 (b (q + 4) + 16 * b 8 + 3); have p32 := b32 (b (q + 4) + 16 * b 8 + 4)
    refine fin (j := ctorRow b (b (q + 4)) (b 8) c) z0 ?_ (hW.ctorWf _ g1 c g2).type rfl (List.mem_append_left _ (List.mem_map.mpr
      ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (a := ctorOf M (ctorRow b (b (q + 4)) (b 8) c)) ?_)), rfl⟩))
    · have := a8 4 (by decide)
      simp only [Exp.eval] at this hc ⊢
      rw [this, ← hc, hb, ctorRow]; exact congrArg b (by omega)
    · rw [hW.ctors]; exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr g1, List.mem_map.mpr ⟨c, List.mem_range.mpr g2, rfl⟩⟩

theorem sideP_ok [H : FileHost C.B M fl] (R : RecHost nm C) (hI : Inv m G C.B) (hb : ∀ i, rd m .bs i = b i) (h0 : l 0 = r₀) (h1 : l 1 = q) (hq : q < 2 ^ 32)
    {rb : RawBlock} (hd : Φ.decl (nameOf M h) = some (.block rb))
    (hW : RowsOf M rb (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))))
    (hr : C.record r₀ = some (nameOf M h)) (hl : limit m = r₀) (hp : C.pf (nameOf M h) = none) (hk : rd m .ck r₀ = 2)
    (hc : Owed m G C.B → C.Ok (nameOf M h) none)
    (hn : ∀ a ∈ ext Φ (nameOf M h) none, a ∈ Φ.safe ∧ C.rank a < r₀ ∧ (C.out a = true → rd m .co r₀ ≠ 0)) :
    wp P (fun _ => True) n sideP (RecFound C) m l := by
  have rk : C.rank (nameOf M h) = r₀ := ((R.get hI.tabs).row _ _ hr).2.1
  have ex : ExtraAxiom Φ (nameOf M h) ↔ rd m .ck r₀ = 7 := by simp [ExtraAxiom, hd, hk]
  refine wp_ite (fun c1 => wp_need fun c2 => ?_) fun c1 => wp_seq (wp_need fun c2 => ?_)
  · have c1 : rd m .co r₀ = 0 := h0 ▸ c1
    refine ⟨G, nameOf M h, ⟨hI, h0 ▸ hr, h0 ▸ ex, h0 ▸ hl, by rw [hp]; exact hc, ?_⟩, .inl ⟨h0 ▸ c1, by rw [h0, hk]; decide, c2⟩⟩
    rw [hp]; exact fun a ha => ⟨(hn a ha).1, hl ▸ (hn a ha).2.1, fun h => absurd c1 ((hn a ha).2.2 h)⟩
  · have c1 : ¬ rd m .co r₀ = 0 := h0 ▸ c1
    refine wp_seq (startP_ok (H := H) hI hb h1 hq hd hW fun l1 e1 ⟨t, ht, h8⟩ => wp_seq (wp_path R hI (X := insert (nameOf M h) (ext Φ (nameOf M h) none)) h8 ?_
      fun l2 ⟨a, ha, o, k⟩ e2 => wp_need fun c3 => ?_))
    · intro a ha
      by_cases e : a = nameOf M h
      · exact .inl e
      · exact .inr (mem_ext hd ht ha e)
    · have e0 : l2 0 = r₀ := e2.trans (e1.trans h0)
      have c3 : l2 11 < l2 0 := c3
      have ha : a ∈ ext Φ (nameOf M h) none := ha.resolve_left fun e => by subst e; omega
      refine ⟨G, nameOf M h, ⟨hI, e0 ▸ hr, e0 ▸ ex, e0 ▸ hl, by rw [hp]; exact hc, ?_⟩, .inr ⟨e0 ▸ c1, .inr ⟨a, by rw [hp]; exact ha, o⟩⟩⟩
      rw [hp]; exact fun a ha => ⟨(hn a ha).1, hl ▸ (hn a ha).2.1, fun _ => c2⟩

structure Parts (B : Judge Φ) [Tabs B] [Stat B] [Need B] (M : Mem) (b : Nat → Nat) (q h : Nat) (r : RawBlock) (us : List RawLevel) (I : Nat) (m : Mem)
    (G : Ghost) : Prop where
  passes : Passes Φ B M G.term b q h r
  link : Linked Φ M G.term b q r
  conts : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r'
  own : OwnOk B r.params us I G.term b M q m G
  says : BlockSays B r.params us I G.term b q m G
  whole : Params r.params us
  params : r.params = namesOf M (b q)
  owed : Due B m G I
  zero : G.term noBound = none
  levels : ∀ t, Sees B m G I t → t.levelsIn r.params = true
  consts : ∀ t, Sees B m G I t → t.consts Φ ⊆ Needs B (nameOf M h) \ {nameOf M h}

theorem Parts.delivered {B : Judge Φ} [B.Lawful] [Tabs B] [Stat B] [Need B] [Relevels (Need.worlds B)] {h : Nat} {r : RawBlock} (hp : Φ.Proper) (hB : B.Facts) (he : B.Earlier)
    (S : Parts B M b q h r us I m G) (R : Rest Φ G.term b q r) (HH : HeadSays M b q) (N : NestShown Φ B M us I G.term b q r m G)
    (e : Φ.home `Eq = nameOf M h → nameOf M h = `Eq ∨ r.types.length ≠ 1) {w : World B} (hw : w.Declares (ext Φ (nameOf M h) none))
    (hc : ¬ B.Declared w.at_ (nameOf M h)) : ∃ S F Ms Gs, Delivered (Need.worlds B).says (Needs B (nameOf M h) \ {nameOf M h}) (nameOf M h) r S F Ms Gs := by
  have D : Done B M G.term b q r (nameOf M h) us I m G := {
    says := S.says, own := S.own, link := S.link, conts := S.conts, params := S.params
    nums := S.passes.nums, splits := S.passes.splits, name := congrArg (nameOf M) S.passes.link.1.symm, nodup := S.whole.nodup, toRest := R, eqName := e
    owns := S.passes.owns, head := HH, nest := N, recsAt := S.passes.recs }
  exact D.delivered hp hB he S.passes.decl S.owed S.zero S.whole S.levels S.consts hw hc

structure BlkCalls (nm : Nat → Name) (C : Fixed Φ) [Tabs C.B] (P : Fn → Stmt) (S : List Fn) (std recs : Stmt) : Prop where
  self : ∀ k, SelfSpec nm C.B P k
  base : ∀ k, BaseSpec C.B P k
  steps : ∀ k, @StepCalls Φ C.B (seenStat C) _ P k
  quiet : Spares P outer own ([8, 9, 96, 97])
  bstep : P .bstep = bstepP
  bform : P .bform = bformP
  bgroup : P .bgroup = bgroupP
  bplace : P .bplace = bplaceP
  bcont : P .bcont = bcontP
  bblock : P .bblock = blockP std recs
  cells : Spares P S ([.bs]) ([])
  has : Fn.bstep ∈ S ∧ Fn.linst ∈ S ∧ Fn.self ∈ S ∧ Fn.base ∈ S

theorem limit_same {r : Nat} (hr : r < 2 ^ 32) (h : rd m .gl 96 = (rd m .gl 4 * 2 ^ 32 % 2 ^ 64 + r) % 2 ^ 64) (he : epoch m < 2 ^ 32) : limit m = r := by
  rw [epochRow_eval he hr] at h
  rw [limit, h]; omega

def StdSpec (C : Fixed Φ) [Tabs C.B] (P : Fn → Stmt) (M : Mem) (std : Stmt) : Prop :=
  ∀ {m G l q h r} {b : Nat → Nat}, Inv m G C.B → (∀ i, rd m .bs i = b i) → l 0 = q → q < 2 ^ 32 → Φ.decl (nameOf M h) = some (.block r) →
    LinkOk b Φ M h (b (q + 3)) (b (q + 4)) → RecsAt b M r (b (q + 9)) (b (q + 10)) →
      Shows P m 3 std l (Φ.home `Eq = nameOf M h → nameOf M h = `Eq ∨ r.types.length ≠ 1)

theorem block_ok {S : List Fn} {std recs : Stmt} {D : Name → List RawLevel → (Nat → Option Tree) → (Nat → Nat) → Nat → RawBlock → Nat → Mem → Ghost → Prop}
    (N : Naming) [CmpHost N C.B] [NameHost N C.B] [H : FileHost C.B M fl] [CH : ContHost C.B M] (T : Terms C.B) (R : RecHost nm C) (RH : RowHost C M)
    (hp : Φ.Proper) (hB : C.toKernel.Blocks) (X : BlkCalls nm C P S std recs)
    (hstd : StdSpec C P M std)
    (hrecs : ∀ n c, @RestSpec Φ C.B _ (seenStat C) ⟨Needs C.B c, C.At c⟩ P n M recs (D c))
    (hrest : ∀ {b q h r us I m G}, @Parts Φ C.B _ (seenStat C) ⟨Needs C.B (nameOf M h), C.At (nameOf M h)⟩ M b q h r us I m G → D (nameOf M h) us G.term b q r I m G → Rest Φ G.term b q r ∧ HeadSays M b q ∧
      @NestShown Φ C.B (seenStat C) ⟨Needs C.B (nameOf M h), C.At (nameOf M h)⟩ _ M us I G.term b q r m G) :
    OpOk P C .bblock := by
  intro m₀ G as n hI₀
  unfold Runs; rw [X.bblock]
  refine wp_seq (wp_noPair hI₀ fun m hI => ?_)
  have b32 : ∀ i, rd m .bs i < 2 ^ 32 := fun i => rd_lt m .bs i
  obtain ⟨b, hb⟩ : ∃ b : Nat → Nat, ∀ i, rd m .bs i = b i := ⟨_, fun _ => rfl⟩
  simp only [hb] at b32
  obtain ⟨q, h6⟩ : ∃ q, b 6 = q := ⟨_, rfl⟩
  obtain ⟨r, h7⟩ : ∃ r, b 7 = r := ⟨_, rfl⟩
  have hq : q < 2 ^ 32 := h6 ▸ b32 6
  have hr : r < 2 ^ 32 := h7 ▸ b32 7
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need ?_)))))))
  generalize hl : set (set (set (args as) 0 _) 1 _) 2 _ = l
  have z0 : l 0 = q := by subst hl; simp [set, Exp.eval, hb, h6]
  have z1 : l 1 = r := by subst hl; simp [set, Exp.eval, hb, h7]
  have q4 := b32 (q + 4)
  have z2 : l 2 = typeRow b (b (q + 4)) 0 := by
    subst hl
    simp only [set, Exp.eval, hb, h6, Nat.reduceEqDiff, ite_true, ite_false, typeRow]
    rw [show (q + 4) % 2 ^ 64 = q + 4 by omega]; exact congrArg b (by omega)
  clear hl
  have hT := hI.tabs
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => H.cells hT .gc (by decide) _
  have r32 : typeRow b (b (q + 4)) 0 < 2 ^ 32 := b32 _
  have he := epoch_lt hI
  rintro ⟨g1, g2, g3, g4, g5⟩
  simp only [Cnd.holds, Exp.eval, epochRowE, gcE_eval, z0, z1, z2, gc, hb] at g1 g2 g3 g4 g5
  rw [row_lt he hr] at g5
  rw [show (q + 0) % 2 ^ 64 = q by omega] at g4
  have g1 : typeRow b (b (q + 4)) 0 + 1 = r := by omega
  obtain ⟨h, hh⟩ : ∃ h, gcAt M (typeRow b (b (q + 4)) 0) 0 = h := ⟨_, rfl⟩
  rw [hh] at g3
  let _ := seenStat C
  refine wp_seq (wp_store ?_)
  simp only [Exp.eval, epochRowE, z1]
  rw [epochRow_eval he hr]
  have S₁ := limit_step R hI hr (Nat.not_lt.mp g5)
  have l₁ := limit_new (m := m) hr he
  have c₁ : ∀ c, c ≠ .gl → ∀ i, rd (wr m .gl 96 (epoch m * 2 ^ 32 + r)) c i = rd m c i := fun c hc i => rd_wr_col hc _ _ _ _
  generalize wr m .gl 96 (epoch m * 2 ^ 32 + r) = m₁ at S₁ l₁ c₁ ⊢
  refine wp_seq (wp_soil R (S₁ 0).inv fun m₂ S₂ E₂ _ => wp_seq ?_)
  have I₂ : Inv m₂ G C.B := (S₂ 0 0).step.inv
  have T₂ := I₂.tabs
  have c₂ : ∀ c, c ≠ .gl → ∀ i, rd m₂ c i = rd m c i := fun c hc i => (E₂.2 c hc i).trans (c₁ c hc i)
  have b₂ : ∀ i, rd m₂ .bs i = b i := fun i => (c₂ .bs (by decide) i).trans (hb i)
  have G0 := term_noBound hI
  refine wp_mono (staticP_ok (P := P) N R I₂ b₂ z0 z1 (z2 ▸ hh) hq
    (F := fun rb => Φ.home `Eq = nameOf M h → nameOf M h = `Eq ∨ rb.types.length ≠ 1) (fun l' rb L h1 h2 h3 => hstd I₂ b₂ ((L 0 (by decide)).trans z0) hq h1 h2 h3) n) ?_
  rintro m' l₂ ⟨e, L₂, rb, Pa, eqn, notes⟩
  obtain rfl : m₂ = m' := e.symm
  have hW : RowsOf M rb (b (q + 3)) (typeRow b (b (q + 4))) (ctorCount b (b (q + 4))) (ctorRow b (b (q + 4))) := by
    obtain ⟨-, r', h1, h2⟩ := Pa.link
    cases Pa.decl.symm.trans h1; exact h2
  have hpar : rb.params = namesOf M (b q) := by rw [← g4]; exact (rows_params hW).1
  let _ : Need C.B := ⟨Needs C.B (nameOf M h), C.At (nameOf M h)⟩
  have z0 : l₂ 0 = q := (L₂ 0 (by decide)).trans z0
  have z1 : l₂ 1 = r := (L₂ 1 (by decide)).trans z1
  refine wp_seq (call_of (fun k _ => (X.self k m₂ G _ I₂ (rd_lt m₂ .cl _)).spares X.cells X.has.2.2.1) ?_)
  rintro m₃ I ⟨⟨G₃, us, S₃, hI32, i₃, par⟩, a₃⟩
  have names : namesAt nm m₂ (rd m₂ .cl r) = rb.params := by
    have e : rd m₂ .ci h = r := (c₂ .ci (by decide) h).trans g3
    have nh : h ≤ lastName M := hh ▸ (hW.typeWf 0 hW.pos).name
    obtain ⟨A, h1, -⟩ := (R.get T₂).type h (nameOf M h) (H.name T₂ nh) (by rw [e]; omega)
    have h2 := stated_first Pa.decl (hW.type_get hW.pos) (congrArg (nameOf M) hh)
    rw [e] at h1
    exact congrArg Prod.fst (Option.some.inj (h1.symm.trans h2))
  simp only [Exp.eval, z1] at i₃ par
  rw [names] at i₃ par
  refine wp_seq (call_of (fun k _ => (X.base k m₃ G₃ I (S₃ 0).inv (by rw [i₃]; rfl) hI32).spares X.cells X.has.2.2.2) ?_)
  rintro m₄ _ ⟨⟨G₄, E, τ, S₄, me₄, c₄⟩, a₄⟩
  have t₄ : G₄.term = G.term := S₄.grow.ghost.term.trans (S₃ 0).grow.ghost.term
  have b₄ : ∀ i, rd m₄ .bs i = b i := fun i => (a₄.1 .bs (by simp) (by decide) i).trans ((a₃.1 .bs (by simp) (by decide) i).trans (b₂ i))
  have i₄ : In C.B rb.params us I b ([]) m₄ G₄ :=
    ⟨S₄.inv, ⟨E, τ, c₄, .nil⟩, me₄, S₄.grow.ghost.inst i₃, b₄, fun p hp u hu => Pa.need p hp u (t₄ ▸ hu)⟩
  rw [← t₄] at Pa
  refine wp_seq (wp_steps N T (fun k _ => X.steps k) X.quiet X.bstep X.bform X.bgroup X.bplace X.bcont X.cells X.has.1 X.has.2.1 (hrecs n _)
    (fun i t ⟨⟨_, _, h1, h2, _⟩, _⟩ => by cases i.inst.symm.trans h1; exact h2) i₄
    (by simp [set, z0]) h6 rfl par.whole Pa ?_)
  rintro m₅ l₅ ⟨G₅, S₅, i₅, rest, link, conts, own, says⟩
  have t₅ : G₅.term = G₄.term := S₅.step.grow.ghost.term
  rw [← t₅] at rest link conts own says Pa
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq (wp_need fun ⟨k1, k2, k3⟩ => ?_)))))
  generalize hl : set (set l₅ 0 _) 1 _ = l₆ at k1 k2 k3 ⊢
  have y0 : l₆ 0 = r := by subst hl; simp [set, Exp.eval, i₅.bs, h7]
  have y1 : l₆ 1 = q := by subst hl; simp [set, Exp.eval, i₅.bs, h6]
  clear hl
  have T₅ := i₅.inv.tabs
  simp only [Cnd.holds, Exp.eval, epochRowE, y0] at k1 k2 k3
  have lim : limit m₅ = r := limit_same hr k1 (epoch_lt i₅.inv)
  have hrc : C.record r = some (nameOf M h) := by
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((R.get T₅).known r (Nat.not_lt.mp k3) (by omega) (by omega))
    rw [Nat.mod_eq_of_lt hr] at hc
    rw [hc, RH.name hc, show r - 1 = typeRow b (b (q + 4)) 0 by omega, hh]
  have row₂ := (R.get T₂).row _ _ hrc
  have row₅ := (R.get T₅).row _ _ hrc
  refine wp_seq (wp_mono (sideP_ok (H := H) R i₅.inv i₅.bs y0 y1 hq Pa.decl hW hrc lim (RH.proof Pa.decl) k2 (fun o => ?_)
    fun a ha => ⟨(notes a ha).1, (notes a ha).2.1, fun h => row₅.2.2.1.mp (row₂.2.2.1.mpr ((notes a ha).2.2 h))⟩) fun _ _ h => wp_open R h)
  have K : Parts C.B M b q h rb us I m₅ G₅ := {
    passes := Pa, link := link, conts := conts, own := own, says := says, whole := par, params := hpar, owed := ⟨o, fun _ _ _ h1 h2 => by
      cases i₅.inst.symm.trans h2
      have ⟨_, _, h3, h4, _⟩ := h1
      cases h2.symm.trans h3
      exact ⟨h4, fun w hw => Seen.fits h1 (lim.trans row₅.2.1.symm) par h2 w hw⟩⟩
    zero := by rw [t₅, t₄]; exact G0
    levels := fun t ⟨⟨_, _, h1, h2, _⟩, _⟩ => by cases i₅.inst.symm.trans h1; exact h2
    consts := fun t ⟨⟨_, _, _, _, _, _, h5⟩, hn⟩ a ha => ⟨hn ha, fun e => by
      have h6 := (h5 a ha).2.1
      rw [show a = nameOf M h from e, lim, row₅.2.1] at h6
      exact Nat.lt_irrefl _ h6⟩ }
  obtain ⟨k1, k2, k3⟩ := hrest K rest
  have : Relevels (Need.worlds C.B) := hB.relevels (nameOf M h)
  exact hB.accept Pa.decl fun w h1 h2 => K.delivered hp C.facts hB.earlier k1 k2 k3 eqn h1 h2

end whole

end

end Soulgem.R.Blk
