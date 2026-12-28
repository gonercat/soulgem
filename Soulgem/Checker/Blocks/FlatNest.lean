module

public import Soulgem.Checker.Blocks.SelfArgs
public import Soulgem.Checker.Blocks.FlatCells
public import Soulgem.Checker.Blocks.FlatPos
public import Soulgem.Checker.Blocks.RecFlags

/-! Cell 20 of the block leads to the table of the second block, whose cells are those of the first if there are no
containers. -/

@[expose] public section

namespace Soulgem

namespace DSkel

variable (S : DSkel) (e : List Bool) {Φ : Table} (Y : Judgements Φ) (D : Set Name) (ps : List Name) (ls : List RawLevel)

theorem occ_eta : ({ S with eta := e } : DSkel).OccAt Y D ps ls = S.OccAt Y D ps ls := by
  funext Δ g J Ds
  exact propext ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem holds_eta : ({ S with eta := e } : DSkel).Holds Y D ps ls = S.Holds Y D ps ls := by
  funext Δ g o φs
  unfold Holds
  rw [occ_eta]
  rfl

variable {S Y D ps ls}

theorem Groups.eta (G : S.Groups Y D ps ls) : ({ S with eta := e } : DSkel).Groups Y D ps ls where
  params := G.params
  types := G.types
  sorts := G.sorts
  arity := G.arity
  own := by rw [holds_eta]; exact G.own
  insts g J hJ := by
    obtain ⟨h1, h2, h3, h4⟩ := G.insts g J hJ
    exact ⟨h1, { h2 with toOccAt := by rw [occ_eta]; exact h2.toOccAt }, by rw [holds_eta]; exact h3, h4⟩

end DSkel

end Soulgem

namespace Soulgem.R.Blk

def posP : Stmt :=
  1 ≔ at' (&0) 20 ;; 2 ≔ L .bs (&1) ;; 3 ≔ at' (&1) 18 ;; 4 ≔ at' (&1) 19 ;; stepsP 5 (&3) (&4) ;; shownP 5 (&2) (&3) (&4) ;;
  forP 5 (at' (&0) 6) (6 ≔ at' (at' (nth (at' (&0) 7) (&5)) 4) 11 ;; need (flagE (&6) 4 ≐ #0))

def NoK (M : Mem) (b : Nat → Nat) (q : Nat) : Prop := ∀ g < b (q + 6), flagAt M (typeRow b (b (b (q + 7) + 16 * g + 4)) 0) 4 = 0

theorem posP_ok {Φ : Table} {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {m M : Mem} {G : Ghost} {l : Loc} {us : List RawLevel} {ps : List Name} {I : Nat}
    {b : Nat → Nat} {q : Nat} {fl : File} (N : Naming) [CmpHost N B] [FileHost B M fl] (hI : Inv m G B) (hb : ∀ i, rd m .bs i = b i)
    (h0 : l 0 = q) (q32 : q < 2 ^ 32) (H : BlockSays B ps us I G.term b (b (b (q + 20))) m G) :
    Shows P m 1 posP l (ShownSays Φ G.term b (b (b (q + 20))) ∧ NoK M b q) := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => hb i ▸ rd_lt m .bs i
  have fl : ∀ j i, flagAt m j i = flagAt M j i := fun j i => by
    rw [flagAt, show gcAt m j 10 = gcAt M j 10 from FileHost.cells hI.tabs .gc (by decide) _]; rfl
  have v0 : Val m 1 l (&0) q := .loc h0 (by omega)
  refine .let_ (Nat.le_refl _) fun l1 L1 e1 => .let_ (Nat.le_refl _) fun l2 L2 e2 => .let_ (Nat.le_refl _) fun l3 L3 e3 => .let_ (Nat.le_refl _) fun l4 L4 e4 => ?_
  have v1 : Val m 2 l1 (&1) (b (q + 20)) := .loc (e1.trans (v0.more hb (by omega) 20 (by decide)).now) (by omega)
  have v2 : Val m 3 l2 (&2) (b (b (q + 20))) := .loc (e2.trans (v1.cell hb).now) (by omega)
  have v1' := (v1.on L2 (Nat.le_refl _)).up (y := 3) (by omega)
  have X := b32 (q + 20)
  have v3 : Val m 4 l3 (&3) (b (b (q + 20) + 18)) := .loc (e3.trans (v1'.more hb (by omega) 18 (by decide)).now) (by omega)
  have v1' := (v1'.on L3 (Nat.le_refl _)).up (y := 4) (by omega)
  have v4 : Val m 5 l4 (&4) (b (b (q + 20) + 19)) := .loc (e4.trans (v1'.more hb (by omega) 19 (by decide)).now) (by omega)
  have v2 := (((v2.on L3 (Nat.le_refl _)).up (y := 4) (by omega)).on L4 (Nat.le_refl _)).up (y := 5) (by omega)
  have v3 := (v3.on L4 (Nat.le_refl _)).up (y := 5) (by omega)
  have v0 := (v0.on (L1.trans ((L2.mono (by omega)).trans ((L3.mono (by omega)).trans (L4.mono (by omega))))) (Nat.le_refl _)).up (y := 5) (by omega)
  refine .lower (k := 5) ?_ (by omega)
  intro n
  refine wp_seq (wp_mono (stepsP_ok N hI hb v3 v4 (b32 _) (b32 _) n) ?_)
  rintro m' l5 ⟨e, L5, h5⟩
  obtain rfl := e.symm
  refine wp_seq (wp_mono (shownP_ok hI hb (v2.on L5 (Nat.le_refl _)) (b32 _) (v3.on L5 (Nat.le_refl _)) (v4.on L5 (Nat.le_refl _)) (b32 _) h5
    (fun p hp i hi f hf j hj => H.piAt_eq hp hi hf hj) n) ?_)
  rintro m' l6 ⟨e, L6, h6⟩
  obtain rfl := e.symm
  have v0 := v0.on (L5.trans L6) (Nat.le_refl _)
  refine wp_mono (Shows.all (C := fun g => flagAt M (typeRow b (b (b (q + 7) + 16 * g + 4)) 0) 4 = 0) (Nat.le_refl _) (v0.at_ hb (by omega) 6)
    (by have := b32 (q + 6); omega) (fun g hg l7 L7 e7 => .let_ (Nat.le_refl _) fun l8 L8 e8 => .need fun h => ?_) n) ?_
  · have g32 : g < 2 ^ 32 := Nat.lt_trans hg (b32 _)
    have v0 := (v0.on L7 (Nat.le_refl _)).up (y := 6) (by omega)
    have a := (v0.at_ hb (by omega) 7).nth (.loc e7 (by omega)) (b32 _) g32
    have c := b32 (q + 7)
    have d := b32 (b (q + 7) + 16 * g + 4)
    have e8 := e8.trans ((a.at_ hb (by omega) 4).at_ hb (by omega) 11).now
    have h : (flagE (&6) 4).eval m l8 = 0 := h
    rw [flagE_eval, fl] at h
    rw [show typeRow b (b (b (q + 7) + 16 * g + 4)) 0 = l8 6 from e8.symm]
    exact h
  · rintro _ l7 ⟨rfl, L7, h7⟩
    exact ⟨rfl, L5.trans (L6.trans L7), h6, h7⟩

def nestP : Stmt :=
  0 ≔ L .bs #6 ;; 0 ≔ L .bs (at' (&0) 20) ;; when (.not (&0 ≐ L .bs #6)) (bblockP (need (at' (&0) 6 ≐ #0)) .skip) ;; 0 ≔ L .bs #6 ;; posP ;; flatP

variable {Φ : Table}

def classVar (T : Nat → Option Tree) (Φ : Table) (b : Nat → Nat) (q : Nat) (r : RawBlock) (i : Nat) : Option (Nat × Nat) :=
  if i < b (q + 9) then ((skelAt T b q).classes Φ r)[b (q + 9) - 1 - i]? else none

structure NestShown (Φ : Table) (B : Judge Φ) [Stat B] [Need B] [Tabs B] (M : Mem) (us : List RawLevel) (I : Nat) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat)
    (r : RawBlock) (m : Mem) (G : Ghost) : Prop where
  says : BlockSays B r.params us I T b (b (b (q + 20))) m G
  flat : FlatSays Φ T b M (nameOf M (gcAt M (recRow b (b (q + 10)) 0) 0)) q (b (q + 20)) (b (b (q + 20))) (b (b (q + 20) + 1)) (classVar T Φ b q r)
  shown : ShownSays Φ T b (b (b (q + 20)))
  noK : NoK M b q

section
variable {B : Judge Φ} [B.Lawful] [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m M : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {us : List RawLevel} {b : Nat → Nat} {S : List Fn} {q : Nat} {r : RawBlock} {fl : File}

theorem nest_ok (N : Naming) [CmpHost N B] [NameHost N B] {nm : Nat → Name} [LH : LevHost nm B] [FileHost B M fl] [ContHost B M] (T : Terms B) (C : ∀ k < n, StepCalls B P k)
    (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hP : P .bstep = bstepP) (hF : P .bform = bformP) (hG : P .bgroup = bgroupP) (hB : P .bplace = bplaceP) (hK : P .bcont = bcontP)
    (hb : Spares P S ([.bs]) ([])) (hbS : Fn.bstep ∈ S) (hS : Fn.linst ∈ S) (h0 : In B r.params us I b ([]) m G) (h6 : b 6 = q)
    (h : BlockSays B r.params us I G.term b q m G) (Y : Linked Φ M G.term b q r) (HH : HeadSays M b q)
    (K : ∀ g < b (q + 6), ∃ c ls r', ContOk Φ r.params us G.term b (b (q + 7) + 16 * g) (lvAt G.term (b (q + 5))) c ls r')
    (hn : gcAt M (recRow b (b (q + 10)) 0) 0 ≤ lastName M) :
    wp P (fun _ => True) n nestP (fun m' _ => Ends B r.params us I b m G ([]) (fun m' G' => NestShown Φ B M us I G.term b q r m' G') m') m l := by
  have b32 : ∀ i, b i < 2 ^ 32 := fun i => h0.bs i ▸ rd_lt m .bs i
  have hq : q < 2 ^ 32 := h6 ▸ b32 6
  refine wp_seq (wp_set (wp_seq (wp_set (wp_seq ?_))))
  generalize hl : set (set l 0 _) 0 _ = l₁
  have z1 : l₁ 0 = b (b (q + 20)) := by
    subst hl; simp only [set, ite_true, Exp.eval, h0.bs, h6]
    rw [show (q + 20) % 2 ^ 64 = q + 20 by omega]
  clear hl
  have hq' := b32 (b (q + 20))
  have last : ∀ {m₁ l₂}, Ends B r.params us I b m G ([]) (fun m' G' => BlockSays B r.params us I G.term b (b (b (q + 20))) m' G') m₁ →
      wp P (fun _ => True) n (0 ≔ L .bs #6 ;; posP ;; flatP) (fun m' _ => Ends B r.params us I b m G ([]) (fun m' G' => NestShown Φ B M us I G.term b q r m' G') m') m₁ l₂ := by
    rintro m₁ l₂ ⟨G₁, S₁, i₁, s⟩
    have T₁ := S₁.step.grow.ghost.term
    have em : nm (gcAt m₁ (b (b (q + 10) + 2)) 0) = nameOf M (gcAt M (recRow b (b (q + 10)) 0) 0) := by
      rw [show gcAt m₁ _ 0 = gcAt M _ 0 from FileHost.cells i₁.inv.tabs .gc (by decide) _]
      exact (LH.name i₁.inv.tabs (FileHost.name i₁.inv.tabs hn)).symm
    refine wp_seq (wp_set (wp_seq (wp_mono (posP_ok N i₁.inv i₁.bs (q := q) (by simp [set, Exp.eval, i₁.bs, h6]) hq (T₁ ▸ s) n) ?_)))
    rintro _ l₃ ⟨rfl, L₃, pos⟩
    rw [T₁] at pos
    refine wp_mono (flatP_ok (nm := nm) (H := ‹FileHost B M fl›) N i₁.inv i₁.bs (q := q) (κ := classVar G.term Φ b q r)
      ((L₃ 0 (by omega)).trans (by simp [set, Exp.eval, i₁.bs, h6])) hq (fun g hg s hs i hi => (Y.record hg).ctorWf s hs i hi)
      (fun g hg s hs => ((Y.record (g := g + 1) hg).typeWf s hs).name) rfl (by rw [T₁]; exact fun g hg => have ⟨_, _, _, h⟩ := K g hg; ⟨_, _, _, lev_names Y hg h⟩)
      (fun p hp => ?_) (fun i hi => ite_eq_right (by omega)) (fun i hi g hg h1 h2 => ⟨b (q + 9) - 1 - i - offAt b q g, ?_⟩) (fun i g s h => ?_) n) ?_
    · rw [← Nat.add_assoc, s.inner p hp]; unfold codeOf; omega
    · have := HH.sums.offs g hg
      have := cell_class (T := G.term) Y HH hg (s := b (q + 9) - 1 - i - offAt b q g) (by omega)
      rwa [show offAt b q g + (b (q + 9) - 1 - i - offAt b q g) = b (q + 9) - 1 - i by omega, ← show classVar G.term Φ b q r i = _ from ite_eq_left hi] at this
    · unfold classVar at h
      split at h
      · next hi =>
        obtain ⟨hg, hs, e, -⟩ := class_cell Y HH h
        have h3 := HH.sums.first_le (Nat.lt_succ_of_le hg) (Nat.succ_ne_zero g)
        have h4 := HH.sums.offs 0 (Nat.zero_le _)
        rw [HH.sums.zero.1, Nat.zero_add, show groupCount b q 0 = b (q + 3) from rfl] at h4
        exact ⟨hi, by rw [e, h4]; omega⟩
      · cases h
    · rintro m₂ l₄ ⟨rfl, L₄, f⟩
      rw [T₁, em] at f
      exact ⟨G₁, S₁, i₁, s, f, pos.1, pos.2⟩
  refine wp_when (fun _ => ?_) fun e => ?_
  · refine wp_mono (wp_bblock (F := b (b (b (q + 20)) + 6) = 0) (W := fun _ _ => True) N T C hO hP hb hbS (fun _ _ _ => trivial) hF hG hB hK hS h0 hq' z1 ?_ ?_) ?_
    · intro m' G' l' h1 h2 h3
      refine .need fun g => ?_
      have g : b (b (b (q + 20)) + 6) = 0 := by
        have g : (at' (&0) 6).eval m' l' = 0 := g
        rwa [ev_at h1.bs (ev_loc h3) (by omega) (by decide)] at g
      exact ⟨g, fun g' hg' => by omega⟩
    · intro m' G' l' _ h1 _ _ _
      exact wp_skip ⟨fun _ _ => rfl, G', SI.refl h1.inv _ _, h1, trivial⟩
    · rintro m₁ l₂ ⟨-, G₁, S₁, i₁, -, s⟩
      exact last ⟨G₁, S₁, i₁, s⟩
  · refine last ⟨G, SI.refl h0.inv _ _, h0, ?_⟩
    have e : b (b (q + 20)) = q := by
      refine Classical.byContradiction fun h => e fun e => h ?_
      have e : (&0).eval m l₁ = (L .bs #6).eval m l₁ := e
      simpa only [Exp.eval, z1, h0.bs, h6] using e
    rwa [e]

end

end Soulgem.R.Blk
