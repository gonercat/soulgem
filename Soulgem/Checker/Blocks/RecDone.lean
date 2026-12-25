module

public import Soulgem.Checker.Blocks.RecSmall

@[expose] public section

namespace Soulgem.R.Blk

open Metalean

structure RecDone (M : Mem) (ps : List Name) (us : List RawLevel) (T : Nat → Option Tree) (b : Nat → Nat) (q : Nat) : Prop where
  head : HeadSays M b q
  recur : RecurSays M T b q
  levels : ∃ z p, LevSays ps us T b q z p ∧ FlagsSay M T b q z p (moreLevels M b q)

def moreE (q : Exp) : Exp := L .dw (gcE (at_ (at_ q 10) 2) 5) ⊟ L .dw (gcE (at_ (at_ q 4) 11) 5)

def recChkP : Stmt :=
  0 ≔ L .bs #6 ;; recHeadP 1 (&0) ;; recurP 1 (&0) ;; levP ;; flagsP 3 (&0) (&2) (&1) (moreE (&0))

section
variable {Φ : Table} {B : Blocks Φ} [Stat B] [Need B] [Tabs B] {P : Fn → Stmt} {n : Nat} {m M : Mem} {G : Ghost} {l : Loc} {I : Nat}
  {ps : List Name} {us : List RawLevel} {b : Nat → Nat} {S : List Fn} {fl : File}

theorem more_is {x q : Nat} {e : Exp} (hM : ∀ c ∈ fileCols, ∀ i, rd m c i = rd M c i) (hb : ∀ i, rd m .bs i = b i) (hq : Is m l x e q) (hH : HeadSays M b q) :
    Is m l x (moreE e) (moreLevels M b q) := ⟨fun l' L => by
  have e1 : (at_ (at_ e 10) 2).eval m l' = recRow b (b (q + 10)) 0 := (at_is hb (at_is hb hq 10) 2).get _ L
  have e2 : (at_ (at_ e 4) 11).eval m l' = typeRow b (b (q + 4)) 0 := (at_is hb (at_is hb hq 4) 11).get _ L
  have gc : ∀ j i, gcAt m j i = gcAt M j i := fun j i => hM .gc (by decide) _
  have h1 := hH.first.length
  have h2 : rd M .dw (gcAt M (recRow b (b (q + 10)) 0) 5) < 2 ^ 32 := rd_lt M .dw _
  simp only [moreE, Exp.eval, gcE_eval, e1, e2, gc, hM .dw (by decide), moreLevels] at h1 ⊢
  omega⟩

theorem wp_recChk (N : Naming) [CmpHost N B] [H : FileHost B M fl] (T : Terms B) (C : ∀ k < n, StepCalls B P k) (Z : ∀ k < n, ZeroSpec B P k) (O : OneSpec B)
    (hO : Spares P outer own (8 :: 9 :: Stat.gls B)) (hb : Spares P S ([.bs]) ([])) (hS : Fn.linst ∈ S) {As : List Tree} (h : In B ps us I b As m G)
    {q : Nat} (h6 : b 6 = q) :
    wp P (fun _ => True) n recChkP (fun m' l' => l' 0 = q ∧ Ends B ps us I b m G As (fun _ _ => RecDone M ps us G.term b q) m') m l := by
  have cs := fun c hc i => H.cells h.inv.tabs c hc i
  refine wp_seq (wp_set ?_)
  generalize hl : set l 0 (Exp.eval m l (L .bs #6)) = l₁
  have h0 : l₁ 0 = q := by rw [← hl, ← h6, ← h.bs]; rfl
  have q0 : Is m l₁ 1 (&0) q := .var (by decide) h0
  refine wp_seq (wp_mono (recHeadP_ok cs h.bs q0 n) ?_)
  rintro _ l₂ ⟨rfl, L₂, r2⟩
  refine wp_seq (wp_mono (recurP_ok N h.inv cs h.bs (by decide) (q0.mono L₂ (Nat.le_refl _)) n) ?_)
  rintro _ l₃ ⟨rfl, L₃, r3⟩
  refine wp_seq (wp_lev T C Z O hO hb hS h ((L₃ 0 (by decide)).trans ((L₂ 0 (by decide)).trans h0)) fun m₄ l₄ E z₄ => ?_)
  obtain ⟨G₁, S₁, i₁, lv⟩ := E
  have T₁ : G₁.term = G.term := S₁.step.grow.ghost.term
  have cs₁ := fun c hc i => H.cells i₁.inv.tabs c hc i
  have q₁ : Is m₄ l₄ 3 (&0) q := .var (by decide) z₄
  refine wp_mono (flagsP_ok N i₁.inv cs₁ i₁.bs (by decide) q₁ (.var (by decide) rfl) (.var (by decide) rfl) (more_is cs₁ i₁.bs q₁ r2) n) ?_
  rintro _ l₅ ⟨rfl, L₅, r5⟩
  exact ⟨(L₅ 0 (by decide)).trans z₄, G₁, S₁, i₁, r2, r3, _, _, lv, T₁ ▸ r5⟩

end

section
variable {Φ : Table} [Stat (theBlocks Φ)] [Need (theBlocks Φ)] [Tabs (theBlocks Φ)] {us : List RawLevel} {I q : Nat} {m M : Mem} {G : Ghost}
  {T : Nat → Option Tree} {b : Nat → Nat} {r : RawBlock} {f : File}
  (S : BlockSays (theBlocks Φ) r.params us I T b q m G) (hO : Owed m G (theBlocks Φ)) (h0 : T noBound = none) (hl : us.length = r.params.length)
  (W : Whole r.params us) (hL : Linked Φ M T b q r) (hr : RecsAt b M r (b (q + 9)) (b (q + 10))) (D : RecDone M r.params us T b q)
include S hO h0 hl W hL hr D

theorem RecDone.recsOK (hP : Passed f Φ)
    (types : TypesSame Φ M T b q r) (rules : RulesSame Φ M T b q r) : RecsOK (skelAt T b q) Φ r (Annot Φ) := by
  obtain ⟨z, p, V, F⟩ := D.levels
  refine Blk.recsOK hL D.head hP (fun k hk h => kFits S hO h0 hl W V hL D.head hr F.k hk h) hr (fun h => ?_) types rules
  refine large S hO h0 hl W V F.large fun e => h (List.eq_nil_of_length_eq_zero ?_)
  rw [elimNames_length D.head, e]

omit S hO h0 hl W in
theorem RecDone.levels_ok (hn : (elimNames M b q ++ r.params).Nodup)
    (types : TypesSame Φ M T b q r) : ∀ R ∈ r.recs, R.params.Nodup ∧ R.type.levelsIn R.params := by
  intro R hR
  obtain ⟨k, hk, rfl⟩ := exists_class hL D.head hr hR
  rw [recAt_params hL D.head hk]
  exact ⟨hn, (types k hk).1⟩

omit S hO h0 hl W in
theorem RecDone.nested : r.types.length + r.nnested = ((skelAt T b q).classes Φ r).length :=
  hr.count.symm.trans (classes_length hL D.head).symm

theorem RecDone.flags {s : Nat} {t : IndType} {R : RType} (ht : r.types[s]? = some t) (hR : ((skelAt T b q).open_ (b := r)).types[s]? = some R) :
    FlagsSyn ((skelAt T b q).open_ (b := r)) Φ r s t
      (((skelAt T b q).open_ (b := r)).level.eval (levelAt r.params : Name → Level r.params.length) = .zero ∧ ∃ C, R.ctors = [C] ∧ C.fields = []) := by
  obtain ⟨z, p, V, F⟩ := D.levels
  obtain ⟨a, hN, F'⟩ := F.types
  exact Blk.flags S hO h0 hl W V hL D.head hr hN F' ht hR

end

end Soulgem.R.Blk
