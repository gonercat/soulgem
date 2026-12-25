module

public import Soulgem.Checker.StoreFile
public import Soulgem.Checker.Blocks.BlkRest
public import Soulgem.Checker.Blocks.BlkStd
public import Soulgem.Checker.StoreTerms
public import Soulgem.Checker.StoreMake

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {C : Fixed Φ} {o : Origin C} {pn : Nat → Name} {P : Fn → Stmt} {S R L K : List Fn} {recs : Stmt}

structure BlkProg (P : Fn → Stmt) (K : List Fn) (recs : Stmt) : Prop where
  bstep : P .bstep = Blk.bstepP
  bform : P .bform = Blk.bformP
  bgroup : P .bgroup = Blk.bgroupP
  bplace : P .bplace = Blk.bplaceP Blk.recP
  bblock : P .bblock = Blk.blockP Blk.stdP recs
  cells : Spares P K ([.bs]) ([])
  has : Fn.bstep ∈ K ∧ Fn.linst ∈ K ∧ Fn.self ∈ K ∧ Fn.base ∈ K

theorem blk_calls (h : AllFns P S R) (hB : BlkFns P L) (inj' : Function.Injective pn) (X : BlkProg P K recs) :
    @Blk.BlkCalls Φ o.nm C (full o pn) P K Blk.stdP recs :=
  let _ := full o pn
  { bstep := X.bstep, bform := X.bform, bgroup := X.bgroup, bplace := X.bplace, bblock := X.bblock, cells := X.cells, has := X.has
    self := fun _ => selfSpec (fits_all (nm := o.nm) (pn := pn) (others_free (o := o))) h.link.levels o.inj inj'
    base := (marking (C := C) (pn := pn) h o.inj).base
    steps := steps h hB o.inj inj'
    quiet := h.link.outer }

theorem Origin.rows (o : Origin C) : Blk.RowHost C o.M where
  name h := by
    rw [o.record, GateR.ownRecord] at h
    split at h
    · cases h; rfl
    · cases h
  proof h := by rw [o.proof]; exact o.passed.block_proof h

theorem block_rest [T : Tabs C.B] [Stat C.B] [Blk.Need C.B] {M : Mem} {f : File} {b : Nat → Nat} {q h : Nat} {r : RawBlock} {us : List RawLevel} {I : Nat} {m : Mem}
    {G : Ghost} (hC : C.B = theBlocks Φ) (hP : Passed f Φ)
    (K : Blk.Parts C.B M b q h r us I m G) (D : Blk.RecDone M r.params us G.term b q) (E : Blk.RecTerms Φ M G.term b q r) : Blk.Rest Φ G.term b q r := by
  revert T K
  rename_i i1 i2
  revert i1 i2
  rw [hC]
  intro _ _ _ K
  exact K.rest hP D E

theorem block_op (h : AllFns P S R) (hB : BlkFns P L) (inj' : Function.Injective pn)
    (X : BlkProg P K (Blk.recChkP ;; Blk.termsP ;; Blk.nestP)) :
    @OpOk Φ P C (full o pn) .bblock := by
  let _ := full o pn
  let _ : Blk.CmpHost (naming o.nm) C.B := cmp_full
  let _ : Blk.NameHost (naming o.nm) C.B := names_full
  let _ := file_full (o := o) (pn := pn)
  let _ := lev_full (o := o) (pn := pn)
  let _ := cont_full (o := o) (pn := pn)
  have fits := fits_all (nm := o.nm) (pn := pn) (others_free (o := o))
  have hr : RecHost o.nm C := host_levels (nm := o.nm) (pn := pn) others_bears
  refine Blk.block_ok (naming o.nm) terms_full hr o.rows C.blocks C.proper (blk_calls h hB inj' X)
    (fun hI hb h0 hq hd hL _ => Blk.stdP_ok hI hb h0 hq hd hL) (fun n c => ?_) (fun {_ _ h' _ _ _ _ _} K D => ?_)
    (D := fun c us T b q r I m G => Blk.RecDone o.M r.params us T b q ∧ Blk.RecTerms Φ o.M T b q r ∧
      @Blk.NestShown Φ C.B (seenStat C) ⟨Soulgem.Needs C.B c⟩ _ o.M us I T b q r m G)
  · let _ : Stat C.B := seenStat C
    let _ : Blk.Need C.B := ⟨Soulgem.Needs C.B c⟩
    intro ps us I b m G l q h' r
    exact Blk.recs_spec (nm := o.nm) (naming o.nm) terms_full (fun k _ => steps h hB o.inj inj' k) X.bstep X.bform X.bgroup X.bplace X.has.1 (fun k _ => Blk.zero_spec hr h.link.levels fits inj')
      (Blk.one_spec fits) h.link.outer X.cells X.has.2.1 terms_ok
  · let _ : Stat C.B := seenStat C
    let _ : Blk.Need C.B := ⟨Soulgem.Needs C.B (nameOf o.M h')⟩
    exact ⟨block_rest C.blocks o.passed K D.1 D.2.1, D.1.head, D.2.2⟩

def fileOps : List Fn := searchOps ++ [.bcmp, .benv, .bclear, .bblock, .note, .nodes, .make]

theorem file_ops (h : AllFns P S R) (hB : BlkFns P L) (hM : P .make = remakeP) (inj' : Function.Injective pn)
    (X : BlkProg P K (Blk.recChkP ;; Blk.termsP ;; Blk.nestP))
    {Φ : Table} (C : Fixed Φ) : ∀ f ∈ fileOps, Owes P (allTables pn) C f := by
  intro f hf
  simp only [fileOps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact search_ok h inj' C f hf
  · exact cmp_owes h hB inj' _ (by simp)
  · exact cmp_owes h hB inj' _ (by simp)
  · exact cmp_owes h hB inj' _ (by simp)
  · exact opOk_ex fun _ => block_op h hB inj' X
  · exact cmp_owes h hB inj' _ (by simp)
  · intro m G as n _
    unfold Runs; rw [hB.nodes]; exact nodes_stops
  · exact opOk_ex fun o => make_ok h o.inj hM

end Soulgem.R
