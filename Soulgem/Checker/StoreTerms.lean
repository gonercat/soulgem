module

public import Soulgem.Checker.StoreTabs
public import Soulgem.Checker.Blocks.RecWhole
public import Soulgem.Checker.StoreFile

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {C : Fixed Φ} {o : Origin C} {pn : Nat → Name}

theorem fileTab_full {m : Mem} {G : Ghost} (h : (full o pn).holds m G) : FileTab o.M m G := h.2.2.2.2.2.2.2.2.2.1

theorem full_sort {m : Mem} {G : Ghost} {t : Nat} {u : RawLevel} (h : (full o pn).holds m G) (ht : G.term t = some (.sort u)) :
    idxOf (rd m .nd t) < Levels.nfile m ∧ u = (Levels.flev m (idxOf (rd m .nd t))).raw o.nm := by
  let _ := seenStat C
  have R : Rows m G C.B := h.2.2.1
  have k : rd m .nd t / 2 ^ 58 = 49 := by have := (R.term _ _ ht).2; cases this; assumption
  have e := (h.2.1 : Recs o.nm C m G).toStated.sort _ _ ht k
  exact ⟨e.1, by injection e.2⟩

theorem terms_host : @Blk.TermsHost (naming o.nm) Φ C.B (full o pn) o.M := by
  refine @Blk.TermsHost.mk (naming o.nm) Φ C.B (full o pn) o.M (fun {m G p} h hp => ?_) (fun h => h) (fun {m G t u} h ht h0 => ?_)
    fun {m G t u} h ht h0 h1 => ?_
  · have e := (fileTab_full h).cells .dw (by decide)
    simp only [namesAt, Levels.names, namesOf, items, List.map_map, e]
    refine List.map_congr_left fun j hj => ?_
    rw [Function.comp, show p + (j + 1) = p + 1 + j by omega]
    exact o.list _ (hp _ (List.mem_map_of_mem hj))
  · rw [(full_sort h ht).2, h0, Levels.flev, Levels.tr_zero]; rfl
  · obtain ⟨h2, h3⟩ := full_sort h ht
    have F := fileTab_full h
    have h4 := F.levels _ (Nat.pos_of_ne_zero h0) h2
    simp only [LevelWf, h1, ite_true, lastName, F.counts 144 (by decide)] at h4
    rw [h3, Levels.flev, Levels.tr_eq _ h0, Levels.kd, h1]
    exact congrArg RawLevel.param (o.list _ h4)

theorem terms_ok {P : Fn → Stmt} {n : Nat} {c : Name} : @Blk.TermsSpec Φ C.B (full o pn) (seenStat C) ⟨Soulgem.Needs C.B c, C.At c⟩ P n o.M Blk.termsP := by
  let _ := full o pn
  let _ : Blk.CmpHost (naming o.nm) C.B := cmp_full
  let _ : Blk.NameHost (naming o.nm) C.B := names_full
  let _ := file_full (o := o) (pn := pn)
  let _ := cont_full (o := o) (pn := pn)
  let _ := terms_host (o := o) (pn := pn)
  let _ : Stat C.B := seenStat C
  let _ : Blk.Need C.B := ⟨Soulgem.Needs C.B c, C.At c⟩
  exact fun {_ _ _ _ _ _ _ _ _} => Blk.terms_spec (B := C.B) (M := o.M) (naming o.nm)

end Soulgem.R
