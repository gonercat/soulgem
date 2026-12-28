module

public import Soulgem.Checker.Records.Lev

@[expose] public section

namespace Soulgem.R

variable {Φ : Table} {nm pn : Nat → Name} {C : Fixed Φ} {P : Fn → Stmt}

theorem rows_add {m m' : Mem} {G G' : Ghost} (c : Core m G C.B) (K : Grow m G m' G') (M : G.More G') (q : Calm m m')
    (H : Levels.Holds nm pn m' G') (h : @Rows Φ m G C.B (seenStat C)) : @Rows Φ m' G' C.B (seenStat C) := by
  let _ := seenStat C
  have s : ser m' = ser m := q.gl 2 (by decide) (by decide)
  have g : ∀ i ∈ [4, 8, 96, 97], rd m' .gl i = rd m .gl i := fun i hi =>
    q.gl i (by revert i; decide) (by revert i; decide)
  have p : Pairs m m' := ⟨Nat.le_of_eq (g 8 (by decide)).symm, fun j _ =>
    ⟨q.col .oa rfl (by decide) j, q.col .ob rfl (by decide) j⟩⟩
  have qc : ∀ c ∈ [Col.nd, .lt, .wt, .jt, .jw, .gk, .gt, .gv, .m4], ∀ i, rd m' c i = rd m c i := fun x hx =>
    q.col x (by revert x; decide) (by rintro rfl; revert hx; decide)
  have hn : ∀ I t, Stat.seen C.B m G I t → Stat.seen C.B m' G' I t := fun _ _ (h : Seen C _ _ _ _) =>
    h.mono K.ghost.inst (Nat.le_of_eq (limit_eq (g 96 (by decide)) (g 4 (by decide))).symm) fun h =>
      (g 97 (by decide)).trans (h.trans (g 4 (by decide)).symm)
  have old : ∀ {t k r}, RowOk m G C.B t k r → RowOk m' G' C.B t k r := fun h =>
    h.fwd K c.vals p hn (fun x hx => by rwa [M.hist] at hx) fun x hx => (c.hist _ x hx).2.2
  exact {
    term := fun t tt ht => by
      rw [K.ghost.term] at ht
      obtain ⟨h1, h2⟩ := h.term t tt ht
      exact ⟨h1, h2.same K.ghost.term fun c hc => qc c (by simp at hc ⊢; grind)⟩
    sorts := fun a b t ht => ⟨_, (Levels.sort_some H ht).2⟩
    kept := fun i => by
      rw [qc .gk (by simp), qc .gt (by simp), qc .gv (by simp), s]; exact ⟨(h.kept i).1, old (h.kept i).2⟩
    blank := (qc .m4 (by simp) 1).trans h.blank
    types := fun v iv h0 => by
      have iv' : Is m v := ⟨iv.1, Nat.lt_of_lt_of_eq iv.2 (q.gl 0 (by decide) (by decide))⟩
      rw [qc .m4 (by simp)] at h0 ⊢
      obtain ⟨a, b⟩ := h.types v iv' h0
      exact ⟨K.is a, b.fwd K c.vals p hn iv' a⟩ }

@[reducible] noncomputable def allRecs (C : Fixed Φ) (T : Tabs C.B) (nm pn : Nat → Name) : Tabs C.B :=
  withRecs nm C ((Levels.tabs nm pn C.B).and T)

variable {T : Tabs C.B}

theorem fits_all (hT : T.Free) : @Levels.Fits Φ nm pn C.B ((marks C).and (allRecs C T nm pn)) :=
  @Levels.Fits.mk Φ nm pn C.B ((marks C).and (allRecs C T nm pn)) (fun h => h.2.2.2.1) fun c c' K M q H h =>
    ⟨marks_free C c c' K M q h.1, recs_free c c' K M q h.2.1, rows_add c K M q H h.2.2.1, H, hT c c' K M q h.2.2.2.2⟩

theorem host_levels (hT : Bears C T) : @RecHost Φ nm C ((marks C).and (allRecs C T nm pn)) :=
  host_all (levels_bears.and hT) fun h h1 => h.1.sort_zero h1

theorem hosts_levels (hT : BearsInfer C.B T) :
    @Hosts Φ C.B (seenStat C) ((marks C).and (allRecs C T nm pn)) := hosts_all (levels_bearsInfer.and hT)

structure Needs (C : Fixed Φ) [Tabs C.B] (P : Fn → Stmt) : Prop where
  base : ∀ k, BaseSpec C.B P k
  sort : ∀ k, @SortSpec Φ C.B (seenStat C) _ P k
  eval : ∀ k, EvalSpec C.B P k .eval
  check : ∀ k, @CheckSpec Φ C.B (seenStat C) _ P k
  same : ∀ k, RecSameSpec C.B P k

structure Linked (P : Fn → Stmt) (S : List Fn) : Prop where
  levels : ∀ f ∈ Levels.ops, P f = Levels.prog f
  recs : ∀ f ∈ [Fn.see, .conty, .record, .mark, .typing], P f = recProg (fun _ => .skip) f
  outer : Spares P outer own [8, 9, 96, 97]
  leaves : Leaves P S

variable {S : List Fn}

section
variable (hP : Linked P S) (hF : T.Free) (inj : Function.Injective nm)
include hP hF inj

theorem infer_needs (hB : Bears C T) (k : Nat) :
    @SeeSpec Φ C.B (seenStat C) ((marks C).and (allRecs C T nm pn)) P k ∧
    @ContySpec Φ C.B ((marks C).and (allRecs C T nm pn)) P k := by
  let _ := (marks C).and (allRecs C T nm pn)
  have H := host_levels (nm := nm) (pn := pn) hB
  have hT := fits_all (nm := nm) (pn := pn) hF
  exact ⟨see_ok H (hP.recs _ (by simp)) (fun _ _ => levelsSeen hT hP.levels inj)
    (fun _ _ => linstSeen H hT hP.levels inj) hP.outer, conty_ok H (hP.recs _ (by simp)) fun _ _ => instOf hT hP.levels⟩

theorem records_ok (inj' : Function.Injective pn) (hB : Bears C T) (hN : @Needs Φ C ((marks C).and (allRecs C T nm pn)) P) :
    ∀ f ∈ [Fn.record, .mark, .typing], @OpOk Φ P C ((marks C).and (allRecs C T nm pn)) f := by
  let _ := (marks C).and (allRecs C T nm pn)
  have H := host_levels (nm := nm) (pn := pn) hB
  have hT := fits_all (nm := nm) (pn := pn) hF
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact record_ok H (hP.recs _ (by simp))
      (fun k => ⟨selfSpec hT hP.levels inj inj', hN.base k, hN.sort k, hN.eval k, hN.check k⟩) hP.outer hP.leaves
  · exact mark_ok H (hP.recs _ (by simp)) hN.same
  · exact typing_ok H (hP.recs _ (by simp))
      (fun k => ⟨selfSpec hT hP.levels inj inj', hN.base k, hN.sort k, hN.eval k, hN.check k⟩) hP.outer hP.leaves

end

end Soulgem.R
