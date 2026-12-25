module

public import Soulgem.Checker.StoreProgram
public import Soulgem.Checker.Blocks.CmpOps
public import Soulgem.Checker.Blocks.BlkLev
public import Soulgem.Checker.Blocks.BlkHere

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {C : Fixed Φ} {o : Origin C} {pn : Nat → Name} {P : Fn → Stmt} {S R L : List Fn}

structure BlkFns (P : Fn → Stmt) (L : List Fn) : Prop where
  has : Blk.Has P
  nodes : P .nodes = nodesP
  note : P .note = Blk.noteP
  quiet : Spares P L (.dw :: Blk.cmpCols) (List.range' 160 16)
  calls : ∀ f ∈ [Fn.linst, .levels, .self, .inst], f ∈ L

section
variable (h : AllFns P S R) (hB : BlkFns P L) (inj : Function.Injective o.nm) (inj' : Function.Injective pn)
include h inj

theorem went [Tabs C.B] {m G f as n} {Q : Mem → Nat → Ghost → Prop} (hB : BlkFns P L) (hf : f ∈ [Fn.linst, .levels, .self, .inst])
    (hr : Runs P n f as m fun m' r => ∃ G', (∀ F, Step m G C.B m' G' F) ∧ Q m' r G') :
    Runs P n f as m fun m' r => ∃ G', Blk.Went C.B m G m' G' ∧ Q m' r G' :=
  wp_mono (hr.spares hB.quiet (hB.calls f hf)) fun _ _ ⟨⟨G', S, q⟩, a, b⟩ =>
    ⟨G', ⟨S, fun c hc => a c (by revert hc; cases c <;> decide) (by rintro rfl; revert hc; decide), fun i h1 h2 => b i (by simp; omega) (by omega)⟩, q⟩

include hB inj'

theorem levs (n : Nat) : @Blk.Levs Φ (naming o.nm) C.B (full o pn) P n := by
  let _ := full o pn
  have hT := fits_all (nm := o.nm) (pn := pn) (others_free (o := o))
  have H : RecHost o.nm C := host_levels (nm := o.nm) (pn := pn) others_bears
  have hP := h.link.levels
  exact {
    linst := fun m G t l I ps us hI h1 h2 h3 => by
      refine wp_mono (went (C := C) h inj hB (by decide) (Q := fun _ r G' => ∃ v, (∀ x, G'.leaf 1 r x = some (.sort v)) ∧ LevelEq (l.subst ps us) v ∧ l.levelsIn ps) ?_)
        fun _ _ ⟨G', W, v, h4, h5, h6⟩ => ⟨G', v, W, h4 0, h5, h6⟩
      exact wp_mono (Blk.linst_at H hP hT inj m G t l I ps us hI h1 h2 h3) fun _ _ ⟨G', S, h6, v, h4, h5⟩ => ⟨G', S, v, h4, h5, h6⟩
    levels := fun m G l I us ps ls hI h1 h2 =>
      wp_mono (went (C := C) h inj hB (by decide) (Levels.levels_all hP hT inj m G l I us ps ls hI h1 h2))
        fun _ _ ⟨G', W, h3, h6, vs, h4, h5⟩ => ⟨G', vs, W, h3, h6, h4, h5⟩
    self := fun m G q hI h1 => by
      refine wp_mono (went (C := C) h inj hB (by decide) (Q := fun _ I G' => ∃ us, I < 2 ^ 32 ∧ G'.inst I = some (namesAt o.nm m q, us) ∧ Params (namesAt o.nm m q) us) ?_)
        fun _ _ ⟨G', W, us, h2, h3, h4⟩ => ⟨G', us, W, h2, h3, h4⟩
      exact wp_mono (selfSpec hT hP inj inj' m G q hI h1) fun _ _ ⟨G', us, S, h2, h3, h4⟩ => ⟨G', S, us, h2, h3, h4⟩
    inst := fun m G a l c us o hI h1 h2 =>
      wp_mono (went (C := C) h inj hB (by decide) (instOf hT hP m G a l c us o hI h1 h2)) fun _ _ ⟨G', W, h3, h4, h5⟩ => ⟨G', W, h3, h4, h5⟩ }

theorem steps (n : Nat) : @Blk.StepCalls Φ C.B (seenStat C) (full o pn) P n := by
  let _ := full o pn
  let _ := seenStat C
  have hT := fits_all (nm := o.nm) (pn := pn) (others_free (o := o))
  have H : RecHost o.nm C := host_levels (nm := o.nm) (pn := pn) others_bears
  have hP := h.link.levels
  have I := infers (outs0 (C := C) (pn := pn) h inj) n
  rw [show IP P = P from h.infer.own] at I
  exact { sort := I.sort, infer := I.infer, pushvar := I.pushvar, owe := I.owe, eval := (parts (C := C) (pn := pn) h inj n).inside.eval
          linst := Blk.linst_at H hP hT inj, leqv := Blk.leqv_step hP hT inj', lle := Blk.lle_step H hP hT inj' }

end

theorem terms_full : @Blk.Terms Φ C.B (full o pn) := by
  have S : ∀ {m G}, (full o pn).holds m G → Stated o.nm C m G := fun {m G} h => (h.2.1 : Recs o.nm C m G).toStated
  exact @Blk.Terms.mk Φ C.B (full o pn) (fun h h1 h2 h3 => (S h).used _ h1 h2.1 h2.2 h3) fun h => (S h).atoms _ _

theorem names_full : @Blk.NameHost Φ (naming o.nm) C.B (full o pn) :=
  @Blk.NameHost.mk Φ (naming o.nm) C.B (full o pn) fun {m G a c qs A} h h1 h2 h3 => by
    obtain ⟨A', h4, -⟩ := (h.2.1 : Recs o.nm C m G).type a c h1 h2
    cases h3.symm.trans h4; rfl

theorem cmp_owes (h : AllFns P S R) (hB : BlkFns P L) (inj' : Function.Injective pn) : ∀ f ∈ [Fn.bcmp, .benv, .bclear, .note], Owes P (allTables pn) C f := by
  intro f hf
  refine opOk_ex fun o m G as n hI => ?_
  have inj := o.inj
  let _ := full o pn
  let _ : Blk.CmpHost (naming o.nm) C.B := cmp_full
  have V := fun k => levs (C := C) h hB inj inj' k
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact Blk.bcmp_ok hB.has (fun k _ => V k) hI as
  · exact Blk.benv_ok hB.has (fun k _ => V k) hI as
  · exact Blk.bclear_ok (N := naming o.nm) hB.has hI as
  · exact Blk.note_ok (N := naming o.nm) hB.note hI as

end Soulgem.R
