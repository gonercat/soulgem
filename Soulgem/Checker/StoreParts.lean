module

public import Soulgem.Checker.StoreTabs
public import Soulgem.Checker.Records.All
public import Soulgem.Checker.Records.Run
public import Soulgem.Checker.Records.EvalAll
public import Soulgem.Checker.Recursors.FormOk
public import Soulgem.Checker.Numbers.LitSteps
public import Soulgem.Whole.RStore

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {C : Fixed Φ} {o : Origin C} {pn : Nat → Name} {P : Fn → Stmt} {S R : List Fn}

structure InferFns (P : Fn → Stmt) : Prop where
  own : inferProg P = P
  eval : EvalFns P
  eq : Mine P

structure AllFns (P : Fn → Stmt) (S R : List Fn) : Prop where
  infer : InferFns P
  link : Linked P S
  red : Placed P
  natcall : P .natcall = natcallP
  natcon : P .natcon = natconP
  litfield : P .litfield = litfieldP
  litcall : P .litcall = litcallP
  quiet : Spares P R eqCols (List.range' 64 6) ∧ Fn.reduct ∈ R

theorem AllFns.own (h : AllFns P S R) : prog P = P := h.infer.eval.own

structure Parts (C : Fixed Φ) [Tabs C.B] (P : Fn → Stmt) (n : Nat) : Prop where
  inside : Inside C.B P n
  outside : Outside C.B P n
  beside : RedBeside C.B P n
  red : Reduces C.B P n
  structof : StructofSpec C.B P n

theorem structs_of [Tabs C.B] [Forms C.B] : Structs C.B := fun _ _ a S k us as i hI hn h0 h1 hk hc h w hg =>
  (Forms.get hI.tabs).structs a S hn h0 h1 k hk us as i hc h w hg

theorem beside_of (h : AllFns P S R) (inj : Function.Injective o.nm) (n : Nat)
    (ih : ∀ j < n, @Reduces Φ C.B (full o pn) (prog P) j) : @RedBeside Φ C.B (full o pn) (prog P) n := by
  let _ := full o pn
  let _ : Host C.B := host_eq
  let _ : Forms C.B := forms_full
  have J := eval_store (T := others o) h.link h.infer.eval others_free inj others_bears structs_of
  have N := infer_needs (T := others o) (pn := pn) h.link others_free inj others_bears
  have own := h.own
  have hN : ∀ {m G}, Inv m G C.B → Native C.B m G := fun hI => hI.tabs.2.2.2.2.2.2.1
  have hL : ∀ {m G}, Inv m G C.B → LitTab C.B m G := fun hI => hI.tabs.2.2.2.2.2.2.2.1
  have intern : ∀ j, InternSpec C.B (prog P) j := by rw [own]; exact fun j => (J j).1.intern
  have mk : ∀ j, ConSpec C.B (prog P) j .mkcapp False := by rw [own]; exact fun j => (J j).1.mkcapp
  exact {
    conty := by rw [own]; exact (N n).2
    instkey := by rw [own]; exact (J n).2.instkey
    eqsame := by rw [own]; exact fun m G x y hI => eqsame_ok h.infer.eq hI x y
    natcall := fun m G a c us x y hI hc _ _ =>
      wp_mono (natcall_ok h.infer.eval.nat h.natcall (fun j _ => intern j) (fun j _ => mk j) hN hI hc)
        fun _ _ ⟨G', S, h⟩ => ⟨G', S, fun hr => (h.resolve_left hr).2⟩
    natcon := fun m G v hI _ =>
      wp_mono (natcon_ok C.lawful h.infer.eval.nat h.natcon (fun j _ => intern j)
        (fun j _ => by rw [own]; exact (J j).2.marks) hN hI) fun _ _ ⟨G', S, h⟩ => ⟨G', S, fun hr => (h.resolve_left hr).2⟩
    litfield := fun m G a i s S hI hS _ hs _ =>
      litfield_ok (by rw [own]; exact h.litfield) (fun j _ => intern j) (fun j _ => mk j) hL m G a i s hI hs
    litcall := litcall_ok (by rw [own]; exact h.litcall) (fun j _ => intern j)
      (fun j hj m G v sp hI hv hsp => wp_mono ((ih j hj).whnf m G v sp hI hv trivial hsp) fun _ _ ⟨G', S, h⟩ =>
        ⟨G', S, (h (.inl trivial)).1⟩) hL }

theorem reduct_full (h : AllFns P S R) (inj : Function.Injective o.nm) : @OpOk Φ P C (full o pn) .reduct := by
  let _ := full o pn
  let _ : Forms C.B := forms_full
  have J := eval_store (T := others o) h.link h.infer.eval others_free inj others_bears structs_of
  have ho : ∀ n, Outside C.B (prog P) n := by rw [h.own]; exact fun n => (J n).2
  have := reduct_op (C := C) h.red ho (beside_of h inj)
  rwa [h.own] at this

theorem parts (h : AllFns P S R) (inj : Function.Injective o.nm) (n : Nat) :
    @Parts Φ C (full o pn) P n := by
  let _ := full o pn
  let _ : Forms C.B := forms_full
  have J := eval_store (T := others o) h.link h.infer.eval others_free inj others_bears structs_of
  have own := h.own
  have ho : ∀ n, Outside C.B (prog P) n := by rw [own]; exact fun n => (J n).2
  have hr : ∀ n, Reduces C.B (prog P) n := reduces h.red ho (beside_of h inj)
  refine ⟨(J n).1, (J n).2, ?_, ?_, ?_⟩
  · have := beside_of (C := C) (pn := pn) h inj n fun j _ => hr j; rwa [own] at this
  · have := hr n; rwa [own] at this
  · have : StructofSpec C.B (prog P) n := structof_ok h.red.structof; rwa [own] at this

section
variable (h : AllFns P S R) (inj : Function.Injective o.nm)
include h inj

theorem whnf_spec (k : Nat) : @WhnfSpec Φ C.B (full o pn) P k := by
  let _ := full o pn
  exact fun m G v sp hI hv _ hsp => wp_mono ((parts h inj k).red.whnf m G v sp hI hv trivial hsp)
    fun _ _ ⟨G', S, h⟩ => ⟨G', S, fun hr => ⟨(h (.inr hr)).2, (h (.inr hr)).1⟩⟩

theorem outs0 : @Outs0 Φ C.B (seenStat C) (full o pn) P := by
  let _ := full o pn
  let _ := seenStat C
  let _ : Host C.B := host_eq
  have own : IP P = P := h.infer.own
  have p := fun n => parts (C := C) (pn := pn) h inj n
  have N := infer_needs (T := others o) (pn := pn) h.link others_free inj others_bears
  have hT := fits_all (nm := o.nm) (pn := pn) (others_free (o := o))
  have types : ∀ {m G}, Inv m G C.B → TypeTab Φ m G := fun hI => hI.tabs.2.2.2.2.2.2.2.2.1
  refine {
    hosts := hosts_levels others_bearsInfer
    spares := by rw [own]; exact h.link.outer
    inside := by rw [own]; exact fun n => (p n).inside
    outside := by rw [own]; exact fun n => (p n).outside
    help := by
      rw [own]
      exact fun k => {
        whnf := whnf_spec h inj k
        imaxl := Levels.imax_spec h.link.levels hT
        succl := Levels.succ_spec h.link.levels hT
        dom := fun m G v sp hI iv hk hsp => eqdom_ok h.infer.eq (fun n => (p n).inside) hI iv hk hsp
        cod := fun m G v y sp hI iv hk iy hsp => cod_ok h.infer.eq (fun n => (p n).inside) hI iv hk iy hsp
        conty := (N k).2
        see := (N k).1 }
    const := C.typed
    lit := fun hs => Seen.lit hs
    leaf := fun {m G c a b t} hI hc h0 hl ht => ?_
    zero := fun hI => host_eq.zero hI.tabs
    struct := fun hI hn h0 h1 => (types hI).struct _ _ hn h0 h1 |>.imp fun _ h => ⟨h.1, h.2.1, C.blocks ▸ h.2.2.law⟩ }
  have L : LitTab C.B m G := hI.tabs.2.2.2.2.2.2.2.1
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  rw [show k + 2 + 14 = 16 + k by omega] at h0 ⊢
  obtain ⟨h1, h2, h3⟩ := (types hI).lit k (by omega) h0
  refine ⟨h1, _, h2, ?_⟩
  obtain ⟨l, rfl, e⟩ : ∃ l : Literal, t = .lit l ∧ l.kind = k := by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · cases hI.nums _ _ _ hl with
      | own _ h _ => exact ⟨_, h, rfl⟩
      | made _ h _ => exact ⟨_, h, rfl⟩
    · have e := Option.some.inj (hl.symm.trans (L.str a b))
      unfold textTree at e
      split at e
      · exact ⟨_, e, rfl⟩
      · exact absurd (e ▸ ht) fun h => h 0 rfl
    · exact ⟨_, Option.some.inj (hl.symm.trans (L.bytes a b)), rfl⟩
  exact C.blocks ▸ h3.law C.proper l e

theorem outs : @Outs Φ C.B (seenStat C) (full o pn) P :=
  @Outs0.outs Φ C.B (seenStat C) (full o pn) P (outs0 h inj)

theorem marking : @Needs Φ C (full o pn) P :=
  @needs Φ C P (full o pn) host_eq h.infer.own h.infer.eq (outs0 h inj)

theorem beyond : @Beyond Φ C.B (full o pn) P := by
  let _ := full o pn
  have p := fun n => parts (C := C) (pn := pn) h inj n
  let _ := seenStat C
  have this := (outs (C := C) (pn := pn) h inj).typeof
  rw [show IP P = P from h.infer.own] at this
  exact {
    eval := fun n => (p n).inside
    whnf := fun n => whnf_spec h inj n
    reduct := fun n m G v how hI hv => by
      have b : border ≤ 2 ^ 31 := by decide
      refine wp_mono (Runs.spares (Q := fun m' r => ∃ G', Step m G C.B m' G' border ∧ Reduct m G' m' C.B v r) ?_ h.quiet.1 h.quiet.2)
        fun m' l ⟨⟨G', S, o⟩, a, b⟩ => ⟨G', S, ⟨fun c hc => a c hc (by rintro rfl; revert hc; decide),
          fun i h1 h2 => b i (by simp; omega) (by omega)⟩, o⟩
      let _ : Forms C.B := forms_full
      have J := eval_store (T := others o) h.link h.infer.eval others_free inj others_bears structs_of
      have ho : ∀ n, Outside C.B (prog P) n := by rw [h.own]; exact fun n => (J n).2
      have := reduct_form (n := n) (as := [v, how, border]) h.red ho (beside_of h inj) hI hv rfl
      rw [h.own] at this
      exact wp_mono this fun _ _ ⟨G', S, o⟩ => ⟨G', S, fun hr => ⟨(o hr).2, (o hr).1⟩⟩
    typeof := fun n m G v sp hI hv h1 h2 => wp_mono (this n m G v sp hI hv h1 h2)
      fun _ _ ⟨G', S, h⟩ => ⟨G', S, fun hr => ⟨(h hr).1, (h hr).2.tyV⟩⟩
    structof := fun n m G T hI hT => (p n).structof m G T hI hT
    ncmp := fun n m G a b hI ia ib ka kb => by
      obtain ⟨x, hx⟩ := isNumC.num (l := args [a]) (v := 0) hI ⟨ia.1, ia.2, ka⟩
      obtain ⟨y, hy⟩ := isNumC.num (l := args [b]) (v := 0) hI ⟨ib.1, ib.2, kb⟩
      have o := ncmp_ok (n := n) h.infer.eval.nat.ncmp h.infer.eval.nat.toLongFns (fun _ _ => intern_ok fun _ _ => resize_ok) m G a b x y hI hx hy
      rw [h.own] at o
      refine wp_mono o fun _ _ ⟨G', S, c⟩ => ⟨G', S _, fun r0 => .of_fill (by omega) (by omega) fun W t s f1 f2 g1 g2 => ?_⟩
      cases (show x = y by unfold Cmp at c; omega)
      cases hx.tree f1; cases hy.tree f2
      exact f1.same f1 g1 g2
    texts := fun {m G k a b n} hI hk e => by
      have L : LitTab C.B m G := hI.tabs.2.2.2.2.2.2.2.1
      have e : blob m a n = blob m b n := List.map_congr_left fun i hi => by rw [e i (List.mem_range.mp hi)]
      rcases hk with rfl | rfl
      · rw [L.str, L.str, textTree, textTree, e]
      · rw [L.bytes, L.bytes, e] }

end

def searchOps : List Fn := [.record, .mark, .reduct, .reset] ++ eqOps

@[reducible] def tablesOf (pn : Nat → Name) {Φ : Table} (C : Fixed Φ) : Tabs C.B :=
  .ex fun i : Origin C => allRecs C (others i) i.nm pn

@[reducible] def allTables (pn : Nat → Name) : _root_.Soulgem.Tables := ⟨tablesOf pn, fileOf (tablesOf pn)⟩

theorem search_ok (h : AllFns P S R) (inj' : Function.Injective pn) {Φ : Table} (C : Fixed Φ) : ∀ f ∈ searchOps, Owes P (allTables pn) C f := by
  intro f hf
  refine opOk_ex fun o m G as n hI => ?_
  have inj := o.inj
  let _ := full o pn
  have hM := marking (C := C) (pn := pn) h inj
  have hB := beyond (C := C) (pn := pn) h inj
  revert m G as n
  suffices OpOk P C f from this
  rcases List.mem_append.mp hf with hf | hf
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact records_ok h.link others_free inj inj' others_bears hM _ (by simp)
    · exact records_ok h.link others_free inj inj' others_bears hM _ (by simp)
    · exact reduct_full h inj
    · rw [← h.own]; exact reset_op
  · exact @eqops_ok Φ C.B _ host_eq P h.infer.eq hB f hf

end Soulgem.R
