import Soulgem.Theory.Native.NatGate
import Soulgem.Checker.File.RowSupply
import Soulgem.Whole.QuotRow
import Soulgem.Checker.Read.Nodes

/-! The store that the gate's last step finds: that of the file, with every claim of native operations and literals 0. -/

namespace Soulgem.C

open R
open Lean (Name)
open Metalean
open GateR (index info_name ownRecord rowOf outAt constName)

variable {Φ : Table} {C : Fixed Φ} {M m : Mem} {f : File} {w : Nat → Tree} {nm pn : Nat → Name}

theorem declared (hP : Passed f Φ) {q x : Name} {d : RawDecl} (hd : (q, d) ∈ Φ.lines) (hx : x ∈ d.declares q) (hq : x ∉ quotNames) :
    ∃ i ∈ f.safe, i.name = x := by
  cases d with
  | block b =>
    obtain ⟨-, b1, b2, -⟩ := hP.block hd
    simp only [RawDecl.declares, RawBlock.names, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨t, ht, e⟩ | ⟨t, ht, e⟩) | hr
    · exact ⟨_, b1 t ht, e⟩
    · exact ⟨_, b2 t ht, e⟩
    · obtain ⟨ts, cs, rs, hf, h1, -, -, h4, t, ht, -⟩ := hP.block_decl hd
      obtain ⟨r, hr, e⟩ := List.mem_map.mp (h4 x (by simpa only [recNames, List.mem_append, List.mem_map] using hr))
      have at_ : ∀ {y : Bool × Info}, y ∈ (Decl.inductive ts cs rs).infos → y ∈ f.infos := fun h => List.mem_flatMap.mpr ⟨_, hf, h⟩
      have m1 : (!t.isUnsafe, Info.type t) ∈ (Decl.inductive ts cs rs).infos := by simp [Decl.infos, ht]
      have m2 : (!r.isUnsafe, Info.recursor r) ∈ (Decl.inductive ts cs rs).infos := by simp [Decl.infos, hr]
      have u := hP.unique_info (at_ m1) (File.mem_safe.mp (b1 t ((h1 t).mpr ht))) rfl
      refine ⟨.recursor r, File.mem_safe.mpr ?_, e⟩
      rcases (hP.whole _ hf).2 with a | a
      · have := a _ m2; dsimp only at this; rw [← this]; exact at_ m2
      · have := a _ m1; rw [u] at this; cases this
  | quot => exact absurd hx hq
  | _ =>
    simp only [RawDecl.declares, List.mem_singleton] at hx
    subst hx
    rcases hP.mem_lines.mp hd with ⟨i, hi, ls, h1, h2⟩ | ⟨_, h2⟩
    · cases i with
      | plain c d p =>
        cases h1
        simp only [List.mem_singleton, Prod.mk.injEq] at h2
        exact ⟨_, hi, h2.1.symm⟩
      | type t =>
        simp only [Info.lines] at h1
        split at h1
        · obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.mp h1
          simp at h2
        · cases h1; cases h2
      | _ => cases h1; cases h2
    · cases h2

theorem no_place (K : Gated M f w Φ) {x : Name} (hq : x ∉ quotNames) (h0 : ∀ a ≤ lastName M, nameOf M a = x → ∀ j < constCount M, rd M .gc (16 * j) ≠ a) {B : Blocks Φ} (W : World B) :
    W.place (Φ.home x) = none := by
  have away : ∀ y ∈ Φ.lines, x ∉ y.2.declares y.1 := fun y hy hx => by
    obtain ⟨i, hi, e⟩ := declared K.passed hy hx hq
    obtain ⟨j, hj, -, e1, -⟩ := index K.stores rfl hi
    exact h0 _ (info_name K.stores hj).2 (e1.trans e) j hj rfl
  have hh : Φ.home x = x := by
    unfold Table.home
    cases h2 : Φ.lines.find? fun y => decide (x ∈ y.2.declares y.1) with
    | none => rfl
    | some y => exact absurd (by simpa using List.find?_some h2) (away y (List.mem_of_find?_eq_some h2))
  rw [hh]
  cases hj : W.place x with
  | none => rfl
  | some j =>
    obtain ⟨_, _, _, _, d, _, _, _, h1, -⟩ := W.builds.get hj
    have h1 := Φ.mem_of_decl h1
    exact absurd (K.passed.own_name h1) (away _ h1)

structure Unread (M : Mem) : Prop where
  nodes : rd M .gl 37 ≤ 2 ^ 30
  back : rd M .gl 160 = 0 ∧ rd M .gl 161 = 0

structure Loaded (C : Fixed Φ) (M : Mem) (f : File) (w : Nat → Tree) (nm : Nat → Name) : Prop where
  gated : Gated M f w Φ
  says : Says C M f
  names : Numbered M nm
  fresh : Fresh M
  rowed : Rowed M
  empty : ∀ c, isEmpty c = true → ∀ i, rd M c i = 0
  zero : ZeroSucc M nm
  held : ∀ e < rd M .gl 36, ∃ t, Reader.Held M e t
  kept : rd M .gl 36 ≤ 2 ^ 30
  unread : Unread M

structure Aside (M m : Mem) : Prop where
  col : ∀ c, c ≠ .st → c ≠ .na → c ≠ .gl → ∀ i, rd m c i = rd M c i
  gl : ∀ i < 2 ^ 32, i ∉ earlyGls → rd m .gl i = rd M .gl i

section
variable (A : Aside M m)
include A

theorem Aside.cols {cs : List Col} (h : .st ∉ cs ∧ .na ∉ cs ∧ .gl ∉ cs) : ∀ c ∈ cs, ∀ i, rd m c i = rd M c i := fun c hc =>
  A.col c (by rintro rfl; exact h.1 hc) (by rintro rfl; exact h.2.1 hc) (by rintro rfl; exact h.2.2 hc)

theorem Aside.gls {is : List Nat} (h : ∀ i ∈ is, i < 2 ^ 32 ∧ i ∉ earlyGls) : ∀ i ∈ is, rd m .gl i = rd M .gl i := fun i hi =>
  A.gl i (h i hi).1 (h i hi).2

theorem Aside.fixes : Fixes M m := .of (A.cols (by decide)) (A.gls (by decide))

theorem Aside.cells (i : Nat) : SameCells M m i := by
  have c := A.cols (cs := [.nd, .mk, .lt, .wt, .jt, .jw]) (by decide)
  refine ⟨⟨c _ (by decide) i, c _ (by decide) i⟩, fun _ j _ => ?_, fun _ j _ => ?_⟩
  · simp only [letCell, c .nd (by decide)]; split <;> exact c _ (by decide) _
  · simp only [projCell, c .nd (by decide)]; split <;> exact c _ (by decide) _

theorem Aside.wf {t : Nat} (h : Wf M t) : Wf m t := A.fixes.wf h fun i _ => A.cells i

theorem Aside.tree {t : Nat} (h : Wf M t) : treeOf m t = treeOf M t := A.fixes.tree h fun i _ => A.cells i

theorem Aside.rest (R : Rest C M) : Rest C m :=
  R.other (fun c _ a b d => A.col c d b a) (fun i hi h => A.gl i hi fun e => h ((by decide : ∀ i ∈ earlyGls, i ∈ _) i e))
    fun a => .inl (by rw [A.col .pr (by decide) (by decide) (by decide), A.col .ci (by decide) (by decide) (by decide)])

end

theorem Aside.refl : Aside M M := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

namespace Loaded
variable (L : Loaded C M f w nm)
include L

theorem rest : Rest C M := L.fresh.counters.rest ⟨L.empty, L.fresh.blank⟩ L.gated.stores.levels

theorem last : lastName M < 2 ^ 30 := L.gated.stores.small.1

section
variable (A : Aside M m)
include A

theorem numbered : Numbered m nm := ⟨L.names.inj, fun i hi => (L.names.name i (by rwa [lastName, A.gl 144 (by decide) (by decide)] at hi)).trans (A.fixes.name i).symm⟩

theorem levels : LevelsWf m := fun i h0 hi => by
  have := L.gated.stores.levels i h0 (by rwa [levelCount, A.gl 35 (by decide) (by decide)] at hi)
  simpa only [LevelWf, lastName, A.gl 144 (by decide) (by decide), A.col .rl (by decide) (by decide) (by decide)] using this

theorem reads : GateR.Reads M nm (startGhost nm pn m) := by
  refine ⟨fun a => ?_, fun t ht h => term_some.mpr ⟨by omega, A.wf h, A.tree h⟩, L.names.name⟩
  show (if a ≤ lastName m then some (nm a) else none) = _
  rw [lastName, A.gl 144 (by decide) (by decide)]
  split
  · next h => rw [L.names.name a h]
  · rfl

theorem fileNames : FileNames M nm (startGhost nm pn m) := by
  have Rd := L.reads (pn := pn) A
  exact ⟨Rd, fun a ha => Levels.cons_some.mpr ⟨.inl rfl, (Rd.name a).trans (ite_eq_left ha), by
    rw [Levels.entry, (A.rest L.rest).lists.nil]; rfl⟩⟩

theorem used : R.Used m := fun t _ h1 h2 h3 => by
  rw [A.gl 36 (by decide) (by decide)] at h1; rw [A.gl 37 (by decide) (by decide)] at h2
  have := L.unread.nodes
  obtain ⟨_, q⟩ := L.held t (h1 (by omega))
  exact A.wf q.reps.wf

theorem inv (h : Early C m) : @Inv Φ m (startGhost nm pn m) C.B (full (origin L.gated L.says L.names) pn) := by
  have K := L.gated
  have S := L.says
  have R := A.rest L.rest
  have hn := L.numbered A
  have Rd := L.reads (pn := pn) A
  obtain ⟨Cl, one⟩ := h.claims
  have e := A.cols (cs := [.ci, .ck, .cl, .ct, .co, .cp, .dw, .rr, .ru]) (by decide)
  have g : ∀ i ∈ [16, 17, 18, 144, 145], rd m .gl i = rd M .gl i := A.gls (by decide)
  have small : lastName m < 2 ^ 32 := by have h := L.last; rw [lastName, g 144 (by decide)]; exact Nat.lt_trans h (by decide)
  obtain ⟨rr, tt⟩ := rows_supply K S C.blocks C.proper L.fresh L.rowed (.refl M) (fun _ _ _ _ _ => rfl) (L.fileNames (pn := pn) A)
    (GateR.Red.points K.stores K.found K.marked) (no_brought K)
  have Pt := GateR.Red.points K.stores K.found K.marked
  obtain ⟨s1, s2, s3, s4⟩ := GateR.stated K.stores rfl K.passed K.found K.marked Rd Pt (no_brought K) S.record S.rank S.out S.pf
  have ci := e .ci (by decide)
  have hz : ZeroSucc m nm := by
    unfold ZeroSucc; rw [lastName, g 144 (by decide), A.gl 6 (by decide) (by decide), A.gl 7 (by decide) (by decide)]; exact L.zero
  refine start_inv (o := origin K S L.names) R hn (L.levels A) hz (L.used A)
    ⟨(A.gl 160 (by decide) (by decide)).trans L.unread.back.1, (A.gl 161 (by decide) (by decide)).trans L.unread.back.2⟩ {
    home := by rw [show rd m .ci = _ from funext ci, show rd m .co = _ from funext (e .co (by decide))]; exact s1
    type := fun x c h1 h2 => by
      rw [ci] at h2
      obtain ⟨A', q1, q2⟩ := s2 x c h1 h2
      refine ⟨A', ?_, by rw [ci, e .ct (by decide)]; exact q2⟩
      rw [q1]; simp only [namesAt, Levels.names, ci, e .cl (by decide), e .dw (by decide)]; rfl
    known := by rw [show rowsEnd m = rowsEnd M from g 145 (by decide), show rd m .ck = _ from funext (e .ck (by decide))]; exact s3
    row := fun r c h => by
      obtain ⟨q1, q2, q3, q4⟩ := s4 r c h
      exact ⟨q1, q2, by rw [e .co (by decide)]; exact q3, fun e' => by
        rw [S.record] at h
        obtain ⟨p1, p2, -⟩ := ownRecord_some h
        rw [rowName_eq p1 (by have := K.stores.small.2.1; omega), gcAt, A.col .gc (by decide) (by decide) (by decide), ci] at e'
        exact (q4 e').move (fun c hc => e c (by revert c; decide)) (.inl (e .cp (by decide) r))⟩
    quot := fun q hq => by rw [C.blocks]; exact K.passed.quot_checked hq
    lits := Cl.lits
    litTyped := Cl.litTyped
    reds := SameRows.rows ⟨funext₂ fun a i => ?_, funext₂ fun a i => e .ru (by decide) _, rfl, rfl⟩
      (fun c hc => e c (by revert c; decide)) (rr (start_forms L.rest))
    native := Cl.native R hn small
    litNames := Cl.litNames R hn small one
    types := type_lasts id rfl rfl (fun c hc => e c (by revert c; decide)) (fun i hi => g i (by revert i; decide)) tt } {
    cells := A.cols (by decide)
    points := by rw [show rd m .ci = _ from funext ci]; exact Pt
    counts := A.gls (by decide)
    name := Rd.name
    term := fun t h => Rd.term t h.1 h.2
    levels := L.levels A
    list := fun p us h i hi => by
      replace h : (if _ then _ else _) = _ := h
      split at h
      · next h1 => exact h1.2 i hi
      · cases h }
  rw [R.rr, R.rr, e .rr (by decide), ci]

end

theorem ready : Ready (origin L.gated L.says L.names) pn M := by
  have K := L.gated
  have S := L.says
  have A : Aside M M := .refl
  have Rd := L.reads (pn := pn) A
  obtain ⟨s1, s2, -, -⟩ := GateR.stated K.stores rfl K.passed K.found K.marked Rd (GateR.Red.points K.stores K.found K.marked) (no_brought K) S.record S.rank S.out S.pf
  have at_ : ∀ a ≤ lastName M, (startGhost nm pn M).name a = some (nameOf M a) := fun a ha => (Rd.name a).trans (ite_eq_left ha)
  exact {
    rest := L.rest
    terms := fun c hc _ => by
      obtain ⟨_, q⟩ := L.held c hc
      exact ⟨Nat.lt_of_lt_of_le hc L.kept, q.reps.wf⟩
    cells := ⟨fileOk K.stores.levels, L.fresh.counters.list, Nat.lt_trans K.stores.small.2.1 (by decide), fun a ha => by
      by_cases h : rd M .ci a = 0
      · rw [h]; exact Nat.zero_le _
      · obtain ⟨j, hj, e, -⟩ := GateR.Red.point K.stores K.found K.marked ha h
        rw [e]; exact hj⟩
    sure := L.fresh.counters.sure L.empty
    small := Nat.lt_trans L.last (by decide)
    home := fun a ha h => s1 a _ (at_ a ha) h
    type := fun a ha h => by
      obtain ⟨T, q1, q2⟩ := s2 a _ (at_ a ha) h
      rw [(term_some.mp q2).2.2]; exact q1
    names := {
      small := Nat.lt_trans L.last (by decide)
      count := K.stores.small.2.1
      inj := fun a ha b hb e => GateR.Red.id_inj K.stores K.found ha hb e
      up := fun a ha h => (K.stores.names a (Nat.pos_of_ne_zero fun e => h (e ▸ K.stores.anonymous)) ha).1
      free := fun _ hq h0 => no_place K hq h0 }
    ops := fun a _ => L.empty .na (by decide) a
    claims := fun i hi => L.fresh.claims i hi
    start := fun m h1 h2 h => L.inv ⟨h1, h2⟩ h }

end Loaded

end Soulgem.C
