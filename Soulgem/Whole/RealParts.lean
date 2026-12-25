import Soulgem.Image.ImageOk
import Soulgem.Checker.Gate.Stated
import Soulgem.Theory.Native.NatShares
import Soulgem.Checker.Recursors.RowsOk
import Soulgem.Whole.FrozenSame

/-! The program of the image: what its gate and its report give for `whole`. -/

namespace Soulgem.C

open R (Mem Loc Col Exp Cnd Stmt rd args lastName constCount gcAt Wf SharedTerm nameOf treeOf)
open GateR (ownRecord recordAt rowOf outAt constName)
open GateR.Red (Filled Lits)

variable {P : R.Fn → Stmt} {ops lops : List R.Fn} {ts : Tables} {es : List Col} {K : Mem → Mem → Prop} {f : File} {b : Bytes} {M m m' : Mem} {l l' : Loc}

/-- What the counters hold before the first run. -/
def startCounts : List (Nat × Nat) := [(0, 2), (1, 0), (2, 1), (3, 0), (4, 1), (32, 1), (33, 1), (34, 2), (37, 0), (64, 0), (99, 0), (160, 0), (161, 0)]

def glE (k : Nat) : Exp := .load .gl (.lit k)

def freshE : Cnd := startCounts.foldr (fun x c => .and (.eq (glE x.1) (.lit x.2)) c)
  (R.claimGls.foldr (fun k c => .and (.eq (glE k) (.lit 0)) c) (.and (.and (.eq (glE 157) (glE 35)) (.and (.eq (glE 6) (glE 129)) (.eq (glE 7) (glE 130)))) (.and (.and (.not (.lt (glE 5) (.lit 4))) (.lt (glE 5) (.lit (2 ^ 32))))
    (.and (.eq (.load .dw (.lit 0)) (.lit 0)) (.and (.eq (.load .vh (.lit 0)) (.lit 0)) (.eq (.load .vh (.lit 1)) (.lit (12 * 2 ^ 28))))))))

structure Fresh (m : Mem) : Prop where
  counters : R.Counters m
  blank : rd m .vh 0 = 0 ∧ rd m .vh 1 = 12 * 2 ^ 28
  zero : rd m .gl 6 = rd m .gl 129
  succ : rd m .gl 7 = rd m .gl 130
  claims : ∀ k ∈ R.claimGls, rd m .gl k = 0
  unread : rd m .gl 37 = 0 ∧ rd m .gl 160 = 0 ∧ rd m .gl 161 = 0
  levels : rd m .gl 157 = rd m .gl 35

theorem holds_all {α : Type} {g : α → Cnd} {c : Cnd} : ∀ {ls : List α}, (ls.foldr (fun x c => .and (g x) c) c).holds m l →
    (∀ x ∈ ls, (g x).holds m l) ∧ c.holds m l
  | [], h => ⟨by simp, h⟩
  | x :: ls, h => by
    obtain ⟨h1, h2⟩ := holds_all (ls := ls) h.2
    exact ⟨by rintro y (_ | ⟨_, hy⟩); exacts [h.1, h1 y hy], h2⟩

theorem fresh_of (h : freshE.holds m l) : Fresh m := by
  obtain ⟨h, h'⟩ := holds_all h
  obtain ⟨q, h'⟩ := holds_all h'
  obtain ⟨⟨lv, z, s⟩, ⟨b1, b2⟩, d, v0, v1⟩ := h'
  simp only [startCounts, List.forall_mem_cons, glE, Cnd.holds, Exp.eval] at h b1 b2
  obtain ⟨a0, a1, a2, a3, a4, a32, a33, a34, a37, a64, a99, a160, a161, -⟩ := h
  exact ⟨⟨⟨a0, a1, a2, a3, a4⟩, ⟨by omega, b2⟩, ⟨a32, a33, a34⟩, ⟨a64, a99⟩, d⟩, ⟨v0, v1⟩, z, s, q, ⟨a37, a160, a161⟩, lv⟩

theorem Fresh.other (h : Fresh m) (o : ∀ c, c = .gl ∨ c = .dw ∨ c = .vh → ∀ i, rd m c i = rd M c i) : Fresh M := by
  have g := o .gl (.inl rfl)
  have d := o .dw (.inr (.inl rfl))
  have v := o .vh (.inr (.inr rfl))
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11⟩ := h
  simp only [g, d, v] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11⟩

def gateP : Stmt := .seq GateR.program
  (.ite (.and (.eq (glE 137) (.load .cu (.add (.load .cu (.lit 0)) (.lit 1)))) freshE) (.call 0 .recrows .nil) .refuse)

def reportP : Stmt := .seq Layout.program (.set 0 (.var 2))

structure Started (P : R.Fn → Stmt) (es : List Col) (M₀ M : Mem) : Prop where
  rows : ∃ m l l', Blank es m ∧ Ev P GateR.program m (R.args []) (.go m l) ∧ Ev P R.recrowsP m (R.args []) (.go M₀ l')
  top : ∃ m₁, Topped P M₀ m₁ ∧ ∀ c, c ≠ .cu → ∀ i, rd M c i = rd m₁ c i
  but : R.SharedBut M₀ M
  count : rd M .gl 35 = rd M₀ .gl 35
  fresh : Fresh M₀
  empty : ∀ c ∈ es, c ≠ .rr → c ≠ .ru → ∀ i, rd M₀ c i = 0
  length : rd M₀ .gl 137 = rd M .cu (rd M .cu 0 + 1)
  runs : 0 < rd M .cu 0 ∧ rd M .cu 0 ≤ Glue.ROW

def Tied (es : List Col) (F : Frozen (rStore P ops ts)) (b : Bytes) (f : File) : Prop :=
  F.runs = rd F.mem .cu 0 ∧ b.length = rd F.mem .cu (F.runs + 1) ∧ ∃ M₀, Started P es M₀ F.mem ∧ (∃ w, R.Stores M₀ w f.decls) ∧
    (∃ v, f.version = some v ∧ rd M₀ .gl 147 = GateW.code v) ∧ ∀ r ≤ constCount M₀, rd M₀ .ck r = 1 → Layout.Kept M₀ r → SharedTerm M₀ (rd M₀ .ct r)

def About {Φ : Table} (C : R.Fixed Φ) (F : Frozen (rStore P ops ts)) : Prop :=
  C.record = ownRecord F.mem ∧ C.rank = rowOf F.mem ∧ C.out = outAt F.mem

structure Shown (M m : Mem) : Prop where
  cols : ∀ c ∈ [Col.nm, .nb, .gc, .ck, .co, .ct], ∀ i, rd m c i = rd M c i
  gl : ∀ i, 128 ≤ i → i ≤ 145 → rd m .gl i = rd M .gl i
  nd : ∀ i < 2 ^ 30, rd m .nd i = rd M .nd i

theorem _root_.Soulgem.R.SharedBut.shown (h : R.SharedBut M m) : Shown M m where
  cols c hc := h.cols c ((by decide : ∀ c ∈ [Col.nm, .nb, .gc, .ck, .co, .ct], c ∈ R.sharedCols) c hc) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide)
  gl i h1 h2 := by
    obtain ⟨a, b⟩ := (by decide : ∀ i ∈ List.range' 128 18, i ∈ R.sharedGl ∧ i ∉ R.claimGls) i (List.mem_range'.mpr ⟨i - 128, by omega, by omega⟩)
    exact h.gl i a b
  nd := h.low _ (.inl rfl)

theorem Shown.trans {m' : Mem} (h : Shown M m) (h' : Shown m m') : Shown M m' :=
  ⟨fun c hc i => (h'.cols c hc i).trans (h.cols c hc i), fun i a b => (h'.gl i a b).trans (h.gl i a b), fun i hi => (h'.nd i hi).trans (h.nd i hi)⟩

section
variable (h : Shown M m)
include h

theorem Shown.out : outAt m = outAt M := by
  have n : constCount m = constCount M := h.gl 145 (by decide) (by decide)
  have c : ∀ j, constName m j = constName M j := fun j => by
    unfold constName gcAt; rw [h.cols .gc (by simp)]; exact R.sameName (h.cols .nm (by simp)) (h.cols .nb (by simp)) _
  funext c'; simp only [outAt, rowOf, n, c, h.cols .co (by simp)]

theorem Shown.view {a : Nat} (ha : a ∈ [80, 81, 82, 83, 84, 86, 87]) (i : Nat) : Layout.view m a i = Layout.view M a i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.cols _ (by decide) _

theorem Shown.count {i : Nat} (hi : i ≤ 8) : Layout.view m 88 i = Layout.view M 88 i :=
  h.gl _ (by show 128 ≤ (i * 2 ^ 0 % 2 ^ 64 + 137) % 2 ^ 64; omega) (by show (i * 2 ^ 0 % 2 ^ 64 + 137) % 2 ^ 64 ≤ 145; omega)

theorem Shown.owned {i : Nat} (hi : i < 8) : Layout.view m 85 i = Layout.view M 85 i :=
  h.gl _ (by show 128 ≤ (i * 2 ^ 0 % 2 ^ 64 + 128) % 2 ^ 64; omega) (by show (i * 2 ^ 0 % 2 ^ 64 + 128) % 2 ^ 64 ≤ 145; omega)

theorem Shown.spelled {i : Nat} {a : Name} (s : Layout.Spelled M i a) : Layout.Spelled m i a := by
  have v := fun a ha i => (h.view (a := a) ha i).symm
  induction s with
  | anonymous h0 => rw [v 80 (by simp)] at h0; exact .anonymous h0
  | str h0 _ h1 ih =>
    rw [v 80 (by simp)] at h0
    rw [v 81 (by simp)] at ih
    refine .str h0 ih (h1.trans ?_)
    simp only [Layout.bytesAt, v 82 (by simp), v 83 (by simp), v 84 (by simp)]
  | num h0 _ ih =>
    rw [v 80 (by simp)] at h0
    rw [v 81 (by simp)] at ih
    rw [v 82 (by simp)]; exact .num h0 ih

theorem Shown.tree {bs : Layout.Base} {t : Nat} {x : Tree} (w : Wf M t) (ht : t < 2 ^ 30) (s : Layout.T bs M t x) : Layout.T bs m t x := by
  induction w generalizing x with
  | @pair t _ h1 h2 h3 _ _ i1 i2 =>
    have e := (h.nd t ht).symm
    have h2 : rd M .nd t / 2 ^ 31 % 2 ^ 31 < t := h2
    have h3 : rd M .nd t % 2 ^ 31 < t := h3
    cases s with
    | app a b c => have b := i1 (by omega) b; have c := i2 (by omega) c; unfold R.left at b; unfold R.right at c; rw [e] at a b c; exact .app a b c
    | lam a b c => have b := i1 (by omega) b; have c := i2 (by omega) c; unfold R.left at b; unfold R.right at c; rw [e] at a b c; exact .lam a b c
    | pi a b c => have b := i1 (by omega) b; have c := i2 (by omega) c; unfold R.left at b; unfold R.right at c; rw [e] at a b c; exact .pi a b c
    | bvar a | sort a | const a | other a => omega
  | @letE t _ h1 | @proj t _ h1 | @leaf t _ h1 =>
    have e := (h.nd t ht).symm
    cases s with
    | app a | lam a | pi a => omega
    | bvar a => rw [e] at a ⊢; exact .bvar a
    | sort a b => rw [e] at a b; exact .sort a b
    | const a b c => rw [e] at a b c; exact .const a b c
    | other a => rw [e] at a; exact .other a

theorem Shown.arrays {Φ : Table} {record : Nat → Option Name} {out : Name → Bool} {bs : Layout.Base} {E : Nat → Name} {S : Nat → Tree}
    (A : Arrays (Φ := Φ) record out M f b bs E S) (low : ∀ r ≤ constCount M, rd M .ck r = 1 → Layout.Kept M r → SharedTerm M (rd M .ct r)) :
    Arrays (Φ := Φ) record out m f b bs E S := by
  have ck := h.cols .ck (by simp)
  have co := h.cols .co (by simp)
  have ct := h.cols .ct (by simp)
  have n8 := h.count (i := 8) (by decide)
  have named : ∀ i, Layout.Named m i ↔ Layout.Named M i := fun i => by simp only [Layout.Named, co]
  refine ⟨⟨A.own.none, ?_, ?_, fun i c hi => ?_⟩, fun r c hr => ?_, fun r hr hk hl => ?_, fun i hi hn => ?_, ?_, fun i hi => ?_, ?_⟩
  · rw [h.owned (by decide)]; exact A.own.one
  · rw [h.owned (by decide)]; exact A.own.zero
  · rw [h.owned (Nat.lt_trans (List.getElem?_eq_some_iff.mp hi).1 (by decide))]; exact A.own.name i c hi
  · rw [co]; exact A.outside r c hr
  · rw [n8] at hr; rw [ck] at hk; rw [ct]
    unfold Layout.Kept at hl; rw [h.view (by simp)] at hl
    obtain ⟨c, v, l, h1, h2, h3, h4⟩ := A.stated r hr hk hl
    obtain ⟨g1, g2⟩ := low r hr hk hl
    exact ⟨c, v, l, h1, h2, h3, h.tree g2 g1 h4⟩
  · rw [n8] at hi; rw [h.view (by simp)]
    exact h.spelled (A.entry i hi ((named i).mp hn))
  · rw [n8]; exact A.cover
  · rw [n8] at hi
    have := A.decl i hi
    rwa [← co] at this
  · rw [h.count (by decide)]; exact A.length

end

theorem wp_loose {I : Mem → Prop} {n : Nat} {s : Stmt} {Q : Mem → Loc → Prop} (h : R.wp P I n s Q m l) : R.wp P (fun _ => True) n s Q m l := by
  unfold R.wp at *; split at h <;> trivial

def late : List Col := [.rr, .ru]

def plain : Exp → Bool
  | .lit _ | .var _ => true
  | .load c i => !late.contains c && plain i
  | .add a b | .sub a b | .mul a b => plain a && plain b
  | .shl _ a | .shr _ a | .low _ a => plain a
  | _ => false

theorem plain_eval (e : ∀ c, c ∉ late → ∀ i, rd m c i = rd M c i) (x : Exp) (h : plain x = true) : x.eval m l = x.eval M l := by
  induction x with
  | lit | var => rfl
  | load c i ih =>
    simp only [plain, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    simp only [Exp.eval, ih h.2, e c h.1]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [plain, Bool.and_eq_true] at h
    simp only [Exp.eval, iha h.1, ihb h.2]
  | shl k a ih | shr k a ih | low k a ih => simp only [Exp.eval, ih h]
  | _ => cases h

set_option maxRecDepth 4000 in
theorem plain_arrays (a : Nat) : plain (GateR.arrays a) = true := by
  unfold GateR.arrays; split <;> rfl

theorem V_congr (e : ∀ c, c ∉ late → ∀ i, rd m c i = rd M c i) : GateR.V m = GateR.V M := by
  funext a i
  simp only [GateR.V, RO.arrays]
  rw [plain_eval e _ (plain_arrays a)]

theorem kept_col {s : Stmt} (h0 : s.calls = []) (h : ∀ c, c ≠ .rr → c ≠ .ru → c ≠ .gl → s.spares (.cons c .nil) .nil = true) (hg : ∀ i, s.spares .nil (.cons i .nil) = true)
    {c : Col} (h1 : c ≠ .rr) (h2 : c ≠ .ru) (i : Nat) {n : Nat} {l : Loc} : R.wp P (fun _ => True) n s (fun m' _ => rd m' c i = rd m c i) m l := by
  have key : ∀ m' ∈ (s.exec P n m l).mem, rd m' c i = rd m c i := fun m' hm => by
    by_cases g : c = .gl
    · subst g
      have := (R.spares_exec (S := .nil) (fun _ h => absurd h (by simp)) n s (hg (i % 2 ^ 32)) (fun _ h => by rw [h0] at h; exact h) m l m' hm).2
        (i % 2 ^ 32) (.head _) (Nat.mod_lt _ (by decide))
      simpa only [rd, Nat.mod_mod] using this
    · exact (R.spares_exec (S := .nil) (fun _ h => absurd h (by simp)) n s (h c h1 h2 g) (fun _ h => by rw [h0] at h; exact h) m l m' hm).1 c (.head _) g i
  unfold R.wp
  split
  · next e => exact key _ (by rw [e]; rfl)
  all_goals trivial

theorem recrows_kept {c : Col} (h1 : c ≠ .rr) (h2 : c ≠ .ru) (i : Nat) {n : Nat} {l : Loc} :
    R.wp P (fun _ => True) n R.recrowsP (fun m' _ => rd m' c i = rd m c i) m l :=
  kept_col (by decide +kernel) (fun c a b d => by revert a b d; cases c <;> decide +kernel) (fun i => rfl) h1 h2 i

def Rowed (M : Mem) : Prop := ∃ m, (∀ c, c ∉ late → ∀ i, rd m c i = rd M c i) ∧ Filled m M ∧ Lits m

theorem Ev.seq_go {s t : Stmt} (h : Ev P (.seq s t) m l (.go m' l')) : ∃ m₁ l₁, Ev P s m l (.go m₁ l₁) ∧ Ev P t m₁ l₁ (.go m' l') := by
  obtain ⟨-, n, h⟩ := h
  cases n with
  | zero => cases h
  | succ n =>
    simp only [Stmt.exec, Stmt.step] at h
    split at h
    · next m₁ l₁ e => exact ⟨m₁, l₁, ⟨nofun, n + 1, e⟩, nofun, n + 1, h⟩
    · next e => exact absurd h (e _ _)

theorem Ev.need_go {c : Cnd} {s : Stmt} (h : Ev P (.ite c s .refuse) m l (.go m' l')) : c.holds m l ∧ Ev P s m l (.go m' l') := by
  obtain ⟨-, n, h⟩ := h
  cases n with
  | zero => cases h
  | succ n =>
    simp only [Stmt.exec, Stmt.step] at h
    split at h
    · next hc => exact ⟨hc, nofun, n + 1, h⟩
    · cases h

theorem Ev.call_go {x : Nat} {f : R.Fn} {as : List Exp} (h : Ev P (.call x f as) m l (.go m' l')) :
    ∃ l₁, Ev P (P f) m (args (as.map (·.eval m l))) (.go m' l₁) := by
  obtain ⟨-, n, h⟩ := h
  cases n with
  | zero => cases h
  | succ n =>
    simp only [Stmt.exec, Stmt.step] at h
    split at h
    · next m₁ l₁ e => cases h; exact ⟨l₁, nofun, n, e⟩
    · next e => exact absurd h (e _ _)

section
variable (hp : P .gate = gateP) (hq : P .recrows = R.recrowsP) (ht : P .top = R.topP)

include hp hq ht in
theorem gate_start {S : List R.Fn} (h : R.Shares P S) (h' : R.Spares P S Soulgem.fileCols Soulgem.fileGls) (hS : ∀ f ∈ R.topCalls, f ∈ S) (hg : Began P es M) :
    ∃ M₀, Started P es M₀ M := by
  obtain ⟨h1, h2, -⟩ := hg.runs
  obtain ⟨m, M₀, m₁, l, _, hbl, h₀, e₃, hc⟩ := hg
  rw [hp] at h₀
  obtain ⟨m₂, l₂, e₁, h₂⟩ := Ev.seq_go h₀
  have z : ∀ x, args [] x = 0 := fun _ => rfl
  have q : ∀ n, R.wp P (· = m) n GateR.program (fun m' _ => m' = m) m (args []) := fun n => by
    have := RO.Stmt.tr_ok (pc := GateR.cols) (pa := GateR.arrays) (P := P) (M := m) (n := n) (d := 0) (l := fun _ => 0) GateW.table fun x => z _
    exact R.wp_mono this fun _ _ q => q.1
  obtain rfl : m₂ = m := Glue.of_wp (Q := fun m' _ => m' = m) (fun n => wp_loose (q n)) e₁
  obtain ⟨g, h₃⟩ := Ev.need_go h₂
  obtain ⟨l₁, e₂⟩ := Ev.call_go h₃
  rw [hq] at e₂
  have kept : ∀ c, c ≠ .rr → c ≠ .ru → ∀ i, rd M₀ c i = rd m₂ c i := fun c a b i =>
    Glue.of_wp (Q := fun m' _ => rd m' c i = rd m₂ c i) (fun n => recrows_kept a b i) e₂
  have late : R.SharedBut M₀ m₁ ∧ rd m₁ .gl 35 = rd M₀ .gl 35 := by
    rcases e₃ with ⟨l, e⟩ | ⟨m₂, l, e, e'⟩ <;> rw [ht] at e <;> obtain ⟨-, n, e⟩ := e
    · exact R.top_shares h h' hS m₁ (by rw [e]; rfl)
    · obtain ⟨-, k, e'⟩ := e'
      have a := R.top_shares h h' hS m₂ (by rw [e]; rfl)
      have b : m₁ ∈ ((P .again).exec P k m₂ (args [])).mem := by rw [e']; rfl
      exact ⟨a.1.trans (R.shared_fn h (hS _ (by decide)) m₁ b).but, ((R.spares_fn h' (hS _ (by decide)) m₁ b).2 35 (by decide) (by decide)).trans a.2⟩
  have rl : ∀ c, c ≠ .cu → ∀ i, rd M c i = rd m₁ c i := fun c a i => by simp only [rd, hc.cols c a]
  have cu : ∀ i < 1024, rd M .cu i = rd m₁ .cu i := fun i hi => by
    simp only [rd, Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega), hc.cu i hi]
  have b : R.SharedBut M₀ M := by
    refine late.1.trans ⟨fun c hc _ h => rl c h, cu, fun i _ _ => rl .gl (by decide) i, fun c hc => ?_, fun i _ => rl .rl (by decide) i⟩
    rcases hc with rfl | rfl <;> exact fun i _ => rl _ (by decide) i
  have e : Glue.ROW = 512 := rfl
  refine ⟨M₀, ⟨_, _, _, hbl, e₁, e₂⟩, ⟨m₁, e₃, rl⟩, b, (rl .gl (by decide) _).trans late.2, (fresh_of g.2).other fun c hc i => (kept c ?_ ?_ i).symm,
    fun c hc a b i => (kept c a b i).trans (hbl c hc i), ?_, h1, h2⟩
  · rintro rfl; revert hc; decide
  · rintro rfl; revert hc; decide
  · have g1 : rd m₂ .gl 137 = rd m₂ .cu ((rd m₂ .cu 0 + 1) % 2 ^ 64) := g.1
    rw [b.runs 0 (by decide)] at h2 ⊢
    rw [b.runs _ (by omega), kept .gl (by decide) (by decide), kept .cu (by decide) (by decide), kept .cu (by decide) (by decide), g1,
      Nat.mod_eq_of_lt (by have := kept .cu (by decide) (by decide) 0; omega)]

theorem gate_table {M₀ : Mem} (hs : Started P es M₀ M) {w : Nat → Tree} (S : R.Stores M₀ w f.decls) {v : Version} (hv : f.version = some v)
    (h147 : rd M₀ .gl 147 = GateW.code v) :
    ∃ Φ, Passed f Φ ∧ GateW.Found (GateR.V M₀) (GateR.V M₀ 119 0) (GateR.V M₀ 119 1) (GateR.V M₀ 119 2) (nameOf M₀) ∧
      GateW.Marked (GateR.V M₀) (GateR.V M₀ 119 0) (GateR.V M₀ 119 1) (nameOf M₀) f ∧ (.rr ∈ es → .ru ∈ es → Rowed M₀) := by
  obtain ⟨m, l, l', hbl, e₁, e₂⟩ := hs.rows
  have e0 : ∀ c, c ∉ late → ∀ i, rd m c i = rd M₀ c i := fun c h i => by
    simp only [late, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact (Glue.of_wp (Q := fun m' _ => rd m' c i = rd m c i) (fun n => recrows_kept h.1 h.2 i) e₂).symm
  have S₁ : R.Stores m w f.decls := S.same fun c hc => funext (e0 c (by revert c; decide))
  obtain ⟨Φ, h1, h2, h3⟩ := Glue.of_wp (Q := fun _ _ => ∃ Φ, Passed f Φ ∧ GateW.Found (GateR.V m) (GateR.V m 119 0) (GateR.V m 119 1) (GateR.V m 119 2) (nameOf m) ∧
      GateW.Marked (GateR.V m) (GateR.V m 119 0) (GateR.V m 119 1) (nameOf m) f) (fun n => R.wp_mono
    (wp_loose (GateR.program_ok S₁ rfl hv (by rw [e0 .gl (by decide)]; exact h147) fun _ => rfl)) fun _ _ ⟨_, ⟨Φ, _, h2⟩, A, K⟩ => ⟨Φ, h2, A, K⟩) e₁
  have rows : .rr ∈ es → .ru ∈ es → Rowed M₀ := fun a b => ⟨m, e0, Glue.of_wp (Q := fun m' _ => Filled m m' ∧ Lits m)
    (fun n => GateR.Red.rows_ok S₁ h2 h3 (hbl _ a) (hbl _ b)) e₂⟩
  rw [V_congr e0, show nameOf m = nameOf M₀ from funext (R.sameName (e0 .nm (by decide)) (e0 .nb (by decide)))] at h2 h3
  exact ⟨Φ, h1, h2, h3, rows⟩

end

theorem written_shown (m : Mem) (k : Nat) : Layout.written m k = shown m k := by
  refine List.map_congr_left fun i _ => congrArg UInt8.ofNat ?_
  show rd m .ou ((i * 2 ^ 0 % 2 ^ 64 + 0) % 2 ^ 64) = rd m .ou i
  unfold rd; congr 2; omega

section
variable {tied : Frozen (rStore P ops ts) → Bytes → File → Prop}

theorem gate_ok (ht : ∀ F b f, tied F b f → Tied es F b f) : (program P ops ts es K tied About).GateOk := by
  rintro F b f T -
  obtain ⟨-, -, M₀, hs, ⟨w, S⟩, ⟨v, hv, h147⟩, -⟩ := ht F b f T
  obtain ⟨Φ, h, -⟩ := gate_table hs S hv h147
  exact ⟨Φ, h⟩

theorem report_ok (hq : P .report = reportP) (hK : ∀ m₀ m, K m₀ m → Shown m₀ m) (ht : ∀ F b f, tied F b f → Tied es F b f) :
    (program P ops ts es K tied About).ReportOk := by
  refine reportOk (p := P) fun F b f Φ C t T hP hC hr => ?_
  obtain ⟨hr0, hl, M₀, hs, ⟨w, S⟩, ⟨v, hv, h147⟩, low⟩ := ht F b f T
  obtain ⟨Φ', h, h2, h3, -⟩ := gate_table hs S hv h147
  cases hP.unique_table h.toIsTable
  obtain ⟨m, m', l, hk, he, rfl⟩ := hr
  rw [hq] at he
  obtain ⟨-, n, he⟩ := he
  have sh := hs.but.shown
  have A := (sh.trans (hK _ _ hk)).arrays (GateR.tables S rfl h h2 h3 (b := b) (by rw [hs.length, hl, hr0])) low
  rw [← sh.out, ← show (rStore P ops ts).out C = outAt F.mem from hC.about.2.2] at A
  cases n with
  | zero => cases he
  | succ n =>
    simp only [reportP, Stmt.exec, Stmt.step] at he
    split at he
    · next m₁ l₁ h1 =>
      cases he
      exact ⟨_, m, n + 1, args [], _, l₁, _, _, _, A, h1, written_shown _ _⟩
    · next h1 => rw [he] at h1; exact absurd rfl (h1 _ _)

end

end Soulgem.C
