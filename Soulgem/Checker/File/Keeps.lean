module

public import Soulgem.Checker.Infer.Frame
public import Soulgem.Checker.Read.NodeProg
public import Soulgem.Checker.Read.Parts

/-! A store into the nodes is allowed at an index with bit 30, which is visible in the program text. -/

@[expose] public section

namespace Soulgem.R

open Reader (frozenCols)

def sharedCols : List Col := frozenCols ++ [.ck, .cl, .ct, .co, .rr, .ru, .na, .cu, .pt]

/-- Counter 35, the number of levels, is left out as a worker may add levels; 157 is that number in the file. -/
def sharedGl : List Nat := fileCounters.tail ++ [157, 6, 7] ++ List.range' 16 3 ++ List.range' 60 4 ++ List.range' 70 10 ++ List.range' 100 3 ++ List.range' 128 18

structure Shared (m m' : Mem) : Prop where
  cols : ∀ c ∈ sharedCols, ∀ i, rd m' c i = rd m c i
  gl : ∀ i ∈ sharedGl, rd m' .gl i = rd m .gl i
  low : ∀ c, c = .nd ∨ c = .mk → ∀ i < 2 ^ 30, rd m' c i = rd m c i
  levels : ∀ i < rd m .gl 157, rd m' .rl i = rd m .rl i

theorem Shared.refl (m : Mem) : Shared m m := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem Shared.trans {m m' m'' : Mem} (h : Shared m m') (h' : Shared m' m'') : Shared m m'' :=
  ⟨fun c hc i => (h'.cols c hc i).trans (h.cols c hc i), fun i hi => (h'.gl i hi).trans (h.gl i hi),
    fun c hc i hi => (h'.low c hc i hi).trans (h.low c hc i hi),
    fun i hi => (h'.levels i (by rw [h.gl 157 (by decide)]; exact hi)).trans (h.levels i hi)⟩

def claimGls : List Nat := List.range' 60 4 ++ List.range' 70 10 ++ List.range' 100 3

structure SharedBut (m m' : Mem) : Prop where
  cols : ∀ c ∈ sharedCols, c ≠ .na → c ≠ .cu → ∀ i, rd m' c i = rd m c i
  runs : ∀ i < 1024, rd m' .cu i = rd m .cu i
  gl : ∀ i ∈ sharedGl, i ∉ claimGls → rd m' .gl i = rd m .gl i
  low : ∀ c, c = .nd ∨ c = .mk → ∀ i < 2 ^ 30, rd m' c i = rd m c i
  levels : ∀ i < rd m .gl 157, rd m' .rl i = rd m .rl i

theorem Shared.but {m m' : Mem} (h : Shared m m') : SharedBut m m' :=
  ⟨fun c hc _ _ => h.cols c hc, fun i _ => h.cols .cu (by decide) i, fun i hi _ => h.gl i hi, h.low, h.levels⟩

theorem SharedBut.refl (m : Mem) : SharedBut m m := (Shared.refl m).but

theorem SharedBut.trans {m m' m'' : Mem} (h : SharedBut m m') (h' : SharedBut m' m'') : SharedBut m m'' :=
  ⟨fun c hc a b i => (h'.cols c hc a b i).trans (h.cols c hc a b i), fun i hi => (h'.runs i hi).trans (h.runs i hi),
    fun i hi n => (h'.gl i hi n).trans (h.gl i hi n), fun c hc i hi => (h'.low c hc i hi).trans (h.low c hc i hi),
    fun i hi => (h'.levels i (by rw [h.gl 157 (by decide) (by decide)]; exact hi)).trans (h.levels i hi)⟩

def safeStore (c : Col) (i : Exp) : Bool := match c, i with
  | .gl, .lit k => k < 2 ^ 32 && !sharedGl.contains k
  | .gl, _ => false
  | c, .or (.lit k) _ => !(.rl :: sharedCols).contains c && (k.testBit 30 || !([Col.nd, .mk].contains c))
  | c, _ => !(sharedCols ++ [Col.nd, .mk, .rl]).contains c

def Stmt.shares : Stmt → Bool
  | store c i _ => safeStore c i
  | seq s t | ite _ s t => s.shares && t.shares
  | loop _ s => s.shares
  | _ => true

def Shares (P : Fn → Stmt) (S : List Fn) : Prop := ∀ f ∈ S, ((P f).shares = true ∨ P f = Reader.moreLevP) ∧ ∀ g ∈ (P f).calls, g ∈ S

variable {P : Fn → Stmt} {S : List Fn}

theorem shared_wr {c : Col} {i v : Nat} {m : Mem} (h0 : c ≠ .rl) (h1 : c ∉ sharedCols) (h2 : c = .gl → i % 2 ^ 32 ∉ sharedGl)
    (h3 : c = .nd ∨ c = .mk → 2 ^ 30 ≤ i % 2 ^ 32) : Shared m (wr m c i v) := by
  refine ⟨fun d hd j => rd_wr_col (by rintro rfl; exact h1 hd) .., fun j hj => ?_, fun d hd j hj => ?_, fun j _ => rd_wr_col h0.symm ..⟩ <;>
    rw [Reader.rd_wr, ite_eq_right]
  · rintro ⟨e, h⟩
    have : j < 2 ^ 32 := (by decide : ∀ j ∈ sharedGl, j < 2 ^ 32) j hj
    exact h2 e.symm (by rw [← h, Nat.mod_eq_of_lt this]; exact hj)
  · rintro ⟨rfl, h⟩
    have := h3 hd; omega

theorem bit30 {a b : Nat} (h : a.testBit 30 = true) : 2 ^ 30 ≤ (a ||| b) % 2 ^ 32 := by
  refine Nat.ge_two_pow_of_testBit (i := 30) ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, h]; rfl

theorem safe_store {c : Col} {i e : Exp} {m : Mem} {l : Loc} (h : safeStore c i = true) :
    Shared m (wr m c (i.eval m l) (e.eval m l)) := by
  unfold safeStore at h
  split at h
  · next k =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact shared_wr (by decide) (by decide) (fun _ => by rw [Exp.eval, Nat.mod_eq_of_lt h.1]; exact h.2) (by simp)
  · cases h
  · next k a hc =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons, not_or] at h
    refine shared_wr h.1.1 h.1.2 (fun e => absurd e hc) fun e => ?_
    rcases h.2 with h | h
    · exact bit30 h
    · exact absurd e (not_or.mpr ⟨h.1, h.2.1⟩)
  · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, List.mem_cons, not_or] at h
    exact shared_wr h.2.2.2.1 h.1 (fun e => absurd e (by assumption)) fun e => absurd e (not_or.mpr ⟨h.2.1, h.2.2.1⟩)

theorem shared_lev {m : Mem} {w u : Nat} (h : rd m .gl 157 ≤ rd m .gl 35) (b : rd m .gl 35 < 2 ^ 32) : Shared m (wr (wr m .rl (rd m .gl 35) w) .gl 35 u) := by
  have o : ∀ c, c ≠ .rl → c ≠ .gl → ∀ i, rd (wr (wr m .rl (rd m .gl 35) w) .gl 35 u) c i = rd m c i := fun c a b i => by rw [rd_wr_col b, rd_wr_col a]
  refine ⟨fun c hc => o c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide), fun i hi => ?_,
    fun c hc i _ => o c (by rcases hc with rfl | rfl <;> decide) (by rcases hc with rfl | rfl <;> decide) i, fun i hi => ?_⟩
  · have := (by decide : ∀ i ∈ sharedGl, i < 2 ^ 32 ∧ i ≠ 35) i hi
    rw [rd_wr_ne _ _ _ (by omega), rd_wr_col (by decide)]
  · rw [rd_wr_col (by decide), rd_wr_ne _ _ _ (by omega)]

theorem shared_moreLev {n : Nat} {m : Mem} {l : Loc} : ∀ m' ∈ (Reader.moreLevP.exec P n m l).mem, Shared m m' := by
  have key : wp P (Shared m) n Reader.moreLevP (fun m' _ => Shared m m') m l := by
    refine wp_seq (wp_ite (fun h => wp_skip ?_) fun _ => wp_refuse (.refl m))
    have h : rd m .gl 157 ≤ rd m .gl 35 := Nat.le_of_not_lt h
    have fin : ∀ l1 : Loc, l1 31 = rd m .gl 35 → rd m .gl 35 < 2 ^ 31 - 1 → wp P (Shared m) n (.seq (.store .rl (.var 31) (.var 36)) (.seq (.store .gl (.lit 35) (.add (.var 31) (.lit 1))) (.set 0 (.var 31))))
        (fun m' _ => Shared m m') m l1 := fun l1 e b => by
      refine wp_seq (wp_store (wp_seq (wp_store (wp_set ?_))))
      show Shared m (wr (wr m .rl (l1 31) _) .gl 35 _)
      rw [e]; exact shared_lev h (by omega)
    refine wp_seq (wp_set (wp_seq (wp_ite (fun b => wp_skip ?_) fun _ => wp_refuse (.refl m))))
    have b : rd m .gl 35 < 2 ^ 31 - 1 := b
    refine wp_seq (wp_ite (fun _ => wp_seq (wp_ite (fun _ => wp_skip (wp_set ?_)) fun _ => wp_refuse (.refl m)))
      fun _ => wp_seq (wp_ite (fun _ => wp_skip (wp_set ?_)) fun _ => wp_refuse (.refl m)))
    · exact fin _ ((Reader.set_ne (by decide)).trans Reader.set_same) b
    · exact fin _ ((Reader.set_ne (by decide)).trans Reader.set_same) b
  unfold wp at key
  intro m' hm
  cases e : Reader.moreLevP.exec P n m l with
  | go => rw [e] at key hm; cases hm; exact key
  | stop => rw [e] at key hm; cases hm; exact key
  | none => rw [e] at hm; cases hm

theorem shared_exec (hS : Shares P S) (n : Nat) (s : Stmt) (h1 : s.shares = true) (h2 : ∀ g ∈ s.calls, g ∈ S) (m : Mem) (l : Loc) :
    ∀ m' ∈ (s.exec P n m l).mem, Shared m m' := by
  induction n generalizing s m l with
  | zero => simp [Stmt.exec, Out.mem]
  | succ n ih =>
    simp only [Stmt.exec]
    induction s generalizing m l with
    | skip | refuse | set => rintro _ ⟨⟩; exact .refl m
    | store c i e => rintro _ ⟨⟩; exact safe_store h1
    | seq s t hs ht =>
      simp only [Stmt.shares, Bool.and_eq_true, Stmt.calls, List.mem_append] at h1 h2
      have hs := hs h1.1 (fun g hg => h2 g (.inl hg)) m l
      simp only [Stmt.step]
      cases e : s.step P (Stmt.exec P n) m l with
      | go m₁ l₁ =>
        rw [e] at hs
        exact fun m' h => (hs m₁ rfl).trans (ht h1.2 (fun g hg => h2 g (.inr hg)) m₁ l₁ m' h)
      | stop m₁ => rwa [e] at hs
      | none => simp [Out.mem]
    | ite c s t hs ht =>
      simp only [Stmt.shares, Bool.and_eq_true, Stmt.calls, List.mem_append] at h1 h2
      simp only [Stmt.step]
      split
      · exact hs h1.1 (fun g hg => h2 g (.inl hg)) m l
      · exact ht h1.2 (fun g hg => h2 g (.inr hg)) m l
    | loop c s hs =>
      have hs := hs h1 h2 m l
      simp only [Stmt.step]
      split
      · cases e : s.step P (Stmt.exec P n) m l with
        | go m₁ l₁ => rw [e] at hs; exact fun m' h => (hs m₁ rfl).trans (ih (.loop c s) h1 h2 m₁ l₁ m' h)
        | stop m₁ => rwa [e] at hs
        | none => simp [Out.mem]
      · rintro _ ⟨⟩; exact .refl m
    | call x f as =>
      have hs := h2 f (by simp [Stmt.calls])
      have hf := hS f hs
      have : ∀ m' ∈ ((P f).exec P n m (args (as.map (·.eval m l)))).mem, Shared m m' :=
        hf.1.elim (fun h => ih (P f) h hf.2 m _) fun h => by rw [h]; exact shared_moreLev
      simp only [Stmt.step]
      cases e : (P f).exec P n m (args (as.map (·.eval m l))) with
      | go m₁ l₁ => rw [e] at this; exact this
      | stop m₁ => rwa [e] at this
      | none => simp [Out.mem]

theorem shared_fn (hS : Shares P S) {f : Fn} (hf : f ∈ S) {n : Nat} {m : Mem} {l : Loc} :
    ∀ m' ∈ ((P f).exec P n m l).mem, Shared m m' :=
  (hS f hf).1.elim (fun h => shared_exec hS n _ h (hS f hf).2 m l) fun h => by rw [h]; exact shared_moreLev

end Soulgem.R
