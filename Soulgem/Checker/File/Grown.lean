module

public import Soulgem.Checker.Read.NodeProg
public import Soulgem.Checker.File.CellNode
public import Soulgem.Checker.Infer.Frame

@[expose] public section

namespace Soulgem.R

open Reader (Window Held More MoreLev moreP moreLevP more_ok moreLev_ok)

def _root_.Soulgem.fileCols : List Col := [.nd, .mk, .lt, .wt, .jt, .jw, .ci, .rr, .ru, .rl, .dw, .ld, .na, .ck, .cl, .ct, .cp, .co, .nm, .nb,
  .gc, .gd, .gr, .rb, .rc, .n1, .n2, .n3, .wm, .cu, .pt]
def _root_.Soulgem.fileGls : List Nat := [6, 7] ++ List.range' 11 21 ++ List.range' 35 29 ++ List.range' 70 26 ++ List.range' 100 60 ++ List.range' 162 94

abbrev _root_.Soulgem.SameFile : Mem → Mem → Prop := Apart fileCols fileGls

structure Fine (m : Mem) : Prop where
  window : Window m
  levels : LevelsWf m

def newCols : List Col := [.nd, .mk, .wt, .jw, .rl]

structure Grown (m m' : Mem) : Prop where
  cols : ∀ c ∈ fileCols, c ∉ newCols → ∀ i, rd m' c i = rd m c i
  gl : ∀ i ∈ fileGls, i ∉ [35, 37] → rd m' .gl i = rd m .gl i
  more : levelCount m ≤ levelCount m' ∧ rd m .gl 37 ≤ rd m' .gl 37
  low : ∀ c, c = .nd ∨ c = .mk → ∀ i < 2 ^ 30, rd m' c i = rd m c i
  levels : ∀ i < levelCount m, rd m' .rl i = rd m .rl i
  fine : Fine m → Fine m' ∧ ∀ e t, e < rd m .gl 37 → Held m e t → Held m' e t

variable {m m' m'' : Mem} {P : Fn → Stmt} {n : Nat} {l : Loc}

theorem Grown.trans (h : Grown m m') (h' : Grown m' m'') : Grown m m'' where
  cols c a b i := (h'.cols c a b i).trans (h.cols c a b i)
  gl i a b := (h'.gl i a b).trans (h.gl i a b)
  more := ⟨Nat.le_trans h.more.1 h'.more.1, Nat.le_trans h.more.2 h'.more.2⟩
  low c a i b := (h'.low c a i b).trans (h.low c a i b)
  levels i a := (h'.levels i (Nat.lt_of_lt_of_le a h.more.1)).trans (h.levels i a)
  fine a := ⟨(h'.fine (h.fine a).1).1, fun e t b c => (h'.fine (h.fine a).1).2 e t (Nat.lt_of_lt_of_le b h.more.2) ((h.fine a).2 e t b c)⟩

theorem Grown.fixes (h : Grown m m') : Fixes m m' where
  col c hc := h.cols c ((by decide : ∀ c ∈ meaningCols, c ∈ fileCols) c hc) ((by decide : ∀ c ∈ meaningCols, c ∉ newCols) c hc)
  last := h.gl 144 (by decide +kernel) (by decide)
  rl := h.levels
  more := h.more.1

theorem _root_.Soulgem.SameFile.col (s : SameFile m m') : ∀ c ∈ fileCols, ∀ i, rd m' c i = rd m c i := fun c hc =>
  s.1 c hc (by rintro rfl; revert hc; decide)

theorem _root_.Soulgem.SameFile.count (s : SameFile m m') : ∀ i ∈ fileGls, rd m' .gl i = rd m .gl i := fun i hi =>
  s.2 i hi ((by decide +kernel : ∀ i ∈ fileGls, i < 2 ^ 32) i hi)

theorem fileOk {m : Mem} (hw : LevelsWf m) : Levels.FileOk m (Levels.nfile m) := fun c hc h0 => by
  have w := hw c (by omega) hc
  unfold LevelWf at w; dsimp only at w
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_right (show ¬ rd m .rl c / 2 ^ 62 = 1 from h)] at w; exact w.1
  · rw [ite_eq_right (show ¬ rd m .rl c / 2 ^ 62 = 1 from fun e => by rw [Levels.kd] at h; omega)] at w
    exact w.2 fun e => by rw [Levels.kd] at h; omega

theorem levelsWf_same (h : LevelsWf m) (e : levelCount m' = levelCount m) (n : lastName m' = lastName m) (r : ∀ i < levelCount m, rd m' .rl i = rd m .rl i) : LevelsWf m' :=
  fun i h0 hi => by
    rw [e] at hi
    simpa only [LevelWf, n, r i hi] using h i h0 hi

theorem _root_.Soulgem.SameFile.grown (s : SameFile m m') : Grown m m' := by
  have c := s.col
  have g := s.count
  have g35 : levelCount m' = levelCount m := g 35 (by decide +kernel)
  have g37 := g 37 (by decide +kernel)
  have K : Fixes m m' := ⟨fun d hd => c d ((by decide : ∀ c ∈ meaningCols, c ∈ fileCols) d hd), g 144 (by decide +kernel), fun i _ => c .rl (by decide) i, Nat.le_of_eq g35.symm⟩
  refine ⟨fun d hd _ => c d hd, fun i hi _ => g i hi, ⟨Nat.le_of_eq g35.symm, Nat.le_of_eq g37.symm⟩, fun d hd i _ => c d (by rcases hd with rfl | rfl <;> decide) i,
    fun i _ => c .rl (by decide) i, fun f => ?_⟩
  obtain ⟨w, t⟩ := f.window.move K (fun d hd => c d (by revert d; decide)) ⟨g 36 (by decide +kernel), g37⟩
  exact ⟨⟨w, levelsWf_same f.levels g35 K.last fun i _ => c .rl (by decide) i⟩, fun e x _ h =>
    ⟨h.lt, (t e h.reps.wf).2.trans h.reps.tree, (t e h.reps.wf).1⟩⟩

theorem Grown.refl (m : Mem) : Grown m m := SameFile.grown (.refl m)

theorem _root_.Soulgem.Reader.More.grown (f : Fine m) (h : More m m') : Grown m m' where
  cols c a b := h.cols c (by revert c; decide) (by rintro rfl; revert a; decide)
  gl i a b := h.gl i ((by decide +kernel : ∀ i ∈ fileGls, i < 2 ^ 32) i a) (by rintro rfl; exact b (by decide))
  more := ⟨Nat.le_of_eq (h.gl 35 (by decide) (by decide)).symm, by rw [h.next.2.2]; omega⟩
  low := h.low
  levels i _ := h.cols .rl (by decide) (by decide) i
  fine _ := ⟨⟨h.window, levelsWf_same f.levels (h.gl 35 (by decide) (by decide)) (h.gl 144 (by decide) (by decide)) fun i _ => h.cols .rl (by decide) (by decide) i⟩, h.old⟩

theorem _root_.Soulgem.Reader.MoreLev.grown (f : Fine m) (h : MoreLev m m') : Grown m m' where
  cols c a b := h.cols c (by rintro rfl; exact b (by decide)) (by rintro rfl; revert a; decide)
  gl i a b := h.gl i ((by decide +kernel : ∀ i ∈ fileGls, i < 2 ^ 32) i a) (by rintro rfl; exact b (by decide))
  more := ⟨by rw [h.next.2]; omega, Nat.le_of_eq (h.gl 37 (by decide) (by decide)).symm⟩
  low c a i _ := h.cols c (by rcases a with rfl | rfl <;> decide) (by rcases a with rfl | rfl <;> decide) i
  levels := h.low
  fine _ := by
    have n : lastName m' = lastName m := h.gl 144 (by decide) (by decide)
    refine ⟨⟨h.window, fun i h0 hi => ?_⟩, fun e t _ q => ⟨q.lt, (h.terms e q.reps.wf).2.trans q.reps.tree, (h.terms e q.reps.wf).1⟩⟩
    by_cases e : i < levelCount m
    · simpa only [LevelWf, n, h.low i e] using f.levels i h0 e
    · obtain rfl : i = levelCount m := by have := h.next.2; omega
      exact h.new

def Stmt.plain : Stmt → Bool
  | store .. | call .. => false
  | seq s t | ite _ s t => s.plain && t.plain
  | loop _ s => s.plain
  | _ => true

def Stmt.goes : Stmt → Bool
  | skip | set .. | store .. => true
  | seq s t | ite _ s t => s.goes && t.goes
  | _ => false

def Stmt.early (s : Stmt) : Bool := s.plain || s.goes || match s with
  | seq s t => s.plain && t.early || s.early && t.goes
  | ite _ s t => s.early && t.early
  | _ => false

theorem quiet_exec : ∀ (n : Nat) (s : Stmt), s.plain = true → ∀ m l, ∀ m' ∈ (s.exec P n m l).mem, m' = m := by
  intro n
  induction n with
  | zero => simp [Stmt.exec, Out.mem]
  | succ n ih =>
    intro s
    simp only [Stmt.exec]
    induction s with
    | skip | refuse | set => rintro _ m l _ ⟨⟩; rfl
    | store | call => intro h; cases h
    | seq s t hs ht =>
      intro h m l
      simp only [Stmt.plain, Bool.and_eq_true] at h
      have hs := hs h.1 m l
      simp only [Stmt.step]
      cases e : s.step P (Stmt.exec P n) m l with
      | go m₁ l₁ => rw [e] at hs; obtain rfl := hs m₁ rfl; exact ht h.2 _ _
      | stop m₁ => rwa [e] at hs
      | none => simp [Out.mem]
    | ite c s t hs ht =>
      intro h m l
      simp only [Stmt.plain, Bool.and_eq_true] at h
      simp only [Stmt.step]; split
      · exact hs h.1 m l
      · exact ht h.2 m l
    | loop c s hs =>
      intro h m l
      have hs := hs h m l
      simp only [Stmt.step]; split
      · cases e : s.step P (Stmt.exec P n) m l with
        | go m₁ l₁ => rw [e] at hs; obtain rfl := hs m₁ rfl; exact ih (.loop c s) h _ _
        | stop m₁ => rwa [e] at hs
        | none => simp [Out.mem]
      · rintro _ ⟨⟩; rfl

theorem goes_step {x : Stmt → Mem → Loc → Out} : ∀ (s : Stmt), s.goes = true → ∀ m l m', s.step P x m l ≠ .stop m'
  | .skip, _, _, _, _ | .set .., _, _, _, _ | .store .., _, _, _, _ => by simp [Stmt.step]
  | .seq s t, h, m, l, m' => by
    simp only [Stmt.goes, Bool.and_eq_true] at h
    simp only [Stmt.step]
    cases e : s.step P x m l with
    | go m₁ l₁ => exact goes_step t h.2 _ _ _
    | stop m₁ => exact absurd e (goes_step s h.1 _ _ _)
    | none => simp
  | .ite c s t, h, m, l, m' => by
    simp only [Stmt.goes, Bool.and_eq_true] at h
    simp only [Stmt.step]; split
    · exact goes_step s h.1 _ _ _
    · exact goes_step t h.2 _ _ _

theorem early_stop : ∀ {s : Stmt}, s.early = true → s.exec P n m l = .stop m' → m' = m := by
  cases n with
  | zero => intro s _ e; cases e
  | succ n =>
    intro s
    induction s generalizing m l with
    | seq s t hs ht =>
      intro h e
      rw [Stmt.early, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact quiet_exec _ _ h _ _ _ (by rw [e]; rfl)
      · exact absurd e (goes_step _ h _ _ _)
      · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        simp only [Stmt.exec, Stmt.step] at e hs ht
        cases e' : s.step P (Stmt.exec P n) m l with
        | go m₁ l₁ =>
          rw [e'] at e
          rcases h with h | h
          · obtain rfl := quiet_exec (P := P) (n + 1) s h.1 m l m₁ (by simp only [Stmt.exec]; rw [e']; rfl)
            exact ht h.2 e
          · exact absurd e (goes_step _ h.2 _ _ _)
        | stop m₁ =>
          rw [e'] at e; cases e
          rcases h with h | h
          · exact quiet_exec (P := P) (n + 1) s h.1 m l _ (by simp only [Stmt.exec]; rw [e']; rfl)
          · exact hs h.1 e'
        | none => rw [e'] at e; cases e
    | ite c s t hs ht =>
      intro h e
      rw [Stmt.early, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact quiet_exec _ _ h _ _ _ (by rw [e]; rfl)
      · exact absurd e (goes_step _ h _ _ _)
      · simp only [Bool.and_eq_true] at h
        simp only [Stmt.exec, Stmt.step] at e hs ht
        split at e
        · exact hs h.1 e
        · exact ht h.2 e
    | _ =>
      intro h e
      simp only [Stmt.early, Bool.or_false, Bool.or_eq_true] at h
      rcases h with h | h
      · exact quiet_exec _ _ h _ _ _ (by rw [e]; rfl)
      · exact absurd e (goes_step _ h _ _ _)

theorem early_mem {s : Stmt} {R : Mem → Prop} (h : s.early = true) (h0 : R m) (h1 : ∀ n, wp P (fun _ => True) n s (fun m' _ => R m') m l) :
    wp P R n s (fun m' _ => R m') m l := by
  have h1 := h1 n
  unfold wp at *
  cases e : s.exec P n m l with
  | go => rwa [e] at h1
  | stop => rw [early_stop h e]; exact h0
  | none => trivial

def entry (j : Nat) : Exp := .load .rp (.add (.shl 2 (.var 1)) (.lit j))

/-- Adds argument 0 many terms and levels, then refuses, so that the store restarts with them. -/
def nodesP : Stmt :=
  .set 1 (.lit 0) ;; .loop (.lt (.var 1) (.var 0)) (
    .ite (.lt (entry 0) (.lit 8)) (.call 2 .more [entry 0, entry 1, entry 2, entry 3]) (.call 2 .morelev [.sub (entry 0) (.lit 8), entry 1, entry 2]) ;;
    .set 1 (.add (.var 1) (.lit 1))) ;; .refuse

theorem nodes_grown (h1 : P .more = moreP) (h2 : P .morelev = moreLevP) (f : Fine m) : ∀ m' ∈ (nodesP.exec P n m l).mem, Grown m m' := by
  have grows : ∀ {s : Stmt} {m₁ : Mem} {l₁ : Loc} {k : Nat}, s = moreP ∨ s = moreLevP → Grown m m₁ → wp P (Grown m) k s (fun m' _ => Grown m m') m₁ l₁ := fun hs h => by
    have F := (h.fine f).1
    rcases hs with rfl | rfl
    · exact early_mem (by decide +kernel) h fun k => wp_mono (more_ok F.window) fun _ _ q => h.trans (q.1.grown F)
    · exact early_mem (by decide +kernel) h fun k => wp_mono (moreLev_ok F.window) fun _ _ q => h.trans (q.1.grown F)
  have key : wp P (Grown m) n nodesP (fun m' _ => Grown m m') m l := by
    refine wp_seq (wp_set (wp_seq (wp_loop (fun m' _ => Grown m m') (.refl m) (fun k _ m₁ l₁ h _ => ?_) fun m₁ l₁ h _ => wp_refuse h)))
    refine wp_seq (wp_ite (fun _ => wp_call fun k _ => ?_) fun _ => wp_call fun k _ => ?_)
    · rw [h1]; exact wp_mono (grows (.inl rfl) h) fun _ _ q => wp_set q
    · rw [h2]; exact wp_mono (grows (.inr rfl) h) fun _ _ q => wp_set q
  unfold wp at key
  intro m' hm
  cases e : nodesP.exec P n m l with
  | go => rw [e] at key hm; cases hm; exact key
  | stop => rw [e] at key hm; cases hm; exact key
  | none => rw [e] at hm; cases hm

theorem nodes_stops {Q : Mem → Loc → Prop} : wp P (fun _ => True) n nodesP Q m l := by
  refine wp_seq (wp_set (wp_seq (wp_mono (Q' := fun _ _ => True) ?_ fun _ _ _ => wp_refuse trivial)))
  unfold wp; split <;> trivial

end Soulgem.R
