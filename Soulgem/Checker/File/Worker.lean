module

public import Soulgem.Theory.Native.NatClaims
public import Soulgem.Whole.QuotRow
public import Soulgem.Whole.RStore
public import Soulgem.Checker.File.ReadProg
public import Soulgem.Checker.Gate.Stated
public import Soulgem.Checker.Records.Owed
public import Soulgem.Checker.Evaluate.Reset
public import Soulgem.Checker.Recursors.RowMean
public import Soulgem.Checker.File.Grown

@[expose] public section

namespace Soulgem.R

open Reader
open GateR (ownRecord rowOf outAt constName V)

variable {Φ : Table} {C : Fixed Φ} {M m m' m₁ m₂ : Mem} {nm pn : Nat → Name} {f : File} {w : Nat → Tree} {τ υ σ : State} {a : Nat} {s : List Char}

structure Gated (M : Mem) (f : File) (w : Nat → Tree) (Φ : Table) : Prop where
  stores : Stores M w f.decls
  passed : Passed f Φ
  found : GateW.Found (V M) (V M 119 0) (V M 119 1) (V M 119 2) (nameOf M)
  marked : GateW.Marked (V M) (V M 119 0) (V M 119 1) (nameOf M) f
  room : sumX M (lastName M) ≤ ROOM

def OfProof (M : Mem) (r : Nat) : Prop := rd M .ck r = 1 ∨ rd M .ck r = 5

def SameValues (M m : Mem) (all : Prop) : Prop :=
  ∀ r, 0 < r → r ≤ constCount M → rd M .ck r ≠ 0 → all ∨ ¬ OfProof M r → rd m .cp r = rd M .cp r

structure AtRest (C : Fixed Φ) (M m : Mem) : Prop where
  shared : SharedBut M m
  rest : Rest C m
  values : SameValues M m True
  names : ∀ a ≤ lastName M, rd m .ci a = rd M .ci a
  sure : Sure m
  claims : Claims C m
  one : One m

theorem SharedBut.col (h : SharedBut M m) (c : Col) (hc : c ∈ sharedCols ∧ c ≠ .na ∧ c ≠ .cu) : ∀ i, rd m c i = rd M c i := h.cols c hc.1 hc.2.1 hc.2.2
theorem SharedBut.count (h : SharedBut M m) (i : Nat) (hi : i ∈ sharedGl ∧ i ∉ claimGls) : rd m .gl i = rd M .gl i := h.gl i hi.1 hi.2

theorem SharedBut.like (h : SharedBut M m) (h0 : rd M .gl 157 = levelCount M) (h1 : levelCount m = rd m .gl 157) : Like M m :=
  ⟨fun c hc => h.cols c (List.mem_append_left _ hc) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide), h0 ▸ h.levels .rl (.inl rfl), h0 ▸ h.levels .dp (.inr rfl), fun i hi => by
    by_cases e : i = 35
    · subst e; exact h1.trans ((h.count 157 (by decide)).trans h0)
    · exact h.count i ((by decide : ∀ i ∈ fileCounters, i ≠ 35 → i ∈ sharedGl ∧ i ∉ claimGls) i hi e), fun i hi => ⟨h.low _ (.inl rfl) i hi, h.low _ (.inr rfl) i hi⟩⟩

theorem Shared.claims (h : Shared M m) (c : Claims C M) : Claims C m := c.move (fun c hc => h.cols c (by revert c; decide)) fun i hi => h.gl i (by revert i; decide)

theorem Anew.single (h : Anew m) : One m := fun _ _ _ _ => ⟨h.one.1, h.one.2.1, by rw [h.one.2.2, Levels.lev, Levels.tr_zero]⟩

theorem Shared.other (h : Shared M m) (o : ∀ c, c ∉ runCols → ∀ i, rd m' c i = rd m c i) (low : ∀ c, c = .nd ∨ c = .mk → ∀ i < 2 ^ 30, rd m' c i = rd m c i) :
    Shared M m' :=
  h.trans ⟨fun c hc i => o c (by revert c; decide) i, fun i _ => o .gl (by decide) i, low, fun c hc i _ => o c (by rcases hc with rfl | rfl <;> decide) i⟩

theorem SharedBut.other (h : SharedBut M m) (o : ∀ c, c ∉ runCols → ∀ i, rd m' c i = rd m c i) (low : ∀ c, c = .nd ∨ c = .mk → ∀ i < 2 ^ 30, rd m' c i = rd m c i) :
    SharedBut M m' :=
  h.trans ⟨fun c hc _ _ i => o c (by revert c; decide) i, fun i _ => o .cu (by decide) i, fun i _ _ => o .gl (by decide) i, low, fun c hc i _ => o c (by rcases hc with rfl | rfl <;> decide) i⟩

def FileNames (M : Mem) (nm : Nat → Name) (G : Ghost) : Prop := GateR.Reads M nm G ∧ ∀ a ≤ lastName M, G.con a 0 = some (nameOf M a, ([]))

theorem RowIs.move {G : Ghost} {r : Nat} {c : Name} (h : RowIs nm C M G r c) (e : ∀ c ∈ ([.ck, .cl, .ct, .dw] : List Col), ∀ i, rd m c i = rd M c i)
    (hp : rd m .cp r = rd M .cp r ∨ OfProof M r ∧ ∃ p, C.pf c = some p ∧ G.term (rd m .cp r - 1) = some p) : RowIs nm C m G r c := by
  have hh : ∀ ps A, HeadIs nm m G r ps A ↔ HeadIs nm M G r ps A := fun ps A => by
    simp only [HeadIs, namesAt, Levels.names, items, e .cl (by decide), e .ct (by decide), e .dw (by decide)]
  have ck := e .ck (by decide) r
  unfold OfProof at hp
  cases hd : Φ.decl c with
  | none => simp only [RowIs, hd] at h
  | some d =>
    cases d with
    | «axiom» | block => simpa only [RowIs, hd, hh, ck] using h
    | «def» ps A v =>
      simp only [RowIs, hd, hh, ck] at h ⊢
      rcases hp with hp | ⟨hp, -⟩
      · rwa [hp]
      · omega
    | thm ps A | «opaque» ps A =>
      simp only [RowIs, hd, hh, ck] at h ⊢
      rcases hp with hp | ⟨-, hp⟩
      · rwa [hp]
      · exact ⟨h.1, h.2.1, fun _ => hp⟩
    | quot =>
      simp only [RowIs, hd, ck] at h ⊢
      rcases hp with hp | ⟨hp, -⟩
      · rwa [hp]
      · omega

theorem ownRecord_some {r : Nat} {c : Name} (h : ownRecord M r = some c) :
    0 < r ∧ r ≤ constCount M ∧ rd M .ck r ≠ 0 ∧ rd M .ck r ≠ 8 ∧ constName M (r - 1) = c := by
  unfold ownRecord at h
  split at h
  · next g => cases h; exact ⟨Nat.pos_of_ne_zero g.1, g.2.1, g.2.2.1, g.2.2.2, rfl⟩
  · cases h

theorem cellOf_eq {i : Nat} (h : gdAt M i 1 < constCount M) (hc : constCount M < 2 ^ 28) : cellOf M i = gdAt M i 1 + 1 :=
  Nat.mod_eq_of_lt (by omega)

theorem inRun_eq (h : SharedBut M m) {r : Nat} : InRun m a r ↔ InRun M a r := by
  simp only [InRun, firstConst, h.col .gd (by decide), h.col .pt (by decide)]

theorem proof_row {j : Nat} (hr : cellOf M j ≤ constCount M) (h0 : 0 < cellOf M j) :
    gdAt M j 1 < constCount M ∧ cellOf M j = gdAt M j 1 + 1 := by
  have l : gdAt M j 1 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have e : cellOf M j = gdAt M j 1 + 1 := by
    unfold cellOf at *
    by_cases h : gdAt M j 1 + 1 < 2 ^ 32
    · exact Nat.mod_eq_of_lt h
    · rw [show gdAt M j 1 + 1 = 2 ^ 32 by omega] at h0; exact absurd h0 (by decide)
  have h1 : gdAt M j 1 < constCount M := by omega
  exact ⟨h1, e⟩

theorem one_const {i j : Nat} {q : Nat} (D : ∀ i < q, DeclWf M i) (hi : i < q) (hj : j < q) (g : gdAt M i 0 ≠ 2) (g' : gdAt M j 0 ≠ 2)
    (e : gdAt M i 1 = gdAt M j 1) : i = j := by
  have a := fun h : i < j => first_mono (p := 0) (fun i _ => D i) (i := i + 1) (Nat.zero_le _) h (Nat.le_of_lt hj)
  have b := fun h : j < i => first_mono (p := 0) (fun i _ => D i) (i := j + 1) (Nat.zero_le _) h (Nat.le_of_lt hi)
  rw [(D i hi).next, size, ite_eq_right g] at a
  rw [(D j hj).next, size, ite_eq_right g'] at b
  omega

theorem in_run {j : Nat} (D : ∀ i < (pointAt M (a + 1)).decl, DeclWf M i) (h1 : (pointAt M a).decl ≤ j) (h2 : j < (pointAt M (a + 1)).decl)
    (g : gdAt M j 0 ≠ 2) (c : cellOf M j = gdAt M j 1 + 1) : InRun M a (cellOf M j) := by
  have k1 := first_mono (p := 0) (fun i _ => D i) (Nat.zero_le _) h1 (Nat.le_of_lt h2)
  have k2 := first_mono (p := 0) (fun i _ => D i) (i := j + 1) (Nat.zero_le _) h2 (Nat.le_refl _)
  rw [(D j h2).next, size, ite_eq_right g] at k2
  show gdAt M (pointAt M a).decl 1 < _ ∧ _ ≤ gdAt M (pointAt M (a + 1)).decl 1
  omega

theorem rowName_eq {r : Nat} (h0 : 0 < r) (h : r < 2 ^ 32) : rowName m r = gcAt m (r - 1) 0 := by
  have e : (r * 2 ^ 4 % 2 ^ 64 + 2 ^ 64 - 16) % 2 ^ 64 = 16 * (r - 1) + 0 := by omega
  rw [rowName, gcAt, e]

section
variable (K : Gated M f w Φ)
include K

theorem row_checked {j : Nat} (hj : j < constCount M) (h : rd M .ck (j + 1) ≠ 0) : flag M j 0 = false := by
  have s := K.stores.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have v1 : (BitVec.ofNat 32 (j + 1)).toNat = j + 1 := Nat.mod_eq_of_lt (by omega)
  have vs : BitVec.ofNat 32 j + 1 = BitVec.ofNat 32 (j + 1) := BitVec.eq_of_toNat_eq (by simp)
  cases hc : flag M j 0 with
  | false => rfl
  | true =>
    have q := congrArg BitVec.toNat (K.marked.off _ ((GateR.lt_count K.stores).mpr (by rwa [v])) ((GateR.checked K.stores hj).mpr hc)).1
    rw [vs, GateR.col (c := .ck) rfl rfl, v1] at q
    exact absurd q h

theorem no_row {j : Nat} (hj : j < constCount M) (hc : flag M j 0 = false) (h : 2 ^ 31 ≤ gcAt M j 6) : rd M .ci (gcAt M j 0) = 0 := by
  have s := K.stores.small.2.1
  have v : (BitVec.ofNat 32 j).toNat = j := Nat.mod_eq_of_lt (by omega)
  have A := K.marked.on (.ofNat 32 j) ((GateR.lt_count K.stores).mpr (by rwa [v])) (by rw [ne_eq, GateR.checked K.stores hj, hc]; decide)
  rcases A.place with ⟨p, -⟩ | ⟨-, p⟩
  · rw [BitVec.lt_def, GateR.V_gc _ rfl (by decide), v] at p
    exact absurd p (Nat.not_lt.mpr h)
  · have e := congrArg BitVec.toNat p
    rw [GateR.col (c := .ci) rfl rfl, GateR.V_gc _ rfl (by decide), v] at e
    exact e

theorem not_led {j : Nat} (hj : j < constCount M) (high : 2 ^ 31 ≤ gcAt M j 6) : rd M .ci (gcAt M j 0) ≠ j + 1 := fun q => by
  obtain ⟨j', hj', e', fl, -⟩ := (GateR.Red.points K.stores K.found K.marked).lead _ (GateR.info_name K.stores (w := w) hj).2 (by omega)
  obtain rfl : j' = j := by omega
  have := no_row K hj fl high
  omega

theorem no_brought {G : Ghost} : GateR.Brought M w (rd M .ci) G := by
  refine ⟨fun j hj high e => absurd e (not_led K hj high), fun i hi g high e => ?_⟩
  have := first_mono (p := 0) (fun i _ => K.stores.wf i) (i := i + 1) (Nat.zero_le _) hi (Nat.le_refl _)
  rw [(K.stores.wf i hi).next, size, ite_eq_right (by omega), K.stores.last] at this
  exact absurd e (not_led K (by omega) high)

end

structure RunIn (C : Fixed Φ) (M : Mem) (a : Nat) (w : Nat → Tree) (m : Mem) : Prop where
  shared : SharedBut M m
  claims : Claims C m
  frozen : rd M .gl 157 = levelCount M
  count : levelCount M ≤ levelCount m
  fine : Fine m
  few : (pointAt M (a + 1)).decl ≤ declCount M
  owns : ∀ j, (pointAt M a).decl ≤ j → j < (pointAt M (a + 1)).decl → IsOwn M j → OwnOk M M w m j
  names : ∀ x ≤ lastName M, rd m .ci x = rd M .ci x ∨ ∃ j, (pointAt M a).decl ≤ j ∧ j < (pointAt M (a + 1)).decl ∧ IsOwn M j ∧
    x = gcAt M (gdAt M j 1) 0 ∧ rd m .ci x = cellOf M j
  proofs : ∀ j, (pointAt M a).decl ≤ j → j < (pointAt M (a + 1)).decl → IsProof M j → j < declCount M →
    ∃ e, rd m .cp (cellOf M j) = e + 1 ∧ e < rd m .gl 37 ∧ Held m e (w (gdAt M j 5))
  others : ∀ r, 0 < r → r ≤ constCount M → rd M .ck r ≠ 0 →
    (∀ j, (pointAt M a).decl ≤ j → j < (pointAt M (a + 1)).decl → IsProof M j → r ≠ cellOf M j) → rd m .cp r = rd M .cp r

/-- The memory of the first process, before a run. -/
structure Aside (M m : Mem) : Prop where
  col : ∀ c, c ≠ .st → c ≠ .na → c ≠ .gl → ∀ i, rd m c i = rd M c i
  gl : ∀ i < 2 ^ 32, i ∉ earlyGls → rd m .gl i = rd M .gl i

structure Says (C : Fixed Φ) (M : Mem) (f : File) : Prop where
  record : C.record = ownRecord M
  rank : C.rank = rowOf M
  out : C.out = outAt M
  pf : C.pf = f.proof
  /-- The kernel has room for the levels that column `xb` and `SORT` allow. -/
  use : ∀ x ≤ lastName M, ∀ ls, (∀ l ∈ ls, l.depth ≤ rd M .xb x + 1) → C.use (nameOf M x) ls
  sort : ∀ l, l.depth ≤ SORT → C.sort l
  proper : Φ.Proper
  blocks : C.toKernel.Blocks

/-- Every row of the term table of a process keeps to the levels that the budget is made for. -/
theorem Says.uses (S : Says C M f) (T : Fixes M m) {t : Nat} (h : Wf m t) : (treeOf m t).Uses C.use C.sort := by
  induction h with
  | @pair t _ h1 h2 h3 _ _ i1 i2 =>
    rw [treeOf]; dsimp only
    rw [ite_eq_left h2, ite_eq_left h3]
    split
    · exact ⟨i1, i2⟩
    split
    · exact ⟨i1, i2⟩
    rw [ite_eq_left (by omega)]; exact ⟨i1, i2⟩
  | letE _ h1 h2 _ i1 => rw [tree_let h1 (h2 0 (by decide)) (h2 1 (by decide)) (h2 2 (by decide))]; exact ⟨i1 0 (by decide), i1 1 (by decide), i1 2 (by decide)⟩
  | proj _ h1 _ h3 _ i1 => rw [tree_proj h1 h3]; exact i1
  | @leaf t _ h1 h2 h3 h4 =>
    rw [tree_leaf h1 h2 h3, leafOf]
    split
    · trivial
    split
    · exact S.sort _ (h4.2.1 ‹_›).2
    split
    · obtain ⟨q1, q2⟩ := h4.2.2.1 ‹_›
      rw [T.name]
      refine S.use _ (by rw [← show lastName m = lastName M from T.last]; exact q1) _ fun l hl => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
      rw [← T.col .xb (by decide)]; exact (q2 i hi).2
    split
    · trivial
    split <;> trivial

def origin (K : Gated M f w Φ) (S : Says C M f) (N : Numbered M nm) : Origin C :=
  ⟨nm, M, w, f, N.inj, N.name, K.stores, K.passed, K.found, K.marked, S.record, S.rank, S.pf, S.proper, S.blocks⟩

theorem SharedBut.fixes (h : SharedBut M m) (h0 : rd M .gl 157 = levelCount M) (h1 : levelCount M ≤ levelCount m) : Fixes M m where
  col c hc := h.col c ((by decide : ∀ c ∈ meaningCols, c ∈ sharedCols ∧ c ≠ .na ∧ c ≠ .cu) c hc)
  last := h.count 144 (by decide)
  rl := h0 ▸ h.levels .rl (.inl rfl)
  dp := h0 ▸ h.levels .dp (.inr rfl)
  more := h1

theorem SharedBut.file_term (h : SharedBut M m) (K : Fixes M m) {t : Nat} (ht : t < 2 ^ 30) (hw : Wf M t) : Wf m t ∧ treeOf m t = treeOf M t :=
  have c := fun i (hi : i ≤ _) => K.cells_low (Nat.lt_of_le_of_lt hi ht) ⟨h.low .nd (.inl rfl) i (Nat.lt_of_le_of_lt hi ht), h.low .mk (.inr rfl) i (Nat.lt_of_le_of_lt hi ht)⟩
  ⟨K.wf hw c, K.tree hw c⟩

theorem SharedBut.grown (h : SharedBut M m) (h0 : rd M .gl 157 ≤ levelCount m) (g : Grown m m') : SharedBut M m' :=
  h.trans ⟨fun c hc _ _ => g.cols c ((by decide : ∀ c ∈ sharedCols, c ∈ fileCols) c hc) ((by decide : ∀ c ∈ sharedCols, c ∉ newCols) c hc),
    fun i _ => g.cols .cu (by decide) (by decide) i,
    fun i hi _ => g.gl i ((by decide +kernel : ∀ i ∈ sharedGl, i ∈ fileGls) i hi) ((by decide : ∀ i ∈ sharedGl, i ∉ [35, 37]) i hi),
    g.low, fun c hc i hi => g.levels c hc i (by rw [h.count 157 (by decide)] at hi; omega)⟩

theorem RunIn.grown (h : RunIn C M a w m) (g : Grown m m') : RunIn C M a w m' := by
  obtain ⟨f, t⟩ := g.fine h.fine
  have c := g.cols .cp (by decide) (by decide)
  refine ⟨h.shared.grown (h.frozen ▸ h.count) g,
    h.claims.move (fun c hc => g.cols c (by revert c; decide) (by revert c; decide)) (fun i hi => g.gl i ((by decide +kernel : ∀ i ∈ 144 :: claimGls, i ∈ fileGls) i hi)
      ((by decide : ∀ i ∈ 144 :: claimGls, i ∉ [35, 37]) i hi)), h.frozen, Nat.le_trans h.count g.more.1, f, h.few, fun j h1 h2 h3 => ?_, fun x hx => ?_, fun j h1 h2 h3 h4 => ?_, fun r h1 h2 h3 h4 => (c r).trans (h.others r h1 h2 h3 h4)⟩
  · obtain ⟨o1, o2, o3⟩ := h.owns j h1 h2 h3
    exact ⟨o1, ⟨Nat.lt_of_lt_of_le o2.1 g.more.2, t _ _ o2.1 o2.2⟩, fun k => let ⟨a, e, b1, b2, b3, b4⟩ := o3 k
      ⟨a, e, b1, Nat.lt_of_lt_of_le b2 g.more.2, t e _ b2 b3, b4⟩⟩
  · rw [g.cols .ci (by decide) (by decide)]; exact h.names x hx
  obtain ⟨e, q1, q2, q3⟩ := h.proofs j h1 h2 h3 h4
  exact ⟨e, (c _).trans q1, Nat.lt_of_lt_of_le q2 g.more.2, t e _ q2 q3⟩

theorem file_levels (K : Gated M f w Φ) (T : Fixes M m) (e : levelCount m = levelCount M) : LevelsWf m := fun i i0 hi => by
  rw [e] at hi
  simpa only [LevelWf, show lastName m = lastName M from T.last, T.rl i hi] using K.stores.levels i i0 hi

theorem run_in (K : Gated M f w Φ) (dM : Deep M) (A : AtRest C M m) (h0 : rd M .gl 157 = levelCount M) (old : ∀ e < rd M .gl 36, ∃ t, Held M e t)
    (R : RunRead M (pointAt M a) (pointAt M (a + 1)) s σ υ m') (X : RunLeft M m a m' υ) (le : υ.Le τ)
    (hw : ∀ i < declCount M, ∀ v, Cites M i v → τ.terms[v]? = some (w v)) (few : (pointAt M (a + 1)).decl ≤ declCount M) : RunIn C M a w m' := by
  obtain ⟨v, vt, V⟩ := X.proofs
  have vw : ∀ i, (pointAt M a).decl ≤ i → i < (pointAt M (a + 1)).decl → ∀ c, Cites M i c → w c = v c := fun i h1 h2 c hc =>
    have ⟨b1, b2⟩ := X.placed.back i h1 h2
    Option.some.inj ((hw i (Nat.lt_of_lt_of_le h2 few) c hc).symm.trans (le _ _ (vt _ b1 c (b2.symm ▸ hc))))
  have Sh : SharedBut M m' := ⟨fun c hc hn hu i => (X.cols c (by revert c; decide) (by rintro rfl; revert hc; decide) i).trans (A.shared.cols c hc hn hu i),
      fun i hi => (X.cols .cu (by decide) (by decide) i).trans (A.shared.runs i hi),
      fun i hi hn => (X.gl i ((by decide : ∀ i ∈ sharedGl, i < 2 ^ 32) i hi) ((by decide : ∀ i ∈ sharedGl, i ∉ Reader.runGls) i hi)).trans (A.shared.gl i hi hn),
      fun c hc i hi => by rcases hc with rfl | rfl <;> [exact (R.like.low i hi).1; exact (R.like.low i hi).2],
      fun c hc i hi => (X.cols c (by rcases hc with rfl | rfl <;> decide) (by rcases hc with rfl | rfl <;> decide) i).trans (A.shared.levels c hc i hi)⟩
  have e35 : levelCount m' = levelCount M := R.like.gl 35 (by decide)
  have T := Sh.fixes h0 (Nat.le_of_eq e35.symm)
  refine ⟨Sh, A.claims.move (fun c hc => X.cols c (by revert c; decide) (by rintro rfl; revert hc; decide)) fun i hi => X.gl i ((by decide : ∀ i ∈ 144 :: claimGls, i < 2 ^ 32) i hi)
      ((by decide : ∀ i ∈ 144 :: claimGls, i ∉ Reader.runGls) i hi), h0, Nat.le_of_eq e35.symm, ⟨⟨fun t _ h1 h2 h3 => ?_, R.rows⟩, file_levels K T e35, T.deep e35 dM⟩, few, fun j h1 h2 h3 => ?_, fun x hx => ?_, fun j h1 h2 h3 h4 => ?_, fun r r0 r1 h h' => ?_⟩
  · by_cases h : t < 2 ^ 30
    · obtain ⟨_, q⟩ := old t (by rw [← Sh.count 36 (by decide)]; exact h1 h)
      exact (Sh.file_term T h q.reps.wf).1
    · obtain ⟨_, q⟩ := R.rest t (h2 (by omega)) (by omega) h3
      exact q.reps.wf
  · have O := V.own j h1 h2 h3
    have c := cellOf_eq O.const K.stores.small.2.1
    obtain ⟨g1, g2, -⟩ := id h3
    refine ⟨O.const, ?_, fun g => ?_⟩
    · rw [vw j h1 h2 _ (.inr (.inl ⟨g1, by omega⟩)), ← A.shared.col .ct (by decide)]; exact O.type
    · rw [vw j h1 h2 _ (.inr (.inr ⟨g, by have := (O.value g).1; omega⟩))]
      obtain ⟨v1, e, v2, v3, v4, v5⟩ := O.value g
      refine ⟨v1, e, ?_, v3, v4, v5⟩
      rw [← A.values _ (by omega) (by have := O.const; omega) h3.2.2 (.inl trivial)]; exact v2
  · refine (V.names x).imp (fun e => e.trans (A.names x hx)) fun ⟨j, h1, h2, h3, h4, h5, _⟩ => ⟨j, h1, h2, h3, ?_, h5⟩
    have := K.stores.small.1
    rwa [Nat.mod_eq_of_lt (by omega)] at h4
  · rw [vw j h1 h2 _ (.inl ⟨h3.1, rfl⟩)]; exact V.put j h1 h2 h3
  · have s := K.stores.small.2.1
    exact (V.rest r (by omega) h').trans (A.values r r0 r1 h (.inl trivial))

theorem RunIn.points (H : RunIn C M a w m) (K : Gated M f w Φ) : GateR.Points M (rd m .ci) := by
  have P := GateR.Red.points K.stores K.found K.marked
  have s := K.stores.small.2.1
  refine ⟨fun x hx h0 => ?_, fun j hj hc low => ?_⟩
  · rcases H.names x hx with e | ⟨j, h1, h2, o, e, e'⟩
    · rw [e] at h0 ⊢; exact P.lead x hx h0
    · have O := (H.owns j h1 h2 o).const
      have c := cellOf_eq O s
      exact ⟨_, O, e'.trans c, row_checked K O (by rw [← c]; exact o.2.2), e⟩
  · rcases H.names _ (GateR.info_name K.stores (w := w) hj).2 with e | ⟨i, h1, h2, o, e, -⟩
    · rw [e]; exact P.kept j hj hc low
    · have := GateR.name_inj K.stores K.found hj (H.owns i h1 h2 o).const (congrArg (nameOf M) e)
      have h := o.2.1
      rw [← this] at h; omega

theorem RunIn.source (H : RunIn C M a w m) (K : Gated M f w Φ) {j : Nat} (hj : j < constCount M) (high : 2 ^ 31 ≤ gcAt M j 6)
    (e : rd m .ci (gcAt M j 0) = j + 1) : ∃ i, (pointAt M a).decl ≤ i ∧ i < (pointAt M (a + 1)).decl ∧ IsOwn M i ∧ gdAt M i 1 = j := by
  have s := K.stores.small.2.1
  have le := (GateR.info_name K.stores (w := w) hj).2
  rcases H.names _ le with q | ⟨i, h1, h2, o, -, q⟩
  · exact absurd (q.symm.trans e) (not_led K hj high)
  · have := cellOf_eq (H.owns i h1 h2 o).const s
    exact ⟨i, h1, h2, o, by omega⟩

theorem RunIn.brought {G : Ghost} (H : RunIn C M a w m) (K : Gated M f w Φ) (hG : ∀ {e t}, Held m e t → G.term e = some t) :
    GateR.Brought M w (rd m .ci) G := by
  have s := K.stores.small.2.1
  refine ⟨fun j hj high e => ?_, fun i hi g high e _ => ?_⟩
  · obtain ⟨i, h1, h2, o, rfl⟩ := H.source K hj high e
    have O := H.owns i h1 h2 o
    rw [← cellOf_eq O.const s]; exact hG O.type.2
  · have k := K.stores.wf i hi
    have hj : gdAt M i 1 < constCount M := by
      have := first_mono (p := 0) (fun i _ => K.stores.wf i) (i := i + 1) (Nat.zero_le _) hi (Nat.le_refl _)
      rw [k.next, size, ite_eq_right (by omega), K.stores.last] at this; omega
    obtain ⟨i', h1, h2, o, q⟩ := H.source K hj high e
    have O := H.owns i' h1 h2 o
    obtain rfl := one_const K.stores.wf (Nat.lt_of_lt_of_le h2 H.few) hi (by have := o.1; omega) (by omega) q
    obtain ⟨v1, n, v2, -, v3, v4⟩ := O.value g
    rw [← cellOf_eq O.const s, v2, Nat.add_sub_cancel]
    exact ⟨v1, hG v3, v4⟩

theorem run_inv (K : Gated M f w Φ) (S : Says C M f) (H : RunIn C M a w m') (one : One m') (rest : Rest C m') (back : rd m' .gl 160 = 0 ∧ rd m' .gl 161 = 0)
    (hn : Numbered M nm) (hz : ZeroSucc M nm)
    (sup : SharedBut M m' → SameValues M m' False → FileNames M nm (startGhost nm pn m') → GateR.Points M (rd m' .ci) →
      GateR.Brought M w (rd m' .ci) (startGhost nm pn m') →
      ((∀ v, 1 < v → Is m' v → FormOk C.B m' (startGhost nm pn m') v) → RedRows m' (startGhost nm pn m') C.B) ∧ TypeTab Φ m' (startGhost nm pn m')) :
    SameValues M m' False ∧ (∀ r, 0 < r → r ≤ constCount M → OfProof M r → rd m' .cp r ≠ rd M .cp r → InRun M a r) ∧ @Inv Φ m' (startGhost nm pn m') C.B (full (origin K S hn) pn) := by
  have Sh := H.shared
  have T := Sh.fixes H.frozen H.count
  have low : ∀ {t}, t < 2 ^ 30 → Wf M t → Wf m' t ∧ treeOf m' t = treeOf M t := Sh.file_term T
  have names : lastName m' = lastName M := Sh.count 144 (by decide)
  have small : lastName m' < 2 ^ 32 := names ▸ Nat.lt_trans K.stores.small.1 (by decide)
  have consts : constCount m' = constCount M := Sh.count 145 (by decide)
  have hn' : Numbered m' nm := ⟨hn.inj, fun i hi => (hn.name i (names ▸ hi)).trans (T.name i).symm⟩
  have hl : LevelsWf m' := H.fine.levels
  have hz' : ZeroSucc m' nm := by
    unfold ZeroSucc; rw [names, Sh.count 6 (by decide), Sh.count 7 (by decide)]; exact hz
  have hu : Used m' := H.fine.window.used
  have Rd : GateR.Reads M nm (startGhost nm pn m') := by
    refine ⟨fun a => ?_, fun t ht h => ?_, hn.name⟩
    · show (if a ≤ lastName m' then some (nm a) else none) = _
      rw [names]; split
      · next h => rw [hn.name a h]
      · rfl
    · obtain ⟨h1, h2⟩ := low ht h
      exact term_some.mpr ⟨by omega, h1, h2⟩
  have D : ∀ i < (pointAt M (a + 1)).decl, DeclWf M i := fun i h => K.stores.wf i (Nat.lt_of_lt_of_le h H.few)
  have own : ∀ j, (pointAt M a).decl ≤ j → j < (pointAt M (a + 1)).decl → IsProof M j → ∀ r, r = cellOf M j → 0 < r → r ≤ constCount M →
      ∃ p, C.pf (constName M (r - 1)) = some p ∧ (startGhost nm pn m').term (rd m' .cp r - 1) = some p := fun j h1 h2 h3 r e r0 r1 => by
    subst e
    have g1 := Nat.lt_of_lt_of_le h2 H.few
    obtain ⟨g2, g3⟩ := proof_row r1 r0
    obtain ⟨n, q1, -, q2⟩ := H.proofs j h1 h2 h3 g1
    refine ⟨w (gdAt M j 5), ?_, ?_⟩
    · rw [S.pf, g3, Nat.add_sub_cancel]
      exact GateR.proof_at K.stores rfl K.passed K.found K.marked g1 h3.1 g2 (g3 ▸ h3.2)
    · rw [q1, Nat.add_sub_cancel]
      exact term_some.mpr ⟨q2.lt, q2.reps.wf, q2.reps.tree⟩
  have val : ∀ r, 0 < r → r ≤ constCount M → rd M .ck r ≠ 0 → rd m' .cp r = rd M .cp r ∨ OfProof M r ∧
      ∃ p, C.pf (constName M (r - 1)) = some p ∧ (startGhost nm pn m').term (rd m' .cp r - 1) = some p := fun r r0 r1 h => by
    have s := K.stores.small.2.1
    by_cases g : ∃ j, (pointAt M a).decl ≤ j ∧ j < (pointAt M (a + 1)).decl ∧ IsProof M j ∧ r = cellOf M j
    · obtain ⟨j, h1, h2, h3, h4⟩ := g
      exact .inr ⟨h4 ▸ h3.2, own j h1 h2 h3 r h4 r0 r1⟩
    · exact .inl (H.others r r0 r1 h fun j h1 h2 h3 h4 => g ⟨j, h1, h2, h3, h4⟩)
  have Pt := H.points K
  have Br := H.brought (G := startGhost nm pn m') K fun h => term_some.mpr ⟨h.lt, h.reps.wf, h.reps.tree⟩
  obtain ⟨s1, s2, s3, s4⟩ := GateR.stated K.stores rfl K.passed K.found K.marked Rd Pt Br S.record S.rank S.out S.pf
  have sv : SameValues M m' False := fun r r0 r1 h h' => (val r r0 r1 h).resolve_right fun g => h'.elim id fun h' => h' g.1
  have sup := sup Sh sv ⟨Rd, fun a ha => Levels.cons_some.mpr ⟨.inl rfl, (Rd.name a).trans (ite_eq_left ha), by
    rw [Levels.entry, rest.lists.nil]; rfl⟩⟩ Pt Br
  refine ⟨sv, fun r r0 r1 h h' => ?_, ?_⟩
  · have s := K.stores.small.2.1
    by_cases g : ∃ j, (pointAt M a).decl ≤ j ∧ j < (pointAt M (a + 1)).decl ∧ IsProof M j ∧ r = cellOf M j
    · obtain ⟨j, h1, h2, h3, rfl⟩ := g
      obtain ⟨-, g3⟩ := proof_row r1 r0
      exact in_run D h1 h2 (by rcases h3.1 with e | e <;> omega) g3
    · exact absurd (H.others r r0 r1 (by rcases h with h | h <;> omega) fun j h1 h2 h3 h4 => g ⟨j, h1, h2, h3, h4⟩) h'
  refine start_inv (o := origin K S hn) rest hn' hl hz' hu back {
    home := by rw [Sh.col .co (by decide) |> funext]; exact s1
    type := fun x c h1 h2 => by
      obtain ⟨A, q1, q2⟩ := s2 x c h1 h2
      refine ⟨A, ?_, ?_⟩
      · rw [q1]; simp only [namesAt, Levels.names, Sh.col .cl (by decide), Sh.col .dw (by decide)]; rfl
      · rw [Sh.col .ct (by decide)]; exact q2
    known := by
      rw [show rowsEnd m' = rowsEnd M from consts, Sh.col .ck (by decide) |> funext]; exact s3
    row := fun r c h => by
      obtain ⟨q1, q2, q3, q4⟩ := s4 r c h
      rw [S.record] at h
      obtain ⟨p1, p2, p3, -, rfl⟩ := ownRecord_some h
      exact ⟨q1, q2, by rw [Sh.col .co (by decide)]; exact q3,
        fun e => (q4 (by rw [rowName_eq p1 (by have := K.stores.small.2.1; omega), gcAt, Sh.col .gc (by decide)] at e; exact e)).move (fun c hc => Sh.col c (by revert c; decide)) (val r p1 p2 p3)⟩
    uses := fun t tt h => by obtain ⟨h1, h2, rfl⟩ := term_some.mp h; exact S.uses T h2
    quot := fun q hq => C.okQuot hq (K.passed.eq_line hq)
    lits := H.claims.lits, litTyped := H.claims.litTyped, native := H.claims.native rest hn' small, litNames := H.claims.litNames rest hn' small one
    reds := sup.1, types := sup.2 } {
    cells := fun c hc => Sh.col c (by revert c; decide)
    points := Pt
    counts := fun i hi => Sh.count i (by revert i; decide)
    name := Rd.name
    term := fun t h => Rd.term t h.1 h.2
    levels := hl
    list := fun p us h i hi => by
      replace h : (if _ then _ else _) = _ := h
      split at h
      · next h1 =>
        exact h1.2 i hi
      · cases h }

theorem owed_rest (K : Gated M f w Φ) {G : Ghost} (H : RunIn C M a w m) (hs : SharedBut M m) (hv : SameValues M m False) (hs' : SharedBut M m') (hc : Claims C m')
    {o : Origin C}
    (hI : @Inv Φ m G C.B (full o pn)) (hd : ∃ G', Drop m G m₁ G' ∧ @Inv Φ m₁ G' C.B (full o pn)) (P : Paid m a m₁ m')
    (run : ∀ r, 0 < r → r ≤ constCount M → OfProof M r → rd m .cp r ≠ rd M .cp r → InRun M a r) (hq : Sure m') : AtRest C M m' := by
  let _ := full o pn
  let _ := seenStat C
  obtain ⟨G', D, hJ⟩ := hd
  have st := hI.tabs.2.1.stamp
  have R₁ : Rest C m₁ := Rest.of_reset (nm := o.nm) (pn := pn) hI.toCore D hJ.toCore hJ.tabs.2.2.2.1 hI.tabs.2.2.1 hI.tabs.2.2.2.2.1 st
    (fun x hx => (FileTab.names hJ.tabs.2.2.2.2.2.2.2.2.2.1 x _).mpr ⟨hx, rfl⟩) hJ.tabs.1
  have s := K.stores.small.2.1
  have ci : ∀ i, rd m₁ .ci i = rd m .ci i := D.same .ci (by decide) (by decide)
  have gc : ∀ i, rd m₁ .gc i = rd M .gc i := fun i => (D.same .gc (by decide) (by decide) i).trans (hs.col .gc (by decide) i)
  have c1 : ∀ i, rd m₁ .ck i = rd M .ck i := fun i => (D.same .ck (by decide) (by decide) i).trans (hs.col .ck (by decide) i)
  refine ⟨hs', R₁.read (fun c h _ => fun i => P.other c i (by rintro rfl; exact h (by decide)) (by rintro rfl; exact h (by decide))
    (by rintro rfl; exact h (by decide))) (fun i _ _ => P.other .gl i (by decide) (by decide) (by decide)) (fun x => ?_), ?_, fun x hx => ?_, hq, hc,
    .move (One.of (m := m₁) (pn := pn) (name := G'.name) fun i hi h0 => ⟨?_, ?_⟩) (fun c hc i => P.other c i (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide)) fun i _ => P.other .gl i (by decide) (by decide) (by decide)⟩
  · rcases P.names x with e | ⟨-, -, -, -, -, e⟩
    · rw [e]; exact P.proofs.2 _
    · rw [e]; exact .inr P.proofs.1
  rotate_left
  · -- a name of the run alone has no row again
    have own : ∀ j, (pointAt M a).decl ≤ j → j < (pointAt M (a + 1)).decl → IsOwn M j → x = gcAt M (gdAt M j 1) 0 → rd M .ci x = 0 := fun j h1 h2 o e => by
      have O := (H.owns j h1 h2 o).const
      rw [e]; exact no_row K O (row_checked K O (by rw [← cellOf_eq O s]; exact o.2.2)) o.2.1
    have small := K.stores.small.1
    rcases P.names x with e | ⟨r, ⟨r0, -⟩, ⟨-, o2⟩, e, e1, e2⟩
    · rcases H.names x hx with q | ⟨j, h1, h2, o, q1, q2⟩
      · rw [e, ci, q]
      · have O := (H.owns j h1 h2 o).const
        have c := cellOf_eq O s
        have nm : ownName m₁ (cellOf M j) = x := by
          rw [ownName, gc, c, Nat.add_sub_cancel, q1]; rfl
        have g := P.gone (cellOf M j) ((inRun_eq hs).mpr (in_run (fun i h => K.stores.wf i (Nat.lt_of_lt_of_le h H.few)) h1 h2 (by have := o.1; omega) c))
          ⟨by rw [c1]; exact o.2.2, by rw [gc, c, Nat.add_sub_cancel]; exact o.2.1⟩ (by rw [nm, ci]; exact q2)
        rw [nm] at g
        rw [g, own j h1 h2 o q1]
    · rw [e2]
      rw [Nat.mod_eq_of_lt (by omega)] at e
      rcases H.names x hx with q | ⟨j, h1, h2, o, q1, -⟩
      · obtain ⟨j, hj, e', fl, ex⟩ := (GateR.Red.points K.stores K.found K.marked).lead x hx (by rw [← q, ← ci, e1]; exact Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) r0))
        obtain rfl : r = j + 1 := by rw [← e1, ci, q, e']
        rw [gc, Nat.add_sub_cancel] at o2
        rw [ex]; exact (no_row K hj fl o2).symm
      · exact (own j h1 h2 o q1).symm
  · rw [← P.other .gl _ (by decide) (by decide) (by decide)] at h0 ⊢; exact (hc.names i hi h0).2.2.2
  · rw [← show G'.con = _ from (hJ.tabs.2.2.2.1 : Levels.Holds o.nm pn m₁ G').con]
    exact ((hJ.tabs.2.2.2.2.2.2.2.1 : LitTab C.B m₁ G').names i hi h0).2.2.2
  intro r r0 r1 h _
  have zero : OfProof M r → rd M .cp r = 0 := fun g => by
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    exact GateR.lent_zero K.stores rfl K.passed K.found K.marked r1 g
  by_cases g : InRun m a r ∧ Lent m₁ r
  · have g' : OfProof M r := by
      have := g.2; unfold Lent at this; rw [c1] at this; exact this.resolve_left h
    rw [P.back r g.1 g.2, zero g']
  · rw [P.kept r (by omega) g, D.same .cp (by decide) (by decide)]
    by_cases g' : OfProof M r
    · refine Decidable.byContradiction fun q => g ⟨(inRun_eq hs).mpr (run r r0 r1 g' q), ?_⟩
      unfold Lent; rw [c1]; exact .inr g'
    · exact hv r r0 r1 h (.inr g')

end Soulgem.R
