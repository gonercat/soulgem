module

public import Soulgem.Checker.Records.Infer
public import Soulgem.Checker.Recursors.RedTabs
public import Soulgem.Checker.Equality.Ops
public import Soulgem.Checker.Numbers.NumNative
public import Soulgem.Checker.Numbers.StrLit
public import Soulgem.Theory.Blocks.TypeRows
public import Soulgem.Checker.Read.Meaning
public import Soulgem.Checker.Blocks.CmpState
public import Soulgem.Checker.Gate.Stated

@[expose] public section

namespace Soulgem.R

open Metalean

variable {Φ : Table} {B : Blocks Φ}

macro "idx" : tactic => `(tactic| (simp only [List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil, or_false, not_or, not_and] at *; omega))

def Reads (T : Tabs B) (cs : List Col) (gs : List Nat) : Prop := ∀ {m m' G}, Core m G B → Grow m G m' G →
  (∀ c ∈ cs, ∀ i, rd m' c i = rd m c i) → (∀ i ∈ gs, rd m' .gl i = rd m .gl i) → T.holds m G → T.holds m' G

def Endures (T : Tabs B) (W : List Col) (U : List Nat) : Prop := ∀ {m m' G}, Core m G B → Grow m G m' G →
  (∀ c, c ∉ W → c ≠ .gl → ∀ i, rd m' c i = rd m c i) → (∀ i < 2 ^ 32, i ∉ U → rd m' .gl i = rd m .gl i) →
  T.holds m G → T.holds m' G

variable {T S : Tabs B} {cs W : List Col} {gs U : List Nat}

theorem Reads.endures (h : Reads T cs gs) (h1 : ∀ c ∈ cs, c ∉ W ∧ c ≠ .gl) (h2 : ∀ i ∈ gs, i < 2 ^ 32 ∧ i ∉ U) : Endures T W U :=
  fun c K a b => h c K (fun x hx => a x (h1 x hx).1 (h1 x hx).2) fun i hi => b i (h2 i hi).1 (h2 i hi).2

theorem Endures.and (h : Endures S W U) (h' : Endures T W U) : Endures (S.and T) W U := fun c K a b => .imp (h c K a b) (h' c K a b)

variable {C : Fixed Φ} {nm pn : Nat → Name}

theorem marks_reads : Reads (marks C) ([.cm]) ([]) := fun _ _ a _ h r c hr hm => h r c hr (by rwa [a .cm (by simp)] at hm)

theorem recs_reads : Reads (recs nm C) (.oa :: .ob :: recCols) ([2, 4, 8, 35, 36, 37, 98, 99, 100, 101, 102, 145]) :=
  fun {m m' G} c K a b (h : Recs nm C m G) => h.fwd c K rfl (b 4 (by simp)) (Nat.le_of_eq (b 2 (by simp)).symm)
    ⟨Nat.le_of_eq (b 8 (by simp)).symm, fun j _ => ⟨a .oa (by simp) j, a .ob (by simp) j⟩⟩ (fun c hc => a c (by simp [hc]))
    (fun i hi => b i (by idx)) fun i h1 h2 => b i (by idx)

theorem rows_reads : Reads (@rows Φ C.B (seenStat C)) ([.nd, .lt, .wt, .jt, .jw, .gk, .gt, .gv, .oa, .ob, .m4])
    ([0, 2, 4, 8, 96, 97]) := by
  let _ := seenStat C
  intro m m' G c K a b (h : Rows m G C.B)
  have s : ser m' = ser m := b 2 (by simp)
  have old : ∀ {t k r}, RowOk m G C.B t k r → RowOk m' G C.B t k r := fun h =>
    h.fwd K c.vals ⟨Nat.le_of_eq (b 8 (by simp)).symm, fun j _ => ⟨a .oa (by simp) j, a .ob (by simp) j⟩⟩
      (fun _ _ h => Stat.keep K (b 4 (by simp)) (fun i hi => b i (by have hi : i ∈ ([96, 97] : List Nat) := hi; idx)) h)
      (fun _ hx => hx) fun x hx => (c.hist _ x hx).2.2
  exact {
    term := fun t tt ht => by
      obtain ⟨h1, h2⟩ := h.term t tt ht
      exact ⟨h1, h2.same rfl fun c hc => a c (by simp at hc ⊢; tauto)⟩
    sorts := h.sorts
    kept := fun i => by
      rw [a .gk (by simp), a .gt (by simp), a .gv (by simp), s]; exact ⟨(h.kept i).1, old (h.kept i).2⟩
    blank := (a .m4 (by simp) 1).trans h.blank
    types := fun v iv h0 => by
      have iv' : Is m v := ⟨iv.1, by have := iv.2; rwa [R.nv, b 0 (by simp)] at this⟩
      rw [a .m4 (by simp)] at h0 ⊢
      obtain ⟨x, y⟩ := h.types v iv' h0
      exact ⟨K.is x, y.fwd K c.vals iv' x⟩ }

theorem levels_reads : Reads (Levels.tabs nm pn B) ([Col.li, .lx, .lk, .lr, .ln, .la, .lp, .lq, .lm, .lh, .lc, .lo, .ov, .ip, .il, .lj, .ik, .dw, .rl])
    (4 :: List.range' 32 16) := fun {m m' G} _ _ a b (h : Levels.Holds nm pn m G) => by
  have ik := a .ik (by simp)
  refine h.of_eq (fun c i hc => a c (by revert hc; cases c <;> decide) i) (fun i h1 h2 => b i (by idx))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ fun I hI hk => ?_
  rw [ik, show epoch m' = epoch m from b 4 (by simp)] at hk
  rw [ik]; exact h.key I hI hk

theorem eq_lasts {m m' : Mem} {G G' : Ghost} (c : Core m G B) (K : Grow m G m' G') (a : ∀ c ∈ eqCols, ∀ i, rd m' c i = rd m c i)
    (b : ∀ i ∈ 2 :: 4 :: List.range' 64 6, rd m' .gl i = rd m .gl i) (h : EqOk m G B) : EqOk m' G' B := by
  have g := b 64 (by decide)
  exact ⟨by rw [g]; exact Nat.le_trans h.old (Nat.le_of_eq (b 2 (by decide)).symm), fun h1 =>
    (h.live (by rw [← g, h1]; exact b 4 (by decide))).fwd K c.vals ⟨a, fun i h1 h2 => b i (.tail _ (.tail _ (List.mem_range'_1.mpr ⟨h1, h2⟩)))⟩⟩

theorem eq_reads : Reads (eqTabs B) eqCols (2 :: 4 :: List.range' 64 6) := fun c K a b => eq_lasts c K a b

theorem reds_lasts {m m' : Mem} {G G' : Ghost} (c : Core m G B) (K : Grow m G m' G') (hn : G'.name = G.name)
    (a : ∀ c ∈ ([.rr, .ru, .ci, .ck, .cp, .m2, .m3] : List Col), ∀ i, rd m' c i = rd m c i) (b : rd m' .gl 0 = rd m .gl 0)
    (h : RedRows m G B) : RedRows m' G' B := by
  refine SameRows.rows ⟨funext₂ fun x i => ?_, funext₂ fun x i => a .ru (by simp) _, hn, K.ghost.term⟩
    (fun c hc => a c (by simp at hc ⊢; tauto)) h fun v h1 hv d hd h0 => ?_
  · rw [rr, rr, a .rr (by simp), a .ci (by simp)]
  · have hv' : Is m v := ⟨hv.1, by have := hv.2; rwa [R.nv, b] at this⟩
    rw [a d (by rcases hd with rfl | rfl <;> simp)] at h0 ⊢
    exact (h.forms v h1 hv' d hd h0).fwd K c.vals fun _ _ h => h.back K c.vals hv'

theorem reds_reads : Reads (reds B) ([.rr, .ru, .ci, .ck, .cp, .m2, .m3]) ([0]) := fun c K a b => reds_lasts c K rfl a (b 0 (by simp))

theorem native_lasts {m m' : Mem} {G G' : Ghost} (K : Grow m G m' G') (hn : G'.name = G.name)
    (a : ∀ i, rd m' .na i = rd m .na i) (b : ∀ i ∈ ([60, 61, 62, 63] : List Nat), rd m' .gl i = rd m .gl i) (h : Native B m G) :
    Native B m' G' := by
  refine ⟨fun x c o hc ha hl => h.op x c o (hn ▸ hc) (by rwa [a] at ha) hl, fun i hi h0 => ?_⟩
  rw [b _ (by idx)] at h0 ⊢
  exact (h.names i hi h0).imp_right K.ghost.con

theorem natives_reads : Reads (natives B) ([.na]) ([60, 61, 62, 63]) := fun _ K a b => native_lasts K rfl (a .na (by simp)) b

theorem lit_lasts {m m' : Mem} {G G' : Ghost} (K : Grow m G m' G') (a : ∀ i, rd m' .nb i = rd m .nb i)
    (b : ∀ i ∈ List.range' 70 10, rd m' .gl i = rd m .gl i) (h : LitTab B m G) : LitTab B m' G' := by
  have e := blob_congr a
  refine ⟨fun a n => ?_, fun a n => ?_, fun i hi hn => ?_⟩
  · rw [textTree, e]; exact K.ghost.leaf (h.str a n)
  · rw [e]; exact K.ghost.leaf (h.bytes a n)
  · rw [b _ (by idx)] at hn ⊢
    rw [b 79 (by decide)]
    obtain ⟨h1, h2, h3, h4⟩ := h.names i hi hn
    exact ⟨h1, h2, h3, K.ghost.con h4⟩

theorem lit_reads : Reads (litTab B) ([.nb]) (List.range' 70 10) := fun _ K a b => lit_lasts K (a .nb (by simp)) b

def litHead (k : Nat) : Name := [`Nat, `String, `ByteArray].getD k .anonymous

/-- What the rows say of the file: the types of literals (names in counters 16 to 18), the projection types in a
structure's row and the values of definitions. Bit 0 of its last cell: never a proposition. -/
structure TypeTab (Φ : Table) (m : Mem) (G : Ghost) : Prop where
  lit : ∀ k < 3, rd m .gl (16 + k) ≠ 0 → rd m .gl (16 + k) < 2 ^ 32 ∧ G.con (rd m .gl (16 + k)) 0 = some (litHead k, []) ∧
    LitRow Φ (·.kind = k) (litHead k)
  struct : ∀ a S, G.name a = some S → rd m .rr (rd m .ci a * 4) = 0 → rd m .rr (rd m .ci a * 4 + 1) ≠ 0 →
    ∃ k, G.name (rd m .rr (rd m .ci a * 4 + 1) - 1) = some k ∧ rd m .rr (rd m .ci a * 4 + 1) - 1 < 2 ^ 31 ∧
      StructRow Φ S k (rd m .rr (rd m .ci a * 4 + 2)) (rd m .rr (rd m .ci a * 4 + 3) % 2 = 1)
  defn : ∀ a c, G.name a = some c → rd m .ck (rd m .ci a) = 4 → rd m .cp (rd m .ci a) ≠ 0 →
    ∃ ps T v, Φ.decl c = some (.def ps T v) ∧ G.term (rd m .cp (rd m .ci a) - 1) = some v

theorem type_lasts {m m' : Mem} {G G' : Ghost} (hc : ∀ {a r x}, G.con a r = some x → G'.con a r = some x) (hn : G'.name = G.name) (ht : G'.term = G.term)
    (a : ∀ c ∈ ([.rr, .ci, .ck, .cp] : List Col), ∀ i, rd m' c i = rd m c i) (b : ∀ i ∈ List.range' 16 3, rd m' .gl i = rd m .gl i)
    (h : TypeTab Φ m G) : TypeTab Φ m' G' where
  lit k hk := by
    rw [b _ (by idx)]; exact fun h0 => (h.lit k hk h0).imp_right (.imp_left hc)
  struct := by simp only [hn, a .rr (by simp), a .ci (by simp)]; exact h.struct
  defn := by simp only [hn, ht, a .ck (by simp), a .cp (by simp), a .ci (by simp)]; exact h.defn

@[reducible] def types (B : Blocks Φ) : Tabs B where
  holds m G := TypeTab Φ m G
  keep _ _ K _ s q _ := type_lasts K.ghost.con s.1 K.ghost.term (fun c hc => q.1 c (by revert hc; cases c <;> decide)) fun i hi => q.2.1 i (by idx) (by idx)
  drop _ _ D := type_lasts (by rw [D.ghost]; exact id) (by rw [D.ghost]; rfl) (by rw [D.ghost]; rfl)
    (fun c hc => D.same c (by rintro rfl; simp at hc) (by rintro rfl; simp at hc)) fun i hi => D.gl i (by idx) (by idx) (by idx)

theorem types_reads : Reads (types B) ([.rr, .ci, .ck, .cp]) (List.range' 16 3) := fun _ K a b => type_lasts K.ghost.con rfl rfl a b

def NameTab (m : Mem) (G : Ghost) : Prop := ∀ a c, G.name a = some c ↔ a ≤ rd m .gl 144 ∧ c = nameOf m a

theorem nameOf_congr {m m' : Mem} (h : ∀ i, rd m' .nm i = rd m .nm i) (h' : ∀ i, rd m' .nb i = rd m .nb i) (i : Nat) :
    nameOf m' i = nameOf m i := by
  have t : ∀ a n, textOf m' a n = textOf m a n := fun a n => by simp only [textOf, bytesOf, h']
  induction i using Nat.strongRecOn with
  | _ i ih =>
    have e : ∀ j, (if j < i then nameOf m' j else Lean.Name.anonymous) = if j < i then nameOf m j else .anonymous :=
      fun j => by split <;> [exact ih _ ‹_›; rfl]
    rw [nameOf, nameOf]
    simp only [h, t, e]

structure Origin (C : Fixed Φ) where
  nm : Nat → Name
  M : Mem
  w : Nat → Tree
  f : File
  inj : Function.Injective nm
  list : ∀ i ≤ lastName M, nm i = nameOf M i
  stores : Stores M w f.decls
  passed : Passed f Φ
  found : GateW.Found (GateR.V M) (GateR.V M 119 0) (GateR.V M 119 1) (GateR.V M 119 2) (nameOf M)
  marked : GateW.Marked (GateR.V M) (GateR.V M 119 0) (GateR.V M 119 1) (nameOf M) f
  record : C.record = GateR.ownRecord M
  rank : C.rank = GateR.rowOf M
  proof : C.pf = f.proof

def cellCols : List Col := [.gc, .gd, .gr, .nm, .nb, .dw]
def cellGls : List Nat := [144, 145, 146]

def keptCols : List Col := .rl :: .ci :: cellCols
def keptGls : List Nat := 35 :: cellGls

structure FileTab (M : Mem) (m : Mem) (G : Ghost) : Prop where
  cells : ∀ c ∈ cellCols, ∀ i, rd m c i = rd M c i
  points : GateR.Points M (rd m .ci)
  counts : ∀ i ∈ cellGls, rd m .gl i = rd M .gl i
  name : ∀ a, G.name a = if a ≤ lastName M then some (nameOf M a) else none
  term : ∀ t, SharedTerm M t → G.term t = some (treeOf M t)
  levels : ∀ i, 0 < i → i < levelCount m → LevelWf m i
  list : ∀ p us, G.list p = some us → ∀ i ∈ items m p, i < levelCount m

variable {o : Origin C}

theorem file_lasts {M m m' : Mem} {G G' : Ghost} (hn : G'.name = G.name) (ht : G'.term = G.term) (hl : G'.list = G.list)
    (a : ∀ c ∈ keptCols, ∀ i, rd m' c i = rd m c i) (b : ∀ i ∈ keptGls, rd m' .gl i = rd m .gl i) (h : FileTab M m G) : FileTab M m' G' where
  cells c hc i := (a c (.tail _ (.tail _ hc)) i).trans (h.cells c hc i)
  points := (funext (a .ci (by decide)) : rd m' .ci = rd m .ci) ▸ h.points
  counts i hi := (b i (.tail _ hi)).trans (h.counts i hi)
  name := hn ▸ h.name
  term := ht ▸ h.term
  levels i h0 hi := by
    rw [levelCount, b 35 (by decide)] at hi
    simpa only [LevelWf, lastName, a .rl (by decide), b 144 (by decide)] using h.levels i h0 hi
  list p us e i hi := by
    rw [hl] at e
    rw [levelCount, b 35 (by decide)]
    exact h.list p us e i (by simpa only [items, a .dw (by decide)] using hi)

theorem FileTab.names {M m : Mem} {G : Ghost} (h : FileTab M m G) : NameTab m G := fun a c => by
  rw [h.name, h.counts 144 (by decide), nameOf_congr (h.cells .nm (by decide)) (h.cells .nb (by decide))]
  change (if a ≤ rd M .gl 144 then _ else _) = _ ↔ _
  by_cases ha : a ≤ rd M .gl 144 <;> simp [ha, eq_comm (a := c)]

@[reducible] def fileTab (o : Origin C) : Tabs C.B where
  holds m G := FileTab o.M m G
  keep _ _ K _ s q _ := file_lasts s.1 K.ghost.term s.2.2.2.1 (fun c hc => q.1 c (by revert hc; cases c <;> decide)) fun i hi =>
    q.2.1 i (by revert i; decide) (by revert i; decide)
  drop _ _ D := file_lasts (by rw [D.ghost]; rfl) (by rw [D.ghost]; rfl) (by rw [D.ghost]; rfl)
    (fun c hc => D.same c (by rintro rfl; simp [keptCols, cellCols] at hc) (by rintro rfl; simp [keptCols, cellCols] at hc)) fun i hi =>
      D.gl i (by revert i; decide) (by revert i; decide) (by revert i; decide)

theorem file_reads : Reads (fileTab o) keptCols keptGls := fun _ _ a b => file_lasts rfl rfl rfl a b

@[reducible] def naming (nm : Nat → Name) : Blk.Naming := ⟨namesAt nm, Params, fun o h => by simp only [Levels.names, h]⟩

def cmpReads : List Col := [.we, .xg, .xe, .dw, .nd, .cl, .ci]

theorem cmp_lasts {N : Blk.Naming} {m m' : Mem} {G G' : Ghost} (K : Grow m G m' G') (a : ∀ c ∈ cmpReads, ∀ i, rd m' c i = rd m c i)
    (b : ∀ i ∈ List.range' 160 16, rd m' .gl i = rd m .gl i) (h : Blk.CmpOk N m G Φ) : Blk.CmpOk N m' G' Φ :=
  h.still ⟨a .we (by decide), a .xg (by decide), a .xe (by decide), a .dw (by decide), a .nd (by decide), a .cl (by decide), a .ci (by decide),
    fun i h1 h2 => b i (by idx), K.ghost.term, K.ghost.inst⟩

theorem cmp_reads {N : Blk.Naming} : Reads (Blk.cmpTabs N B) cmpReads (List.range' 160 16) := fun _ K a b => cmp_lasts K a b

@[reducible] def others (o : Origin C) : Tabs C.B :=
  (eqTabs C.B).and ((reds C.B).and ((natives C.B).and ((litTab C.B).and ((types C.B).and ((fileTab o).and (Blk.cmpTabs (naming o.nm) C.B))))))

def otherCols : List Col := eqCols ++ cmpReads ++ keptCols ++ [.rr, .ru, .ci, .ck, .cp, .m2, .m3, .na, .nb, .nm]
def otherGls : List Nat := keptGls ++ 0 :: 2 :: 4 :: 144 :: (List.range' 16 3 ++ List.range' 60 20 ++ List.range' 160 16)

theorem pick {l L : List Col} (h : ∀ c ∈ L, c ∉ W) (s : ∀ c ∈ l, c ∈ L ∧ c ≠ .gl) : ∀ c ∈ l, c ∉ W ∧ c ≠ .gl :=
  fun c hc => ⟨h c (s c hc).1, (s c hc).2⟩

theorem pickGl {l L : List Nat} (h : ∀ i ∈ L, i ∉ U) (s : ∀ i ∈ l, i ∈ L ∧ i < 2 ^ 32) : ∀ i ∈ l, i < 2 ^ 32 ∧ i ∉ U :=
  fun i hi => ⟨(s i hi).2, h i (s i hi).1⟩

theorem others_endure (h : ∀ c ∈ otherCols, c ∉ W) (h' : ∀ i ∈ otherGls, i ∉ U) : Endures (others o) W U :=
  Endures.and (eq_reads.endures (pick h (by decide)) (pickGl h' (by decide))) <| Endures.and (reds_reads.endures (pick h (by decide)) (pickGl h' (by decide))) <|
  Endures.and (natives_reads.endures (pick h (by decide)) (pickGl h' (by decide))) <| Endures.and (lit_reads.endures (pick h (by decide)) (pickGl h' (by decide))) <|
  Endures.and (types_reads.endures (pick h (by decide)) (pickGl h' (by decide))) <| Endures.and (file_reads.endures (pick h (by decide)) (pickGl h' (by decide))) <|
  cmp_reads.endures (pick h (by decide)) (pickGl h' (by decide))

theorem others_bears : Bears C (others o) := fun c h e =>
  others_endure (W := [.cm]) (U := [8, 96, 97, 98, 99, 256]) (by decide) (by decide) c (@Edit.core _ _ _ _ _ (others o) e c).2
    (fun x hx h0 => e.col x h0 (by simpa using hx)) (fun i hi h0 => e.gl i hi (by idx) (by idx)) h

theorem others_bearsInfer : BearsInfer C.B (others o) := fun c K _ h a b =>
  others_endure (W := wrote) (U := [8, 9]) (by decide) (by decide) c K a (fun i hi h0 => b i (by idx) (by idx) hi) h

theorem others_free : (others o).Free := fun {m m' G G'} c _ K M q h => by
  have col : ∀ {l : List Col}, (∀ c ∈ l, c ∈ otherCols) → ∀ c ∈ l, ∀ i, rd m' c i = rd m c i := fun s x hx =>
    q.col x (by have := s x hx; clear hx; revert x; decide) (by rintro rfl; exact absurd (s _ hx) (by decide))
  have gl : ∀ {l : List Nat}, (∀ i ∈ l, i ∈ otherGls) → ∀ i ∈ l, rd m' .gl i = rd m .gl i := fun s i hi => by
    have := s i hi
    have := (by decide : ∀ i ∈ otherGls, i < 2 ^ 32 ∧ (i < 32 ∨ 35 ≤ i)) i this
    exact q.gl i this.1 this.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨eq_lasts c K (col (by decide)) (gl (by decide)) h1,
    reds_lasts c K M.name (col (by decide)) (gl (l := [0]) (by decide) 0 (by simp)) h2,
    native_lasts K M.name (col (l := [.na]) (by decide) .na (by simp)) (gl (by decide)) h3,
    lit_lasts K (col (l := [.nb]) (by decide) .nb (by simp)) (gl (by decide)) h4,
    type_lasts K.ghost.con M.name K.ghost.term (col (by decide)) (gl (by decide)) h5,
    file_lasts M.name K.ghost.term M.list (col (by decide)) (gl (by decide)) h6, cmp_lasts K (col (by decide)) (gl (by decide)) h7⟩

@[reducible] def full (o : Origin C) (pn : Nat → Name) : Tabs C.B := (marks C).and (allRecs C (others o) o.nm pn)

def fixedCols : List Col := keptCols ++ .cm :: .oa :: .ob :: recCols ++ [.nd, .lt, .wt, .jt, .jw, .gk, .gt, .gv, .m4, .li, .lx, .lk, .lr, .ln, .la, .lp,
  .lq, .lm, .lh, .lc, .lo, .ov, .ip, .il, .lj, .ik, .dw, .rl, .na, .nb, .nm, .rr, .ci, .ck, .cp]
def fixedGls : List Nat := keptGls ++ [0, 2, 4, 8, 35, 36, 37, 98, 99, 100, 101, 102, 145, 96, 97, 144] ++ List.range' 32 16 ++ List.range' 60 4 ++ List.range' 70 10 ++
  List.range' 16 3

theorem full_put {m m' G} (h1 : ∀ c ∈ fixedCols, c ∉ W) (h2 : ∀ i ∈ fixedGls, i ∉ U) (c : Core m G C.B) (K : Grow m G m' G)
    (a : ∀ c, c ∉ W → c ≠ .gl → ∀ i, rd m' c i = rd m c i) (b : ∀ i < 2 ^ 32, i ∉ U → rd m' .gl i = rd m .gl i)
    (h : (full o pn).holds m G) (e1 : EqOk m' G C.B) (e2 : RedRows m' G C.B) (e3 : Blk.CmpOk (naming o.nm) m' G Φ) : (full o pn).holds m' G := by
  obtain ⟨g1, g2, g3, g4, -, -, g5, g6, g7, g8, -⟩ := h
  exact ⟨marks_reads.endures (pick h1 (by decide)) (pickGl h2 (by decide)) c K a b g1, recs_reads.endures (pick h1 (by decide)) (pickGl h2 (by decide)) c K a b g2,
    rows_reads.endures (pick h1 (by decide)) (pickGl h2 (by decide)) c K a b g3, levels_reads.endures (pick h1 (by decide)) (pickGl h2 (by decide)) c K a b g4, e1, e2,
    natives_reads.endures (pick h1 (by decide)) (pickGl h2 (by decide)) c K a b g5, lit_reads.endures (pick h1 (by decide)) (pickGl h2 (by decide)) c K a b g6,
    types_reads.endures (pick h1 (by decide)) (pickGl h2 (by decide)) c K a b g7, file_reads.endures (pick h1 (by decide)) (pickGl h2 (by decide)) c K a b g8, e3⟩

theorem host_eq : @Host Φ C.B (full o pn) := by
  refine @Host.mk Φ C.B (full o pn) (fun h => h.2.2.2.2.1) (fun {m m' G} c h a b e => ?_) (fun {m G t q A b} h ht => ?_)
    fun h ht => (h.2.2.2.1 : Levels.Holds o.nm pn _ _).sort_zero ht
  · have K : Grow m G m' G := Wrote.grow ⟨a, b⟩
    have a' : ∀ c, c ∉ eqCols → c ≠ .gl → ∀ i, rd m' c i = rd m c i := fun x h1 h2 => a x (by simp [h1, h2])
    have b' : ∀ i < 2 ^ 32, i ∉ List.range' 64 6 → rd m' .gl i = rd m .gl i := fun i h1 h2 => b i h1 (by idx)
    exact full_put (by decide) (by decide) c K a' b' h e (reds_reads.endures (by decide) (by decide) c K a' b' h.2.2.2.2.2.1)
      (cmp_reads.endures (by decide) (by decide) c K a' b' h.2.2.2.2.2.2.2.2.2.2)
  · have := (h.2.1 : Recs o.nm C m G).binder t A b
    unfold binder at ht
    split at ht
    · exact this (.inl ht)
    · exact this (.inr ht)

theorem forms_full : @Forms Φ C.B (full o pn) := by
  refine @Forms.mk Φ C.B (full o pn) (fun h => h.2.2.2.2.2.1) fun {m G d v r} hd c o h => ?_
  have q : ∀ c, c ≠ d → ∀ i, rd (wr m d v r) c i = rd m c i := fun c h i => rd_wr_col h ..
  have g : Col.gl ≠ d := by rcases hd with rfl | rfl <;> decide
  have K : Grow m G (wr m d v r) G := by
    refine ⟨.refl G, Nat.le_of_eq (q _ g 0).symm, Nat.le_of_eq (q _ g 1).symm, fun _ c hc => q c ?_ _, fun _ => q _ ?_ _, fun c hc => q c ?_,
      fun _ => q _ ?_ _⟩
    all_goals rcases hd with rfl | rfl <;> first | decide | (rintro rfl; simp at hc)
  have a : ∀ c, c ∉ [Col.m2, .m3] → c ≠ .gl → ∀ i, rd (wr m d v r) c i = rd m c i := fun c hc _ => q c (by
    rintro rfl; exact hc (by rcases hd with rfl | rfl <;> decide))
  have b : ∀ i < 2 ^ 32, i ∉ ([] : List Nat) → rd (wr m d v r) .gl i = rd m .gl i := fun i _ _ => q .gl g i
  exact full_put (by decide) (by decide) c K a b h (eq_reads.endures (by decide) (by decide) c K a b h.2.2.2.2.1)
    ((@forms_reds Φ C.B).put hd c o h.2.2.2.2.2.1) (cmp_reads.endures (by decide) (by decide) c K a b h.2.2.2.2.2.2.2.2.2.2)

theorem cmp_full : @Blk.CmpHost Φ (naming o.nm) C.B (full o pn) := by
  have S : ∀ {m G}, (full o pn).holds m G → Stated o.nm C m G := fun {m G} h => (h.2.1 : Recs o.nm C m G).toStated
  exact @Blk.CmpHost.mk Φ (naming o.nm) C.B (full o pn) (fun h => h.2.2.2.2.2.2.2.2.2.2)
    (fun {m m' G} c h w e => by
      have K : Grow m G m' G := w.grow
      have a : ∀ c, c ∉ Blk.cmpCols → c ≠ .gl → ∀ i, rd m' c i = rd m c i := fun x h1 h2 => w.1 x (by simp [h1, h2])
      have b : ∀ i < 2 ^ 32, i ∉ List.range' 160 16 → rd m' .gl i = rd m .gl i := fun i h1 h2 => w.2 i h1 (by idx)
      exact full_put (by decide) (by decide) c K a b h (eq_reads.endures (by decide) (by decide) c K a b h.2.2.2.2.1)
        (reds_reads.endures (by decide) (by decide) c K a b h.2.2.2.2.2.1) e)
    (fun h h1 h2 h3 => Option.isSome_iff_exists.mp ((S h).used _ h1 h2.1 h2.2 h3)) (fun h => (S h).binder _ _ _) (fun h => (S h).letE _ _ _ _)
    (fun {m G t t' l l'} h h1 h2 h3 => by
      let _ := seenStat C
      have R : Rows m G C.B := h.2.2.1
      have k : ∀ {t l}, G.term t = some (.sort l) → rd m .nd t / 2 ^ 58 = 49 := fun h => by
        have := (R.term _ _ h).2; cases this; assumption
      have e1 := ((S h).sort _ _ h1 (k h1)).2
      have e2 := ((S h).sort _ _ h2 (k h2)).2
      rw [h3] at e1
      injection e1.trans e2.symm)
    fun h h1 h2 h3 => (h.2.2.2.2.2.2.2.2.1 : TypeTab Φ _ _).defn _ _ h1 h2 h3

end Soulgem.R
