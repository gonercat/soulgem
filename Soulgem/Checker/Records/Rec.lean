module

public import Soulgem.Checker.Infer.Spec
public import Soulgem.Checker.Evaluate.Mods
public import Soulgem.Checker.Levels.Tabs

/-! A declaration has one row for each of its constants, in file order; the first one is its number and rank. -/

@[expose] public section

namespace Soulgem

variable {Φ : Table}

def Literal.kind : Literal → Nat
  | .nat _ => 0 | .str _ => 1 | .bytes _ => 2

namespace R

/-- Bound on the rows that a term may name (0 after a reset), the last epoch in which a name outside was seen, and the
record typed up to open pairs, with its epoch. -/
def limit (m : Mem) := rd m .gl 96 - epoch m * 2 ^ 32
abbrev soiled (m : Mem) := rd m .gl 97
abbrev openRow (m : Mem) := rd m .gl 98
abbrev openAt (m : Mem) := rd m .gl 99

theorem limit_eq {m m' : Mem} (h : rd m' .gl 96 = rd m .gl 96) (e : epoch m' = epoch m) : limit m' = limit m := by
  rw [limit, limit, h, e]

theorem epochRow_eval {m : Mem} {r : Nat} (he : epoch m < 2 ^ 32) (hr : r < 2 ^ 32) :
    (rd m .gl 4 * 2 ^ 32 % 2 ^ 64 + r) % 2 ^ 64 = epoch m * 2 ^ 32 + r := by
  have : rd m .gl 4 = epoch m := rfl
  omega

theorem row_lt {m : Mem} {r : Nat} (he : epoch m < 2 ^ 32) (hr : r < 2 ^ 32) :
    (rd m .gl 4 * 2 ^ 32 % 2 ^ 64 + r) % 2 ^ 64 < rd m .gl 96 ↔ r < limit m := by
  rw [epochRow_eval he hr, limit]; omega

theorem lt_row {m : Mem} {r : Nat} (he : epoch m < 2 ^ 32) (hr : r < 2 ^ 32) :
    rd m .gl 96 < (rd m .gl 4 * 2 ^ 32 % 2 ^ 64 + r) % 2 ^ 64 ↔ limit m < r ∨ rd m .gl 96 < epoch m * 2 ^ 32 := by
  rw [epochRow_eval he hr, limit]; omega

abbrev rowsEnd (m : Mem) := rd m .gl 145

/-- The largest row that literals of kind `k` need; bit 31 if one of these is outside. -/
abbrev litRow (m : Mem) (k : Nat) := rd m .gl (100 + k)

abbrev namesAt := Levels.names

theorem NodeOk.proj_of {m : Mem} {G : Ghost} {t : Nat} {tt : Tree} (N : NodeOk m G t tt) (h : rd m .nd t / 2 ^ 58 = 52) :
    ∃ S i e, tt = .proj S i e ∧ G.name (pcell m t 0) = some S ∧ G.term (pcell m t 2) = some e := by
  cases N with
  | proj _ h1 _ h2 => exact ⟨_, _, _, rfl, h1, h2⟩
  | _ => omega

theorem NodeOk.lit_of {m : Mem} {G : Ghost} {t k : Nat} {tt : Tree} (N : NodeOk m G t tt) (h : rd m .nd t / 2 ^ 58 = 53 + k)
    (hk : k < 3) : ∃ l : Literal, tt = .lit l ∧ l.kind = k := by
  cases N with
  | nat | str | bytes => exact ⟨_, rfl, by simp only [Literal.kind]; omega⟩
  | _ => omega

def rowName (m : Mem) (r : Nat) : Nat := rd m .gc ((r * 2 ^ 4 % 2 ^ 64 + 2 ^ 64 - 16) % 2 ^ 64)

section
variable (nm : Nat → Name) (C : Fixed Φ) (m : Mem) (G : Ghost)

def HeadIs (r : Nat) (ps : List Name) (A : Tree) : Prop := namesAt nm m (rd m .cl r) = ps ∧ G.term (rd m .ct r) = some A

/-- A value is a term id plus 1; 0 stands for one that this run does not have. -/
def RowIs (r : Nat) (c : Name) : Prop := match Φ.decl c with
  | some (.axiom ps A) => (rd m .ck r = 3 ∧ IsStandard Φ c ∨ rd m .ck r = 7 ∧ ¬ IsStandard Φ c) ∧
      HeadIs nm m G r ps A ∧ C.pf c = none
  | some (.def ps A v) => rd m .ck r = 4 ∧ HeadIs nm m G r ps A ∧ C.pf c = none ∧
      (rd m .cp r ≠ 0 → G.term (rd m .cp r - 1) = some v)
  | some (.thm ps A) => rd m .ck r = 1 ∧ HeadIs nm m G r ps A ∧
      (rd m .cp r ≠ 0 → ∃ p, C.pf c = some p ∧ G.term (rd m .cp r - 1) = some p)
  | some (.opaque ps A) => rd m .ck r = 5 ∧ HeadIs nm m G r ps A ∧
      (rd m .cp r ≠ 0 → ∃ p, C.pf c = some p ∧ G.term (rd m .cp r - 1) = some p)
  | some (.block _) => rd m .ck r = 2
  | some .quot => rd m .ck r = 6 ∧ C.pf c = none ∧ G.name (rd m .cp r) = some `Eq
  | none => False

structure Stated : Prop where
  home : ∀ a c, G.name a = some c → rd m .ci a ≠ 0 → Φ.home c ∈ Φ.safe ∧ C.rank (Φ.home c) ≤ rd m .ci a ∧
    (C.out (Φ.home c) = true ↔ rd m .co (rd m .ci a) ≠ 0)
  type : ∀ a c, G.name a = some c → rd m .ci a ≠ 0 → ∃ A,
    Φ.typeOf c = some (namesAt nm m (rd m .cl (rd m .ci a)), A) ∧ G.term (rd m .ct (rd m .ci a)) = some A
  known : ∀ r ≤ rowsEnd m, rd m .ck r ≠ 0 → rd m .ck r ≠ 8 → (C.record (r % 2 ^ 32)).isSome
  row : ∀ r c, C.record r = some c → r < 2 ^ 32 ∧ C.rank c = r ∧ (C.out c = true ↔ rd m .co r ≠ 0) ∧
    (rd m .ci (rowName m r) = r → RowIs nm C m G r c)
  quot : ∀ q, Φ.decl q = some .quot → C.Ok q none
  atoms : ∀ t tt, G.term t = some tt → tt.atoms = ∅
  uses : ∀ t tt, G.term t = some tt → tt.Uses C.use C.sort
  /-- Counter 36 ends the kept nodes and counter 37 those from `2 ^ 30` on; nothing is known beyond. -/
  used : ∀ t < 2 ^ 31, (t < 2 ^ 30 → t < rd m .gl 36) → (2 ^ 30 ≤ t → t < rd m .gl 37) →
    rd m .nd t ≠ 0 → (G.term t).isSome
  sort : ∀ t tt, G.term t = some tt → rd m .nd t / 2 ^ 58 = 49 → idxOf (rd m .nd t) < Levels.nfile m ∧
    tt = .sort ((Levels.flev m (idxOf (rd m .nd t))).raw nm)
  binder : ∀ t A b, G.term t = some (.lam A b) ∨ G.term t = some (.pi A b) → G.term (fnOf (rd m .nd t)) = some A
  letE : ∀ t A v b, G.term t = some (.letE A v b) → G.term (part m t 0) = some A
  lits : ∀ l : Literal, litRow m l.kind % 2 ^ 31 ≠ 0 → ∀ a ∈ (Φ.expand l).names, Φ.home a ∈ Φ.safe ∧
    C.rank (Φ.home a) < litRow m l.kind % 2 ^ 31 ∧ (C.out (Φ.home a) = true → 2 ^ 31 ≤ litRow m l.kind)
  litTyped : ∀ l : Literal, litRow m l.kind % 2 ^ 31 ≠ 0 → LitTyped C.B l

structure Recs : Prop extends Stated nm C m G where
  stamp : openAt m ≤ ser m
  opened : ∀ c, C.record (openRow m) = some c → openAt m = epoch m → Owed m G C.B →
    Mark Φ C.Ok C.rank C.out c (C.pf c)

def Seen (I : Nat) (t : Tree) : Prop := ∃ ps us, G.inst I = some (ps, us) ∧ t.levelsIn ps = true ∧ t.Uses C.use C.sort ∧
  (∀ l ∈ t.lits, LitTyped C.B l) ∧ ∀ a ∈ t.consts Φ, a ∈ Φ.safe ∧ C.rank a < limit m ∧ (C.out a = true → soiled m = epoch m)

end

theorem levelsIn_of_subst {l : RawLevel} (h : ∀ ps us, l.subst ps us = l) (ps : List Name) : l.levelsIn ps = true := by
  induction l with
  | zero => rfl
  | succ a ih => exact ih fun ps us => RawLevel.succ.inj (h ps us)
  | max a b h1 h2 | imax a b h1 h2 =>
    have e := fun ps us => h ps us
    simp only [RawLevel.subst, RawLevel.max.injEq, RawLevel.imax.injEq] at e
    simp only [RawLevel.levelsIn, h1 fun ps us => (e ps us).1, h2 fun ps us => (e ps us).2, Bool.and_self]
  | param u => have := h [u] [.zero]; simp [RawLevel.subst] at this

theorem levelsIn_of_plain {t : Tree} (h : ∀ ps us, t.instL ps us = t) (ps : List Name) : t.levelsIn ps = true := by
  induction t with
  | atom | bvar | lit => rfl
  | sort l => exact levelsIn_of_subst (fun ps us => Tree.sort.inj (h ps us)) ps
  | const c ls =>
    refine List.all_eq_true.mpr fun l hl => levelsIn_of_subst (fun ps us => ?_) ps
    have := (Tree.const.inj (h ps us)).2
    exact List.map_inj_left.mp (this.trans (List.map_id ls).symm) l hl
  | app f a h1 h2 =>
    simp only [Tree.levelsIn, h1 fun ps us => (Tree.app.inj (h ps us)).1, h2 fun ps us => (Tree.app.inj (h ps us)).2,
      Bool.and_self]
  | lam A b h1 h2 =>
    simp only [Tree.levelsIn, h1 fun ps us => (Tree.lam.inj (h ps us)).1, h2 fun ps us => (Tree.lam.inj (h ps us)).2,
      Bool.and_self]
  | pi A b h1 h2 =>
    simp only [Tree.levelsIn, h1 fun ps us => (Tree.pi.inj (h ps us)).1, h2 fun ps us => (Tree.pi.inj (h ps us)).2,
      Bool.and_self]
  | letE A v b h1 h2 h3 =>
    simp only [Tree.levelsIn, h1 fun ps us => (Tree.letE.inj (h ps us)).1, h2 fun ps us => (Tree.letE.inj (h ps us)).2.1,
      h3 fun ps us => (Tree.letE.inj (h ps us)).2.2, Bool.and_self]
  | proj S i e h1 => exact h1 fun ps us => (Tree.proj.inj (h ps us)).2.2

section
variable {C : Fixed Φ} {m m' : Mem} {G G' : Ghost} {I : Nat}

theorem Seen.parts {t : Tree} (a b : Tree) (h1 : Seen C m G I a) (h2 : Seen C m G I b)
    (hl : ∀ ps, t.levelsIn ps = (a.levelsIn ps && b.levelsIn ps)) (hc : t.consts Φ = a.consts Φ ∪ b.consts Φ)
    (hn : t.lits = a.lits ∪ b.lits) (hu : a.Uses C.use C.sort → b.Uses C.use C.sort → t.Uses C.use C.sort) : Seen C m G I t := by
  obtain ⟨ps, us, h3, h4, u1, n1, h5⟩ := h1
  obtain ⟨_, _, h6, h7, u2, n2, h8⟩ := h2
  cases h3.symm.trans h6
  exact ⟨ps, us, h3, by rw [hl, h4, h7]; rfl, hu u1 u2, fun x hx => (hn ▸ hx).elim (n1 x) (n2 x), fun x hx => (hc ▸ hx).elim (h5 x) (h8 x)⟩

theorem Seen.mono {t : Tree} (h : Seen C m G I t) (hi : ∀ {x}, G.inst I = some x → G'.inst I = some x)
    (h1 : limit m ≤ limit m') (h2 : soiled m = epoch m → soiled m' = epoch m') : Seen C m' G' I t := by
  obtain ⟨ps, us, h3, h4, u1, n1, h5⟩ := h
  exact ⟨ps, us, hi h3, h4, u1, n1, fun a ha => (h5 a ha).imp id fun ⟨h6, h7⟩ => ⟨Nat.lt_of_lt_of_le h6 h1, h2 ∘ h7⟩⟩

@[instance_reducible] def seenStat (C : Fixed Φ) : Stat C.B where
  gls := [96, 97]
  high := by decide
  seen := Seen C
  keep K e q h := h.mono K.ghost.inst (Nat.le_of_eq (limit_eq (q 96 (by decide)) e).symm) fun h =>
    (q 97 (by decide)).trans (h.trans e.symm)
  plain hp h hi := by
    obtain ⟨_, _, -, -, u1, n1, h5⟩ := h
    obtain ⟨⟨ps, us⟩, hx⟩ := Option.isSome_iff_exists.mp hi
    exact ⟨ps, us, hx, levelsIn_of_plain hp ps, u1, n1, h5⟩
  bvar i hi := by
    obtain ⟨⟨ps, us⟩, hx⟩ := Option.isSome_iff_exists.mp hi
    exact ⟨ps, us, hx, rfl, trivial, fun l hl => by simp [Tree.lits] at hl, fun a ha => by simp [Tree.consts] at ha⟩
  app h1 h2 := .parts _ _ h1 h2 (fun _ => rfl) rfl rfl .intro
  lam h1 h2 := .parts _ _ h1 h2 (fun _ => rfl) rfl rfl .intro
  pi h1 h2 := .parts _ _ h1 h2 (fun _ => rfl) rfl rfl .intro
  letE {_ _ _ A v b} h1 h2 h3 := .parts (.app A v) b (.parts _ _ h1 h2 (fun _ => rfl) rfl rfl .intro) h3 (fun _ => rfl) rfl rfl
    fun h h' => ⟨h.1, h.2, h'⟩

theorem Seen.fits {t : Tree} {ps us} {c : Name} (h : Seen C m G I t) (hc : limit m = C.rank c) (hp : Params ps us)
    (hi : G.inst I = some (ps, us)) : FitsFact (C.At c) ps us t := by
  obtain ⟨_, _, h2, -, u1, n1, h5⟩ := h
  cases h2.symm.trans hi
  exact C.fits c _ _ _ hp u1 n1 fun a ha => hc ▸ (h5 a ha).2.1

end

variable {nm : Nat → Name} {C : Fixed Φ} {m m' : Mem} {G G' : Ghost}

def recCols : List Col := [.ck, .cl, .ct, .cp, .co, .ci, .dw, .nd, .jt, .jw, .lt, .wt, .rl, .gc]

theorem Stated.same (h : Stated nm C m G) (ht : G'.term = G.term) (hn : G'.name = G.name)
    (hq : ∀ c ∈ recCols, ∀ i, rd m' c i = rd m c i) (hf : ∀ i ∈ [35, 36, 37, 145], rd m' .gl i = rd m .gl i)
    (hg : ∀ k < 3, litRow m' k = litRow m k) : Stated nm C m' G' := by
  have ck := hq .ck (by decide); have cl := hq .cl (by decide); have ct := hq .ct (by decide)
  have cp := hq .cp (by decide); have co := hq .co (by decide); have ci := hq .ci (by decide)
  have dw := hq .dw (by decide); have nd := hq .nd (by decide)
  have nms : ∀ o, namesAt nm m' o = namesAt nm m o := fun o => by simp only [Levels.names, dw]
  have pa : ∀ t i, part m' t i = part m t i := fun t i => by
    unfold part; rw [nd]; split
    · exact hq .lt (by decide) _
    · exact hq .wt (by decide) _
  have lk : ∀ l : Literal, l.kind < 3 := fun l => by cases l <;> simp [Literal.kind]
  exact {
    home := by rw [hn]; simp only [ci, co]; exact h.home
    type := by rw [hn, ht]; simp only [ci, cl, ct, nms]; exact h.type
    known := by simp only [ck, rowsEnd, hf 145 (by decide)]; exact h.known
    row := fun r c hr => by
      obtain ⟨h0, h1, h2, h3⟩ := h.row r c hr
      refine ⟨h0, h1, by rw [co]; exact h2, ?_⟩
      unfold RowIs HeadIs at h3 ⊢
      simp only [rowName, ci, hq .gc (by decide)] at h3 ⊢
      simp only [ck, cl, ct, cp, nms, ht, hn]; exact h3
    quot := h.quot
    atoms := by rw [ht]; exact h.atoms
    uses := by rw [ht]; exact h.uses
    used := by rw [ht, hf 36 (by decide), hf 37 (by decide)]; simp only [nd]; exact h.used
    sort := by
      rw [ht, Levels.nfile, hf 35 (by decide)]; simp only [nd, show ∀ i, Levels.flev m' i = Levels.flev m i from fun i =>
        Levels.tr_congr fun j _ => hq .rl (by decide) j]
      exact h.sort
    binder := by rw [ht]; simp only [nd]; exact h.binder
    letE := by rw [ht]; simp only [pa]; exact h.letE
    lits := fun l => by rw [hg _ (lk l)]; exact h.lits l
    litTyped := fun l => by rw [hg _ (lk l)]; exact h.litTyped l }

theorem Core.epoch_le {B : Judge Φ} (h : Core m G B) : 0 < R.epoch m ∧ R.epoch m ≤ R.ser m := by
  obtain ⟨E, h1⟩ := h.epoch
  exact (h.hist _ _ h1).imp id And.left

theorem Recs.fwd (h : Recs nm C m G) (c : Core m G C.B) (K : Grow m G m' G') (hn : G'.name = G.name)
    (e : epoch m' = epoch m) (hs : ser m ≤ ser m') (p : Pairs m m') (hq : ∀ c ∈ recCols, ∀ i, rd m' c i = rd m c i)
    (hf : ∀ i ∈ [35, 36, 37, 145], rd m' .gl i = rd m .gl i)
    (hg : ∀ i, 98 ≤ i → i < 103 → rd m' .gl i = rd m .gl i) : Recs nm C m' G' where
  toStated := h.toStated.same K.ghost.term hn hq hf fun k hk => hg _ (by omega) (by omega)
  stamp := by rw [openAt, hg 99 (by decide) (by decide)]; exact Nat.le_trans h.stamp hs
  opened x := by
    rw [openRow, openAt, hg 98 (by decide) (by decide), hg 99 (by decide) (by decide), e]
    exact fun h1 h2 o => h.opened x h1 h2 (@Owed.back _ _ _ (seenStat C) _ _ _ _ K c.vals p o)

@[instance_reducible] def recs (nm : Nat → Name) (C : Fixed Φ) : Tabs C.B where
  holds := Recs nm C
  keep c _ K e s q l h := h.fwd c K s.1 e l.1 q.pairs (fun c hc => q.1 c (by revert hc; cases c <;> decide))
    (fun i hi => q.2.1 i (by revert i; decide) (by revert i; decide)) fun i h1 h2 => q.2.1 i (by omega) (by omega)
  drop {m m' G G'} c c' D h := by
    have q : ∀ c ∈ recCols, ∀ i, rd m' c i = rd m c i :=
      fun c hc => D.same c (by rintro rfl; revert hc; decide) (by rintro rfl; revert hc; decide)
    have g : ∀ i, 98 ≤ i → i < 103 → rd m' .gl i = rd m .gl i := fun i h1 h2 => D.gl i (by omega) (by omega) (by omega)
    have h1 : rd m .gl 99 ≤ rd m .gl 2 := h.stamp
    have h2 : rd m .gl 2 < rd m' .gl 2 := D.next
    refine ⟨h.toStated.same (by rw [D.ghost]; rfl) (by rw [D.ghost]; rfl) q (fun i hi => D.gl i (by revert i; decide) (by revert i; decide) (by revert i; decide)) fun k hk => g _ (by omega) (by omega), ?_, ?_⟩
    · rw [openAt, g 99 (by decide) (by decide)]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt h1 h2)
    · intro x _ h3
      rw [openAt, g 99 (by decide) (by decide), D.start] at h3
      exact absurd h3 (Nat.ne_of_lt (Nat.lt_of_le_of_lt h1 h2))

theorem recs_put (h : Recs nm C m G) (c : Core m G C.B) (p : Pairs m m') (K : Grow m G m' G)
    (hq : ∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i)
    (hg : ∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) : Recs nm C m' G :=
  h.fwd c K rfl (hg 4 (by decide) (by decide) (by decide)) (Nat.le_of_eq (hg 2 (by decide) (by decide) (by decide)).symm) p
    (fun c hc => hq c (by revert hc; cases c <;> decide) (by rintro rfl; revert hc; decide))
    (fun i hi => hg i (by revert i; decide) (by revert i; decide) (by revert i; decide)) fun i h1 h2 => hg i (by omega) (by omega) (by omega)

structure Edit (B : Judge Φ) (m : Mem) (G : Ghost) (m' : Mem) : Prop where
  col : ∀ c, c ≠ .gl → c ≠ .cm → ∀ i, rd m' c i = rd m c i
  gl : ∀ i < 2 ^ 32, i ≠ 8 → i < 96 ∨ 100 ≤ i → rd m' .gl i = rd m .gl i
  owed : rd m' .gl 8 = rd m .gl 8 ∨ rd m' .gl 8 = 0 ∧ Owed m G B
  limit : limit m ≤ limit m'
  soiled : soiled m = epoch m → soiled m' = epoch m'

variable {B : Judge Φ} [B.Lawful]

theorem Edit.core [Tabs B] (e : Edit B m G m') (h : Core m G B) : Core m' G B ∧ Grow m G m' G :=
  h.still (fun c hc h1 => e.col c h1 (by rintro rfl; revert hc; decide)) fun i hi => e.gl i (by omega) (by omega) (by omega)

theorem Edit.back [Tabs B] [Stat B] (e : Edit B m G m') (h : Core m G B) (o : Owed m' G B) : Owed m G B := by
  refine e.owed.elim (fun e8 => ?_) And.right
  exact o.back (e.core h).2 h.vals ⟨Nat.le_of_eq e8.symm, fun j _ =>
    ⟨e.col .oa (by decide) (by decide) j, e.col .ob (by decide) (by decide) j⟩⟩

structure RecHost (nm : Nat → Name) (C : Fixed Φ) [Tabs C.B] : Prop where
  get : ∀ {m G}, Tabs.holds C.B m G → Recs nm C m G
  zero : ∀ {m G b t}, Tabs.holds C.B m G → G.leaf 1 0 b = some t → t = .sort .zero
  put : ∀ {m G m'}, Core m G C.B → Tabs.holds C.B m G → Edit C.B m G m' → Recs nm C m' G →
    (∀ r c, C.record r = some c → rd m' .cm r ≠ 0 → rd m .cm r ≠ 0 ∨ Mark Φ C.Ok C.rank C.out c (C.pf c)) →
    Tabs.holds C.B m' G

theorem RecHost.step [Tabs C.B] (H : RecHost nm C) (h : Inv m G C.B) (e : Edit C.B m G m') (r : Recs nm C m' G)
    (hm : ∀ r c, C.record r = some c → rd m' .cm r ≠ 0 → rd m .cm r ≠ 0 ∨ Mark Φ C.Ok C.rank C.out c (C.pf c)) (F : Nat) :
    Step m G C.B m' G F := by
  exact h.of_seen (fun c hc => e.col c (by revert c; decide) (by revert c; decide)) (fun i hi => e.gl i (by omega) (by omega) (by omega))
    (H.put h.toCore h.tabs e r hm) F

end R

end Soulgem
