module

public import Soulgem.Checker.Infer.App
public import Soulgem.Judge.Worlds
public import Soulgem.Checker.Evaluate.Spec

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

open Judge.Lawful

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

def Named.base (W : Named B) : Named B where
  toWorld := W.toWorld.base
  nm := fun _ => none

section
variable {W : Named B} {m : Mem} {G : Ghost} {s t T : Tree} {v r : Nat}

theorem base_fill (h : Fill m G W.base v t) (ht : t.atoms = ∅) : Fill m G W v t := by
  have sub : ∀ {s t : Tree}, s.atoms ⊆ t.atoms → t.atoms = ∅ → s.atoms = ∅ := fun h e => Set.eq_empty_of_forall_notMem fun x hx => by have := h hx; rw [e] at this; exact this
  induction h with
  | blank h1 h2 h3 => exact .blank h1 (World.base_isProof ht h2) h3
  | leaf h1 h2 h3 h4 => exact .leaf h1 h2 h3 h4
  | var _ h => cases h
  | @clo v t ps us ρ h1 h2 h3 h4 _ ih =>
    exact .clo ρ h1 h2 h3 h4 fun i hi => ih i hi (sub (Tree.close_sub (t.instL ps us) 0 i (by simpa [Tree.reads_instL] using hi)) ht)
  | capp as h1 h2 h3 _ ih =>
    exact .capp as h1 h2 h3 fun j hj => ih j hj (sub (fun _ hx => Tree.mem_apps _ _ (.inr ⟨_, List.getElem_mem hj, hx⟩)) ht)
  | happ as h1 _ h3 _ ih1 ih2 =>
    exact .happ as h1 (ih1 (sub (fun _ hx => Tree.mem_apps _ _ (.inl hx)) ht)) h3 fun j hj =>
      ih2 j hj (sub (fun _ hx => Tree.mem_apps _ _ (.inr ⟨_, List.getElem_mem hj, hx⟩)) ht)
  | proj h1 h2 _ ih => exact .proj h1 h2 (ih ht)

theorem base_same (hs : s.atoms = ∅) (ht : t.atoms = ∅) (h : W.base.SameTy s t) : W.SameTy s t := by
  obtain ⟨T, h1, h2⟩ := h
  have h1 := base_has (w := W.toWorld) h1; have h2 := base_has (w := W.toWorld) h2
  exact ⟨_, tm_base (w := W.toWorld) hs ▸ h1, tm_base (w := W.toWorld) ht ▸ h2⟩

theorem below_of_atoms {n : Nat} (h : t.atoms = ∅) : t.Below n := fun _ _ hk => by simp [h] at hk

theorem Jd.closed {n k I : Nat} {E τ E' τ' : Nat → Nat} {tt : Tree} (h : Jd m G B n E τ I tt (HasTy m G n r))
    (hr : ∀ i, ¬ tt.reads i) (ha : tt.atoms = ∅) :
    Jd m G B k E' τ' I tt (HasTy m G k r) := by
  intro o ps us hi W ρ he ft hs
  have a0 : ((tt.instL ps us).close ρ 0).atoms = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    rcases (Tree.atoms_close_iff _ 0 x).mp hx with h' | ⟨j, h1, -⟩
    · simp [Tree.atoms_instL _ _ _ ha] at h'
    · exact hr _ ((Tree.reads_instL _ _ _ _).mp h1)
  exact (h o ps us hi W.base ρ ⟨he.closed, fun i hi => absurd hi (hr i)⟩ ft.base (World.sat_base hs a0)).imp
    (fun ⟨T, h1, h2, _, h3⟩ => have a := World.base_atoms h2
      ⟨T, base_fill h1 a, World.base_sat h2, below_of_atoms a, World.base_hasType a0 a h3⟩)
    fun ⟨h1, f, h2, h3, _, h4⟩ => have a := World.base_atoms h3
      ⟨h1, f, base_fill h2 a, World.base_sat h3, below_of_atoms a, base_same a0 a h4⟩

end

class Stat (B : Judge Φ) where
  gls : List Nat
  high : ∀ i ∈ gls, 10 ≤ i ∧ i < 2 ^ 32
  seen : Mem → Ghost → Nat → Tree → Prop
  keep : ∀ {m m' G G' I t}, Grow m G m' G' → epoch m' = epoch m → (∀ i ∈ gls, rd m' .gl i = rd m .gl i) →
    seen m G I t → seen m' G' I t
  plain : ∀ {m G I I' t}, (∀ ps us, t.instL ps us = t) → seen m G I t → (G.inst I').isSome → seen m G I' t
  bvar : ∀ {m G I} i, (G.inst I).isSome → seen m G I (.bvar i)
  app : ∀ {m G I f a}, seen m G I f → seen m G I a → seen m G I (.app f a)
  lam : ∀ {m G I A b}, seen m G I A → seen m G I b → seen m G I (.lam A b)
  pi : ∀ {m G I A b}, seen m G I A → seen m G I b → seen m G I (.pi A b)
  letE : ∀ {m G I A v b}, seen m G I A → seen m G I v → seen m G I b → seen m G I (.letE A v b)

variable [Stat B]

section
variable (m : Mem) (G : Ghost)

def Got (B : Judge Φ) [Stat B] (n : Nat) (E τ : Nat → Nat) (I : Nat) (tt : Tree) (P : Nat → Named B → Tree → Prop) : Prop :=
  Stat.seen B m G I tt ∧ ∀ N ≤ n, Jd m G B N E τ I tt (P N)

def from_ (t : Nat) : Nat := if (rd m .mk t).testBit 30 then 0 else ctz (rd m .mk t)

def valsOf (E : Nat → Nat) (l i : Nat) : Nat := E (2 * (i - l) + 1)
def typesOf (E : Nat → Nat) (l i : Nat) : Nat := E (2 * (i - l))

def InRow (B : Judge Φ) (l : Nat) (E : Nat → Nat) (I : Nat) (tt : Tree) (P : Nat → Named B → Tree → Prop) : Prop :=
  ∀ n, l ≤ n → E (2 * (n - l)) = 0 → (∀ j < n - l, E (2 * j) ≠ 0) →
    (∀ i, tt.reads i → Is m (valsOf E l i) ∧ Is m (typesOf E l i)) ∧
      ∀ N ≤ n, Jd m G B N (valsOf E l) (typesOf E l) I tt (P N)

/-- What a row says of `r`: a term inferred has it as its type, a term with the mark `2 ^ 31` is checked against it. -/
def RowP (t r N : Nat) (W : Named B) (s : Tree) : Prop :=
  if t < 2 ^ 31 then HasTy m G N r W s else HasAll N (fun W T => Fill m G W r T) W s

def RowOk (B : Judge Φ) [Stat B] (t k r : Nat) : Prop := ∀ tt E I, G.term (t % 2 ^ 31) = some tt → G.hist k = some (E, I) → Is m r ∧
  Stat.seen B m G I tt ∧ if rd m .mk (t % 2 ^ 31) % 2 ^ 31 = 0 then (∀ i, ¬ tt.reads i) ∧ ∀ N,
    Jd m G B N (fun _ => 0) (fun _ => 0) I tt (RowP m G t r N)
  else InRow m G B (from_ m (t % 2 ^ 31)) E I tt (RowP m G t r)

variable {m G} in
theorem RowOk.of_none {B : Judge Φ} [Stat B] {t k r : Nat} (h : G.hist k = none) : RowOk m G B t k r :=
  fun _ _ _ _ h' => absurd (h.symm.trans h') nofun

/-- The cells of the node `v` from `c` on are the types and values of the variables that `tt` reads, at depth `n`. -/
structure CellsAt (v : Nat) (tt : Tree) (n : Nat) (E τ : Nat → Nat) (c : Nat) : Prop where
  size : cnt m v = c + 2 * varsBelow tt n
  depth : kind m (arg m v 0) = 14 ∧ rd m .va (arg m v 0) = n + 1
  vars : ∀ i, tt.reads i → arg m v (c + 2 * varsBelow tt i) = τ i ∧ arg m v (c + 2 * varsBelow tt i + 1) = E i

/-- What the node `v` keeps in `m4` is right in every context that has its cells. -/
def NodeOk14 (B : Judge Φ) [Stat B] (v r : Nat) : Prop := (G.inst (rd m .vb v)).isSome ∧ ∀ tt n E τ,
  G.term (rd m .va v) = some tt → (∀ i, tt.reads i → i < n) →
    (CellsAt m v tt n E τ 1 → Got m G B n E τ (rd m .vb v) tt fun N => HasTy m G N r) ∧
    (CellsAt m v tt n E τ 2 → Got m G B n E τ (rd m .vb v) tt fun N => HasAll N fun W T => Fill m G W (arg m v 1) T)

def M4Ok (B : Judge Φ) [Stat B] (v r : Nat) : Prop := TypeOfOk m G B v r ∧ (kind m v = 14 → NodeOk14 m G B v r)

inductive NodeX (t : Nat) : Tree → Prop
  | lam {A b} : rd m .nd t / 2 ^ 62 = 1 → G.term (fnOf (rd m .nd t)) = some A → NodeX t (.lam A b)
  | pi {A b} : rd m .nd t / 2 ^ 62 = 2 → G.term (fnOf (rd m .nd t)) = some A → NodeX t (.pi A b)
  | letE {A v b} : rd m .nd t / 2 ^ 58 = 51 → G.term (part m t 0) = some A → NodeX t (.letE A v b)
  | proj {S i e} : rd m .nd t / 2 ^ 58 = 52 →
      G.term (rd m (if t < 2 ^ 30 then .jt else .jw) (idxOf (rd m .nd t) * 3 + 2)) = some e → NodeX t (.proj S i e)
  | app {f a} : rd m .nd t < 2 ^ 62 → NodeX t (.app f a)
  | bvar {i} : rd m .nd t / 2 ^ 58 = 48 → NodeX t (.bvar i)
  | sort {l} : rd m .nd t / 2 ^ 58 = 49 → NodeX t (.sort l)
  | const {c us} : rd m .nd t / 2 ^ 58 = 50 → NodeX t (.const c us)
  | lit {l} : 52 < rd m .nd t / 2 ^ 58 → NodeX t (.lit l)

structure Rows (B : Judge Φ) [Stat B] : Prop where
  term : ∀ t tt, G.term t = some tt → tt.atoms = ∅ ∧ NodeX m G t tt
  sorts : ∀ a b t, G.leaf 1 a b = some t → ∃ l, t = .sort l
  kept : ∀ i, rd m .gt i ≤ ser m ∧ RowOk m G B (rd m .gk i) (rd m .gt i) (rd m .gv i)
  blank : rd m .m4 1 = 0
  types : ∀ v, Is m v → rd m .m4 v ≠ 0 → Is m (rd m .m4 v) ∧ M4Ok m G B v (rd m .m4 v)

end

variable {m m' m'' : Mem} {G G' G'' : Ghost} {W : Named B} {n I r a b : Nat} {E τ : Nat → Nat} {tt : Tree}
  {P P' : Named B → Tree → Prop}

theorem HasTy.fwd (K : Grow m G m' G') (V : Vals m G) (hr : Is m r) {W : Named B} {s} (h : HasTy m G n r W s) :
    HasTy m' G' n r W s := by
  refine h.imp (fun ⟨T, h1, h2⟩ => ⟨T, h1.fwd K V hr, h2⟩) fun ⟨h1, f, h2, h3⟩ => ⟨(K.kind hr).trans h1, f, ?_, h3⟩
  rw [K.va hr]
  refine h2.fwd K V ?_
  cases (V r hr).shape <;> first | assumption | omega

theorem TypeOfOk.fwd {v : Nat} (K : Grow m G m' G') (V : Vals m G) (iv : Is m v) (ir : Is m r) (h : TypeOfOk m G B v r) :
    TypeOfOk m' G' B v r := fun W n u f g b => (h W n u (f.back K V iv) g b).fwd K V ir

theorem PairOk.move (K : Grow m G m' G') (V : Vals m G) (ha : Is m a) (hb : Is m b) :
    PairOk m' G' B a b ↔ PairOk m G B a b := by
  have h11 : kind m a = 11 → Is m (rd m .va a) := fun h => by cases (V a ha).shape <;> first | assumption | omega
  constructor <;> intro h W n T' h1 h2 h3 h4
  · obtain ⟨p, q⟩ := h W n T' (h1.fwd K V hb) h2 h3 h4
    exact ⟨fun T h => p T (h.fwd K V ha), fun e f h => q ((K.kind ha).trans e) f (by rw [K.va ha]; exact h.fwd K V (h11 e))⟩
  · obtain ⟨p, q⟩ := h W n T' (h1.back K V hb) h2 h3 h4
    refine ⟨fun T h => p T (h.back K V ha), fun e f h => ?_⟩
    rw [K.kind ha] at e; rw [K.va ha] at h
    exact q e f (h.back K V (h11 e))

theorem PairOk.back (K : Grow m G m' G') (V : Vals m G) (ha : Is m a) (hb : Is m b) (h : PairOk m' G' B a b) :
    PairOk m G B a b := (PairOk.move K V ha hb).mp h

structure Pairs (m m' : Mem) : Prop where
  le : rd m .gl 8 ≤ rd m' .gl 8
  same : ∀ j < rd m .gl 8, rd m' .oa j = rd m .oa j ∧ rd m' .ob j = rd m .ob j

theorem Pairs.refl (m : Mem) : Pairs m m := ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩

theorem Pairs.trans (h : Pairs m m') (h' : Pairs m' m'') : Pairs m m'' :=
  ⟨Nat.le_trans h.le h'.le, fun j hj => ⟨(h'.same j (Nat.lt_of_lt_of_le hj h.le)).1.trans (h.same j hj).1,
    (h'.same j (Nat.lt_of_lt_of_le hj h.le)).2.trans (h.same j hj).2⟩⟩

theorem Owed.back (K : Grow m G m' G') (V : Vals m G) (p : Pairs m m') (h : Owed m' G' B) : Owed m G B :=
  fun j hj ha hb => by
    obtain ⟨e1, e2⟩ := p.same j hj
    have := h j (Nat.lt_of_lt_of_le hj p.le)
    rw [e1, e2] at this
    exact (this (K.is ha) (K.is hb)).back K V ha hb

theorem EntryOk.back {e t a} (K : Grow m G m' G') (V : Vals m G) (he : Is m e) (ht : Is m t)
    (h : EntryOk m' G' W n e t a) : EntryOk m G W n e t a := by
  obtain ⟨h1, h2, ⟨u, h3, h4⟩, T, h5, h6⟩ := h
  exact ⟨h1, h2, ⟨u, h3.back K V he, h4⟩, T, h5.back K V ht, h6⟩

theorem Jd.fwd (K : Grow m G m' G') (V : Vals m G) (p : Pairs m m') (hI : (G.inst I).isSome)
    (he : ∀ i, tt.reads i → Is m (E i) ∧ Is m (τ i)) (h : Jd m G B n E τ I tt P) (hP : ∀ W s, P W s → P' W s) :
    Jd m' G' B n E τ I tt P' := by
  intro o ps us hi W ρ e ft hs
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hI
  cases (K.ghost.inst hx).symm.trans hi
  exact hP _ _ (h (o.back K V p) _ _ hx W ρ ⟨e.closed, fun i hi =>
    (e.entry i hi).back K V (he i hi).1 (he i hi).2⟩ ft hs)

theorem SortV.fwd (K : Grow m G m' G') (hr : Is m r) {l} (h : SortV m G r l) : SortV m' G' r l :=
  ⟨(K.kind hr).trans h.1, by rw [K.va hr, K.vb hr]; exact K.ghost.leaf h.2⟩

theorem HasSort.fwd (K : Grow m G m' G') (hr : Is m r) {W : Named B} {s} (h : HasSort m G r W s) :
    HasSort m' G' r W s := by
  obtain ⟨l, h1, h2⟩ := h; exact ⟨l, h1.fwd K hr, h2⟩

theorem RowP.fwd {t : Nat} (K : Grow m G m' G') (V : Vals m G) (hr : Is m r) {W : Named B} {s} (h : RowP m G t r n W s) :
    RowP m' G' t r n W s := by
  unfold RowP at h ⊢
  split <;> rename_i hl
  · rw [ite_eq_left hl] at h; exact h.fwd K V hr
  · rw [ite_eq_right hl] at h; exact fun T a => h T (a.back K V hr)

theorem InRow.map {P P' : Nat → Named B → Tree → Prop} {l : Nat} (h : InRow m G B l E I tt P) (hi : ∀ v, Is m v → Is m' v)
    (hJ : ∀ N E τ, (∀ i, tt.reads i → Is m (E i) ∧ Is m (τ i)) → Jd m G B N E τ I tt (P N) → Jd m' G' B N E τ I tt (P' N)) :
    InRow m' G' B l E I tt P' := fun n a1 a2 a3 => by
  obtain ⟨h3, h4⟩ := h n a1 a2 a3
  exact ⟨fun i h => (h3 i h).imp (hi _) (hi _), fun N hN => hJ N _ _ h3 (h4 N hN)⟩

/-- Every judgement of the old state holds in the new one. -/
def Carries (B : Judge Φ) (m : Mem) (G : Ghost) (m' : Mem) (G' : Ghost) : Prop := ∀ {n I E τ tt} {P P' : Named B → Tree → Prop},
  (G.inst I).isSome → (∀ i, tt.reads i → Is m (E i) ∧ Is m (τ i)) → Jd m G B n E τ I tt P → (∀ W s, P W s → P' W s) → Jd m' G' B n E τ I tt P'

theorem RowOk.carry {t k} (K : Grow m G m' G') (V : Vals m G) (J : Carries B m G m' G')
    (hn : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G' I t) (hh : ∀ x, G'.hist k = some x → G.hist k = some x)
    (hi : ∀ x, G.hist k = some x → (G.inst x.2).isSome) (h : RowOk m G B t k r) : RowOk m' G' B t k r := by
  intro tt E I ht hk
  have hk := hh _ hk
  rw [K.ghost.term] at ht
  obtain ⟨h1, h0, h2⟩ := h tt E I ht hk
  refine ⟨K.is h1, hn _ _ h0, ?_⟩
  simp only [from_, K.fixed .mk (by simp)] at h2 ⊢
  split at h2
  · next h0 =>
    rw [ite_eq_left h0]
    exact ⟨h2.1, fun N => J (hi _ hk) (fun i hi => absurd hi (h2.1 i)) (h2.2 N) fun _ _ => .fwd K V h1⟩
  · next h0 =>
    rw [ite_eq_right h0]
    exact h2.map (fun _ => K.is) fun _ _ _ h3 h4 => J (hi _ hk) h3 h4 fun _ _ => .fwd K V h1

theorem M4Ok.carry {v : Nat} (K : Grow m G m' G') (V : Vals m G) (J : Carries B m G m' G')
    (hn : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G' I t) (iv : Is m v) (ir : Is m r) (h : M4Ok m G B v r) : M4Ok m' G' B v r := by
  refine ⟨h.1.fwd K V iv ir, fun hk => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 ((K.kind iv).symm.trans hk)
  have W := V v iv
  have A := fun j (h : j < cnt m v) => K.argOf iv W h
  rw [NodeOk14, K.vb iv, K.va iv, K.ghost.term]
  have inst := h1
  refine ⟨by obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1; rw [K.ghost.inst hx]; rfl, fun tt n E τ ht hr => ?_⟩
  have back : ∀ {c}, 0 < c → CellsAt m' v tt n E τ c → CellsAt m v tt n E τ c ∧ (∀ i, tt.reads i → Is m (E i) ∧ Is m (τ i)) := by
    intro c c0 ⟨a, ⟨b, d⟩, e⟩
    rw [K.cnt iv] at a
    have b0 : 0 < cnt m v := by omega
    have lt : ∀ i, tt.reads i → c + 2 * varsBelow tt i + 1 < cnt m v := fun i hi => by have := varsBelow_lt (hr i hi) hi; omega
    rw [A 0 b0] at b d
    rw [K.kind (W.args 0 b0).1] at b
    rw [K.va (W.args 0 b0).1] at d
    have e' : ∀ i, tt.reads i → arg m v (c + 2 * varsBelow tt i) = τ i ∧ arg m v (c + 2 * varsBelow tt i + 1) = E i := fun i hi => by
      have := lt i hi
      rw [← A _ (by omega), ← A _ this]; exact e i hi
    exact ⟨⟨a, ⟨b, d⟩, e'⟩, fun i hi => by
      have := lt i hi
      obtain ⟨x, y⟩ := e' i hi
      exact ⟨y ▸ (W.args _ this).1, x ▸ (W.args _ (by omega)).1⟩⟩
  obtain ⟨p, q⟩ := h2 tt n E τ ht hr
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨c, is⟩ := back (by decide) c
    exact ⟨hn _ _ (p c).1, fun N hN => J inst is ((p c).2 N hN) fun _ _ => .fwd K V ir⟩
  · obtain ⟨c, is⟩ := back (by decide) c
    have h1 : 1 < cnt m v := by have := c.size; omega
    refine ⟨hn _ _ (q c).1, fun N hN => J inst is ((q c).2 N hN) fun _ s h T a => ?_⟩
    rw [A 1 h1] at a
    exact h T (a.back K V (W.args 1 h1).1)

theorem Jd.carries (K : Grow m G m' G') (V : Vals m G) (p : Pairs m m') : Carries B m G m' G' :=
  fun hi is h hP => h.fwd K V p hi is hP

theorem RowOk.fwd {t k} (K : Grow m G m' G') (V : Vals m G) (p : Pairs m m')
    (hn : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G' I t) (hh : ∀ x, G'.hist k = some x → G.hist k = some x)
    (hi : ∀ x, G.hist k = some x → (G.inst x.2).isSome) (h : RowOk m G B t k r) : RowOk m' G' B t k r :=
  h.carry K V (Jd.carries K V p) hn hh hi

theorem M4Ok.fwd {v : Nat} (K : Grow m G m' G') (V : Vals m G) (p : Pairs m m')
    (hn : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G' I t) (iv : Is m v) (ir : Is m r) (h : M4Ok m G B v r) : M4Ok m' G' B v r :=
  h.carry K V (Jd.carries K V p) hn iv ir

theorem NodeX.same {t} (h : NodeX m G t tt) (ht : G'.term = G.term)
    (hq : ∀ c ∈ [Col.nd, .lt, .wt, .jt, .jw], ∀ i, rd m' c i = rd m c i) : NodeX m' G' t tt := by
  have e := hq .nd (by simp) t
  cases h with
  | lam h h2 => exact .lam (e ▸ h) (by rw [ht, e]; exact h2)
  | pi h h2 => exact .pi (e ▸ h) (by rw [ht, e]; exact h2)
  | letE h h1 =>
    refine .letE (e ▸ h) ?_
    rw [ht, part, e, show rd m' (if t < 2 ^ 30 then .lt else .wt) = rd m (if t < 2 ^ 30 then .lt else .wt) from
      funext (hq _ (by split <;> simp))]
    exact h1
  | proj h1 h2 =>
    refine .proj (e ▸ h1) ?_
    rw [ht, e, hq _ (by split <;> simp)]; exact h2
  | app h => exact .app (e ▸ h)
  | bvar h => exact .bvar (e ▸ h)
  | sort h => exact .sort (e ▸ h)
  | const h => exact .const (e ▸ h)
  | lit h => exact .lit (e ▸ h)

theorem Rows.fwd (K : Grow m G m' G') (C : Core m G B) (l : Later m G m' G') (p : Pairs m m') (hl : G'.leaf 1 = G.leaf 1)
    (hn : ∀ I t, Stat.seen B m G I t → Stat.seen B m' G' I t)
    (hq : ∀ c ∈ [Col.nd, .lt, .wt, .jt, .jw, .gk, .gt, .gv], ∀ i, rd m' c i = rd m c i)
    (hm : ∀ v, Is m' v → Is m v ∧ rd m' .m4 v = rd m .m4 v ∨ rd m' .m4 v = 0) (h1 : Is m' 1) (h : Rows m G B) : Rows m' G' B := by
  have old : ∀ {t k r}, k ≤ ser m → RowOk m G B t k r → RowOk m' G' B t k r := fun hk h =>
    h.fwd K C.vals p hn (fun x hx => (l.2 _ x hx).resolve_right (Nat.not_lt.mpr hk)) fun x hx => (C.hist _ x hx).2.2
  exact {
    term := fun t tt ht => by
      rw [K.ghost.term] at ht
      obtain ⟨h1, h2⟩ := h.term t tt ht
      exact ⟨h1, h2.same K.ghost.term fun c hc => hq c (by simp at hc ⊢; grind)⟩
    sorts := by rw [hl]; exact h.sorts
    kept := fun i => by
      rw [hq .gk (by simp), hq .gt (by simp), hq .gv (by simp)]
      exact ⟨Nat.le_trans (h.kept i).1 l.1, old (h.kept i).1 (h.kept i).2⟩
    blank := (hm 1 h1).elim (fun e => e.2.trans h.blank) id
    types := fun v iv h0 => by
      obtain ⟨iv, e⟩ := (hm v iv).resolve_right h0
      rw [e] at h0 ⊢
      obtain ⟨a, b⟩ := h.types v iv h0
      exact ⟨K.is a, b.fwd K C.vals p hn iv a⟩ }

theorem Quiet.pairs (q : Quiet m m') : Pairs m m' := by
  have e := q.2.1 8 (Nat.le_refl _) (by decide)
  exact ⟨Nat.le_of_eq e.symm, fun j _ => ⟨q.1 .oa (by decide) j, q.1 .ob (by decide) j⟩⟩

@[instance_reducible] def rows (B : Judge Φ) [B.Lawful] [Stat B] : Tabs B where
  holds m G := Rows m G B
  keep C C' K e s q l h := h.fwd K C l q.pairs s.2.2.2.2 (fun _ _ => Stat.keep K e fun i hi => q.2.1 i
    (Nat.le_trans (by decide) (Stat.high i hi).1) (Stat.high i hi).2) (fun c hc => q.1 c (by revert hc; cases c <;> decide))
    (q.2.2 .m4 (by simp)) ⟨by decide, C'.blank.1⟩
  drop {m m' G G'} C C' D h := by
    have none : ∀ {t k r}, k ≤ ser m → RowOk m' G' B t k r := fun {t k r} hk => .of_none <| Option.eq_none_iff_forall_ne_some.mpr fun x hx => by
      obtain ⟨rfl⟩ := D.ghost
      have := D.next
      simp only [Ghost.fresh] at hx
      rw [ite_eq_right (by omega)] at hx; cases hx
    have q : ∀ c ∈ [Col.nd, .lt, .wt, .jt, .jw, .gk, .gt, .gv], ∀ i, rd m' c i = rd m c i :=
      fun c hc => D.same c (by rintro rfl; simp at hc) (by rintro rfl; simp at hc)
    have t : G'.term = G.term := by rw [D.ghost]; rfl
    exact {
      term := fun i tt ht => by
        rw [t] at ht
        obtain ⟨h1, h2⟩ := h.term i tt ht
        exact ⟨h1, h2.same t fun c hc => q c (by simp at hc ⊢; grind)⟩
      sorts := by
        rw [show G'.leaf 1 = G.leaf 1 by rw [D.ghost]; funext a b; simp [Ghost.fresh]]; exact h.sorts
      kept := fun i => by
        rw [q .gk (by simp), q .gt (by simp), q .gv (by simp)]
        exact ⟨Nat.le_trans (h.kept i).1 (Nat.le_of_lt D.next), none (h.kept i).1⟩
      blank := (D.same .m4 (by decide) (by decide) 1).trans h.blank
      types := fun v iv h0 => by
        have h1 := iv.1
        have h2 := iv.2
        have := D.two
        obtain rfl : v = 1 := by omega
        exact absurd ((D.same .m4 (by decide) (by decide) 1).trans h.blank) h0 }

def own : List Col := [.tc, .gk, .gt, .gv, .oa, .ob, .oh]

def wrote : List Col := .m4 :: own

structure Hosts (B : Judge Φ) [Stat B] [Tabs B] : Prop where
  get : ∀ {m G}, Tabs.holds B m G → Rows m G B
  put : ∀ {m G m'}, Core m G B → Grow m G m' G → Pairs m m' → Tabs.holds B m G → Rows m' G B → (∀ c, c ∉ wrote → c ≠ .gl → ∀ i, rd m' c i = rd m c i) →
    (∀ i, i ≠ 8 → i ≠ 9 → i < 2 ^ 32 → rd m' .gl i = rd m .gl i) → Tabs.holds B m' G

end Soulgem.R
