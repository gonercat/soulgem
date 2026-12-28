module

public import Soulgem.Checker.Evaluate.R
public import Soulgem.Checker.Evaluate.Spine

/-! A value with blanks stands for every tree with proofs in their place. `Ghost` is what the cells do not record; it
only grows while a store lives. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Soulgem.R

variable {Φ : Table} {B : Judge Φ} [B.Lawful]

structure Named (B : Judge Φ) extends World B where
  nm : Nat → Option Tree

structure Ghost where
  hist : Nat → Option ((Nat → Nat) × Nat)
  term : Nat → Option Tree
  con : Nat → Nat → Option (Name × List RawLevel)
  leaf : Nat → Nat → Nat → Option Tree
  inst : Nat → Option (List Name × List RawLevel)
  name : Nat → Option Name
  list : Nat → Option (List RawLevel)

structure Ghost.Le (G G' : Ghost) : Prop where
  hist : ∀ {k x}, G.hist k = some x → G'.hist k = some x
  term : G'.term = G.term
  con : ∀ {k j x}, G.con k j = some x → G'.con k j = some x
  leaf : ∀ {k i j x}, G.leaf k i j = some x → G'.leaf k i j = some x
  inst : ∀ {k x}, G.inst k = some x → G'.inst k = some x
  name : ∀ {k x}, G.name k = some x → G'.name k = some x
  list : ∀ {k x}, G.list k = some x → G'.list k = some x

theorem Ghost.Le.refl (G : Ghost) : G.Le G := ⟨id, rfl, id, id, id, id, id⟩

theorem Ghost.Le.trans {G₁ G₂ G₃ : Ghost} (h : G₁.Le G₂) (h' : G₂.Le G₃) : G₁.Le G₃ :=
  ⟨h'.hist ∘ h.hist, h'.term.trans h.term, h'.con ∘ h.con, h'.leaf ∘ h.leaf,
    h'.inst ∘ h.inst, h'.name ∘ h.name, h'.list ∘ h.list⟩

open Classical in
noncomputable def varsBelow (t : Tree) (i : Nat) : Nat := ((List.range i).filter fun j => decide (t.reads j)).length

open Classical in
noncomputable def lowest (t : Tree) : Nat :=
  if h : ∃ i, t.reads i ∧ ∀ j < i, ¬ t.reads j then choose h else 0

theorem lowest_eq {t : Tree} {i : Nat} (h : t.reads i) (h' : ∀ j < i, ¬ t.reads j) : lowest t = i := by
  have e : ∃ i, t.reads i ∧ ∀ j < i, ¬ t.reads j := ⟨i, h, h'⟩
  rw [lowest, dite_eq_left e]
  obtain ⟨h1, h2⟩ := Classical.choose_spec e
  rcases Nat.lt_trichotomy (Classical.choose e) i with h3 | h3 | h3
  · exact absurd h1 (h' _ h3)
  · exact h3
  · exact absurd h (h2 _ h3)

theorem varsBelow_succ (t : Tree) (i : Nat) : (t.reads i → varsBelow t (i + 1) = varsBelow t i + 1) ∧
    (¬ t.reads i → varsBelow t (i + 1) = varsBelow t i) := by
  unfold varsBelow; rw [List.range_succ, List.filter_append, List.length_append]
  constructor <;> intro h <;> simp [h]

theorem varsBelow_le (t : Tree) (i : Nat) : varsBelow t i ≤ i := by
  unfold varsBelow; exact (List.length_filter_le _ _).trans (by simp)

theorem varsBelow_gap {t : Tree} {i j : Nat} (h : i ≤ j) (hn : ∀ x, i ≤ x → x < j → ¬ t.reads x) :
    varsBelow t j = varsBelow t i := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih => rcases Nat.le_succ_iff.mp h with h | rfl
                 · rw [(varsBelow_succ t j).2 (hn j h (Nat.lt_succ_self j)), ih h fun x h1 h2 => hn x h1 (by omega)]
                 · rfl

theorem varsBelow_mono (t : Tree) {i j : Nat} (h : i ≤ j) : varsBelow t i ≤ varsBelow t j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · by_cases hj : t.reads j
      · rw [(varsBelow_succ t j).1 hj]; exact Nat.le_succ_of_le (ih h)
      · rw [(varsBelow_succ t j).2 hj]; exact ih h
    · exact Nat.le_refl _

theorem varsBelow_lt {t : Tree} {i j : Nat} (h : i < j) (hi : t.reads i) : varsBelow t i < varsBelow t j := by
  have := varsBelow_mono t (Nat.succ_le_of_lt h); rwa [Nat.succ_eq_add_one, (varsBelow_succ t i).1 hi] at this

theorem varsBelow_onto (t : Tree) {p j : Nat} (h : j < varsBelow t p) : ∃ i, i < p ∧ t.reads i ∧ varsBelow t i = j := by
  induction p with
  | zero => exact absurd h (by simp [varsBelow])
  | succ p ih =>
    by_cases hp : t.reads p
    · rw [(varsBelow_succ t p).1 hp] at h
      by_cases e : j = varsBelow t p
      · exact ⟨p, by omega, hp, e.symm⟩
      · obtain ⟨i, h1, h2⟩ := ih (by omega); exact ⟨i, by omega, h2⟩
    · rw [(varsBelow_succ t p).2 hp] at h
      obtain ⟨i, h1, h2⟩ := ih h; exact ⟨i, by omega, h2⟩

section
variable (m : Mem)

/-- Counters: next value, next argument cell, last scope number, height of the value stack, the
number at which this store began, size of the hash table less one. -/
abbrev nv := rd m .gl 0
abbrev nav := rd m .gl 1
abbrev ser := rd m .gl 2
abbrev vsp := rd m .gl 3
abbrev epoch := rd m .gl 4

def kind (v : Nat) : Nat := rd m .vh v / 2 ^ 28
def cnt (v : Nat) : Nat := rd m .vh v / 2 ^ 16 % 4096
def bnd (v : Nat) : Nat := rd m .vh v % 2 ^ 16
def arg (v j : Nat) : Nat := if cnt m v = 1 then rd m .vc v else rd m .av (rd m .vc v + j)

/-- A mask with bit 30 set is wide: its bits 16 to 29 bound the variables. -/
def rng (t : Nat) : Nat := if (rd m .mk t).testBit 30 then rd m .mk t / 2 ^ 14 % 2 ^ 16 else 30

noncomputable def cap (t : Tree) (v i : Nat) : Nat := arg m v (varsBelow t i)

def Is (v : Nat) : Prop := 0 < v ∧ v < nv m

def marked (a j : Nat) : Prop := j < 48 ∧ (rd m .pr (rd m .ci a)).testBit j

end

inductive Fill (m : Mem) (G : Ghost) (w : Named B) : Nat → Tree → Prop
  | blank {v t} : kind m v = 12 → w.IsProof t → t.Closed → Fill m G w v t
  | leaf {v t} : 0 < kind m v → kind m v < 5 ∨ kind m v = 13 →
      G.leaf (kind m v) (rd m .va v) (rd m .vb v) = some t → t.Closed → Fill m G w v t
  | var {v A u} : kind m v = 5 → w.nm (rd m .vb v) = some A → w.Red A u → Fill m G w (rd m .va v) u →
      Fill m G w v (.atom (rd m .vb v) A)
  | clo {v t ps us} (ρ : Nat → Tree) : kind m v = 6 ∨ kind m v = 7 → G.term (rd m .va v) = some t →
      G.inst (rd m .vb v) = some (ps, us) → (∀ i, (ρ i).Closed) →
      (∀ i, t.reads i → Fill m G w (cap m t v i) (ρ i)) → Fill m G w v ((t.instL ps us).close ρ 0)
  | capp {v c us} (as : List Tree) : kind m v = 8 → G.con (rd m .va v) (rd m .vb v) = some (c, us) →
      as.length = cnt m v → (∀ j (h : j < as.length), Fill m G w (arg m v j) as[j]) →
      Fill m G w v ((Tree.const c us).apps as)
  | happ {v h} (as : List Tree) : kind m v = 9 → Fill m G w (rd m .va v) h →
      as.length = cnt m v → (∀ j (h : j < as.length), Fill m G w (arg m v j) as[j]) →
      Fill m G w v (h.apps as)
  | proj {v S s} : kind m v = 10 → G.name (rd m .va v) = some S → Fill m G w (rd m .vc v) s →
      Fill m G w v (.proj S (rd m .vb v) s)

section
variable (m : Mem) (G : Ghost)

inductive Shape (v : Nat) : Prop
  | blank : v = 1 → kind m v = 12 → Shape v
  | leaf {t} : 0 < kind m v → kind m v < 5 ∨ kind m v = 13 →
      G.leaf (kind m v) (rd m .va v) (rd m .vb v) = some t → t.Closed → Shape v
  | var : kind m v = 5 → Is m (rd m .va v) → bnd m (rd m .va v) ≤ bnd m v → rd m .vb v < bnd m v → Shape v
  | clo {t x} : kind m v = 6 ∨ kind m v = 7 → G.term (rd m .va v) = some t →
      G.inst (rd m .vb v) = some x → (∀ i, t.reads i → varsBelow t i < cnt m v) → Shape v
  | capp {x} : kind m v = 8 → G.con (rd m .va v) (rd m .vb v) = some x →
      rd m .pr (rd m .ci (rd m .va v)) ≠ 0 →
      (∀ j < cnt m v, marked m (rd m .va v) j → arg m v j = 1) → Shape v
  | happ : kind m v = 9 → Is m (rd m .va v) → bnd m (rd m .va v) ≤ bnd m v → Shape v
  | proj {S} : kind m v = 10 → G.name (rd m .va v) = some S → Is m (rd m .vc v) →
      bnd m (rd m .vc v) ≤ bnd m v → Shape v
  | lamTy : kind m v = 11 → Is m (rd m .va v) → bnd m (rd m .va v) ≤ bnd m v → Shape v
  | key : kind m v = 14 → Shape v

structure ValOk (v : Nat) : Prop where
  args : ∀ j < cnt m v, Is m (arg m v j) ∧ bnd m (arg m v j) ≤ bnd m v
  region : 1 < cnt m v → rd m .vc v + cnt m v ≤ nav m
  shape : Shape m G v

structure Grow (m' : Mem) (G' : Ghost) : Prop where
  ghost : G.Le G'
  nv : nv m ≤ nv m'
  nav : nav m ≤ nav m'
  val : ∀ {v}, Is m v → ∀ c ∈ [Col.vh, .va, .vb, .vc], rd m' c v = rd m c v
  arg : ∀ {i}, i < R.nav m → rd m' .av i = rd m .av i
  fixed : ∀ c ∈ [Col.nd, .mk, .lt, .wt, .ci, .ck, .cl, .ct, .cp, .rr, .ru, .jt, .jw, .ld], ∀ i, rd m' c i = rd m c i
  marks : ∀ {i}, rd m .pr i ≠ 0 → rd m' .pr i = rd m .pr i

end

variable {m m' m'' : Mem} {G G' G'' : Ghost} {w : Named B}

theorem Grow.refl (m : Mem) (G : Ghost) : Grow m G m G :=
  ⟨.refl G, Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

theorem Grow.is (h : Grow m G m' G') {v} (hv : Is m v) : Is m' v := ⟨hv.1, Nat.lt_of_lt_of_le hv.2 h.nv⟩

theorem Grow.trans (h : Grow m G m' G') (h' : Grow m' G' m'' G'') : Grow m G m'' G'' where
  ghost := h.ghost.trans h'.ghost
  nv := Nat.le_trans h.nv h'.nv
  nav := Nat.le_trans h.nav h'.nav
  val hv c hc := (h'.val (h.is hv) c hc).trans (h.val hv c hc)
  arg hi := (h'.arg (Nat.lt_of_lt_of_le hi h.nav)).trans (h.arg hi)
  fixed c hc i := (h'.fixed c hc i).trans (h.fixed c hc i)
  marks hi := by rw [h'.marks (by rwa [h.marks hi]), h.marks hi]

section
variable (K : Grow m G m' G') {v : Nat} (hv : Is m v)
include K hv

theorem Grow.vh : rd m' .vh v = rd m .vh v := K.val hv _ (by simp)
theorem Grow.va : rd m' .va v = rd m .va v := K.val hv _ (by simp)
theorem Grow.vb : rd m' .vb v = rd m .vb v := K.val hv _ (by simp)
theorem Grow.vc : rd m' .vc v = rd m .vc v := K.val hv _ (by simp)
theorem Grow.kind : kind m' v = kind m v := by simp only [R.kind, K.vh hv]
theorem Grow.cnt : cnt m' v = cnt m v := by simp only [R.cnt, K.vh hv]
theorem Grow.bnd : bnd m' v = bnd m v := by simp only [R.bnd, K.vh hv]

theorem Grow.argOf (W : ValOk m G v) {j : Nat} (hj : j < R.cnt m v) : R.arg m' v j = R.arg m v j := by
  simp only [R.arg, K.cnt hv, K.vc hv]
  split
  · rfl
  · exact K.arg (by have := W.region (by omega); omega)

end

theorem Grow.marked (K : Grow m G m' G') {a j : Nat} (h : rd m .pr (rd m .ci a) ≠ 0) :
    marked m' a j ↔ marked m a j := by
  simp only [R.marked, K.fixed .ci (by simp) a, K.marks h]

theorem ValOk.grow (K : Grow m G m' G') {v : Nat} (hv : Is m v) (W : ValOk m G v) : ValOk m' G' v where
  args j hj := by
    rw [K.cnt hv] at hj
    obtain ⟨h1, h2⟩ := W.args j hj
    rw [K.argOf hv W hj, K.bnd h1, K.bnd hv]; exact ⟨K.is h1, h2⟩
  region h := by
    rw [K.cnt hv] at h ⊢; rw [K.vc hv]; exact Nat.le_trans (W.region h) K.nav
  shape := by
    have hr := K.kind hv
    cases W.shape with
    | blank h1 h2 => exact .blank h1 (hr ▸ h2)
    | leaf h1 h2 h3 h4 =>
      exact .leaf (hr ▸ h1) (hr ▸ h2) (by rw [hr, K.va hv, K.vb hv]; exact K.ghost.leaf h3) h4
    | var h1 h3 h4 h5 =>
      exact .var (hr ▸ h1) (K.va hv ▸ K.is h3) (by rwa [K.va hv, K.bnd h3, K.bnd hv]) (by rwa [K.vb hv, K.bnd hv])
    | clo h1 h2 h3 h4 =>
      exact .clo (hr ▸ h1) (K.va hv ▸ (congrFun K.ghost.term _).trans h2) (K.vb hv ▸ K.ghost.inst h3)
        fun i hi => by rw [K.cnt hv]; exact h4 i hi
    | capp h1 h2 h3 h4 =>
      refine .capp (hr ▸ h1) (by rw [K.va hv, K.vb hv]; exact K.ghost.con h2) ?_ fun j hj hm => ?_
      · rwa [K.va hv, K.fixed .ci (by simp), K.marks h3]
      · rw [K.cnt hv] at hj
        rw [K.argOf hv W hj]; exact h4 j hj ((K.marked h3).mp (K.va hv ▸ hm))
    | happ h1 h2 h3 =>
      exact .happ (hr ▸ h1) (K.va hv ▸ K.is h2) (by rwa [K.va hv, K.bnd h2, K.bnd hv])
    | key h1 => exact .key (hr ▸ h1)
    | lamTy h1 h2 h3 =>
      exact .lamTy (hr ▸ h1) (K.va hv ▸ K.is h2) (by rwa [K.va hv, K.bnd h2, K.bnd hv])
    | proj h1 h2 h3 h4 =>
      exact .proj (hr ▸ h1) (K.va hv ▸ K.ghost.name h2) (K.vc hv ▸ K.is h3)
        (by rwa [K.vc hv, K.bnd h3, K.bnd hv])

def Vals (m : Mem) (G : Ghost) : Prop := ∀ v, Is m v → ValOk m G v

theorem ValOk.cap {v t i} (W : ValOk m G v) (h : kind m v = 6 ∨ kind m v = 7)
    (ht : G.term (rd m .va v) = some t) (hi : t.reads i) :
    varsBelow t i < cnt m v := by
  cases W.shape with
  | clo _ h2 _ h4 => rw [ht] at h2; cases h2; exact h4 i hi
  | _ => omega

theorem Fill.fwd (K : Grow m G m' G') (W : Vals m G) {v t} (h : Fill m G w v t) (hv : Is m v) :
    Fill m' G' w v t := by
  induction h with
  | blank h1 h2 h3 => exact .blank (K.kind hv ▸ h1) h2 h3
  | leaf h1 h2 h3 h4 =>
    exact .leaf (K.kind hv ▸ h1) (K.kind hv ▸ h2)
      (by rw [K.kind hv, K.va hv, K.vb hv]; exact K.ghost.leaf h3) h4
  | @var v _ _ h1 h2 h3 _ ih =>
    refine K.vb hv ▸ .var (K.kind hv ▸ h1) (K.vb hv ▸ h2) h3 (K.va hv ▸ ih ?_)
    cases (W v hv).shape <;> first | assumption | omega
  | @clo v t _ _ ρ h1 h2 h3 h4 _ ih =>
    refine .clo ρ (K.kind hv ▸ h1) (K.va hv ▸ (congrFun K.ghost.term _).trans h2) (K.vb hv ▸ K.ghost.inst h3) h4
      fun i hi => ?_
    have hr := (W v hv).cap h1 h2 hi
    rw [R.cap, K.argOf hv (W v hv) hr]; exact ih i hi ((W v hv).args _ hr).1
  | @capp v _ _ as h1 h2 h3 _ ih =>
    refine .capp as (K.kind hv ▸ h1) (by rw [K.va hv, K.vb hv]; exact K.ghost.con h2)
      (h3.trans (K.cnt hv).symm) fun j hj => ?_
    rw [K.argOf hv (W v hv) (h3 ▸ hj)]; exact ih j hj ((W v hv).args j (h3 ▸ hj)).1
  | @happ v _ as h1 _ h3 _ ih1 ih2 =>
    refine .happ as (K.kind hv ▸ h1) (K.va hv ▸ ih1 ?_) (h3.trans (K.cnt hv).symm) fun j hj => ?_
    · cases (W v hv).shape <;> first | assumption | omega
    · rw [K.argOf hv (W v hv) (h3 ▸ hj)]; exact ih2 j hj ((W v hv).args j (h3 ▸ hj)).1
  | @proj v _ _ h1 h2 _ ih =>
    refine K.vb hv ▸ .proj (K.kind hv ▸ h1) (K.va hv ▸ K.ghost.name h2) (K.vc hv ▸ ih ?_)
    cases (W v hv).shape <;> first | assumption | omega

theorem Fill.back (K : Grow m G m' G') (W : Vals m G) {v t} (h : Fill m' G' w v t) (hv : Is m v) :
    Fill m G w v t := by
  induction h with
  | blank h1 h2 h3 => exact .blank (K.kind hv ▸ h1) h2 h3
  | @leaf v _ h1 h2 h3 h4 =>
    rw [K.kind hv] at h1 h2; rw [K.kind hv, K.va hv, K.vb hv] at h3
    cases (W v hv).shape with
    | leaf _ _ h5 => exact .leaf h1 h2 (h5.trans ((K.ghost.leaf h5).symm.trans h3)) h4
    | _ => omega
  | @var v _ _ h1 h2 h3 _ ih =>
    rw [K.kind hv] at h1; rw [K.va hv] at ih; rw [K.vb hv] at h2 ⊢
    cases (W v hv).shape with
    | var _ h5 => exact .var h1 h2 h3 (ih h5)
    | _ => omega
  | @clo v t _ _ ρ h1 h2 h3 h4 _ ih =>
    rw [K.kind hv] at h1; rw [K.va hv] at h2; rw [K.vb hv] at h3
    have hw := W v hv
    cases hw.shape with
    | clo _ h5 h6 =>
      rw [K.ghost.term] at h2
      refine .clo ρ h1 h2 (h6.trans ((K.ghost.inst h6).symm.trans h3)) h4 fun i hi => ?_
      have hr := hw.cap h1 h2 hi
      have := ih i hi
      rw [R.cap, K.argOf hv hw hr] at this
      exact this (hw.args _ hr).1
    | _ => omega
  | @capp v _ _ as h1 h2 h3 _ ih =>
    rw [K.kind hv] at h1; rw [K.va hv, K.vb hv] at h2; rw [K.cnt hv] at h3
    cases (W v hv).shape with
    | capp _ h5 =>
      refine .capp as h1 (h5.trans ((K.ghost.con h5).symm.trans h2)) h3 fun j hj => ?_
      have := ih j hj
      rw [K.argOf hv (W v hv) (h3 ▸ hj)] at this
      exact this ((W v hv).args j (h3 ▸ hj)).1
    | _ => omega
  | @happ v _ as h1 _ h3 _ ih1 ih2 =>
    rw [K.kind hv] at h1; rw [K.va hv] at ih1; rw [K.cnt hv] at h3
    refine .happ as h1 (ih1 ?_) h3 fun j hj => ?_
    · cases (W v hv).shape <;> first | assumption | omega
    · have := ih2 j hj
      rw [K.argOf hv (W v hv) (h3 ▸ hj)] at this
      exact this ((W v hv).args j (h3 ▸ hj)).1
  | @proj v _ _ h1 h2 _ ih =>
    rw [K.kind hv] at h1; rw [K.va hv] at h2; rw [K.vc hv] at ih; rw [K.vb hv]
    cases (W v hv).shape with
    | proj _ h5 h6 => exact .proj h1 (h5.trans ((K.ghost.name h5).symm.trans h2)) (ih h6)
    | _ => omega

theorem closed_apps {f : Tree} {as : List Tree} (hf : f.Closed) (h : ∀ a ∈ as, a.Closed) :
    (f.apps as).Closed := fun j hj =>
  (Tree.reads_apps as f hj).elim (hf j) fun ⟨a, ha, h'⟩ => h a ha j h'

theorem Fill.closed {v t} (h : Fill m G w v t) : t.Closed := by
  induction h with
  | blank _ _ h => exact h
  | leaf _ _ _ h => exact h
  | var => exact fun _ h => h
  | clo ρ _ _ _ h _ _ => exact fun j hj => absurd (Tree.reads_close h _ 0 j hj) (Nat.not_lt_zero _)
  | capp as _ _ _ _ ih =>
    refine closed_apps (fun _ h => h) fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact ih i hi
  | happ as _ _ _ _ ih1 ih2 =>
    refine closed_apps ih1 fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha; exact ih2 i hi
  | proj _ _ _ ih => exact ih

def Cl (m : Mem) (G : Ghost) (t : Tree) (E : Nat → Nat) (I : Nat) (w : Named B) (s : Tree) : Prop :=
  ∃ ps us, ∃ ρ : Nat → Tree, G.inst I = some (ps, us) ∧ (∀ i, (ρ i).Closed) ∧
    (∀ i, t.reads i → Fill m G w (E i) (ρ i)) ∧ s = (t.instL ps us).close ρ 0

def Ok (m : Mem) (G : Ghost) (S : Named B → Tree → Prop) (r : Nat) : Prop :=
  Is m r ∧ ∀ w s, S w s → w.Good s → ∃ u, Fill m G w r u ∧ w.Red s u

def Arg (m : Mem) (G : Ghost) (w : Named B) (v : Nat) (t : Tree) : Prop :=
  t.Closed ∧ (v = 0 ∨ Fill m G w v t)

def Ap (m : Mem) (G : Ghost) (S : Named B → Tree → Prop) (as : List Nat) (w : Named B) (s : Tree) :
    Prop := ∃ f us, S w f ∧ List.Forall₂ (Arg m G w) as us ∧ s = f.apps us

variable {S S' : Named B → Tree → Prop} {r : Nat} {t : Tree} {E E' : Nat → Nat} {I : Nat}

theorem Ok.mono (h : Ok m G S r) (h' : ∀ w s, S' w s → S w s) : Ok m G S' r :=
  ⟨h.1, fun w s hs => h.2 w s (h' w s hs)⟩

theorem Ok.red (h : Ok m G S r) (h' : ∀ w s, S' w s → w.Good s → ∃ s', S w s' ∧ w.Red s s') :
    Ok m G S' r := by
  refine ⟨h.1, fun w s hs hg => ?_⟩
  obtain ⟨s', h1, h2⟩ := h' w s hs hg
  obtain ⟨u, h3, h4⟩ := h.2 w s' h1 (h2.good hg)
  exact ⟨u, h3, h2.trans h4⟩

theorem Ok.fwd (K : Grow m G m' G') (W : Vals m G) (h : Ok m G S r) (h' : ∀ w s, S' w s → S w s) :
    Ok m' G' S' r := by
  refine ⟨K.is h.1, fun w s hs hg => ?_⟩
  obtain ⟨u, h1, h2⟩ := h.2 w s (h' w s hs) hg
  exact ⟨u, h1.fwd K W h.1, h2⟩

theorem Cl.congr (h : ∀ i, t.reads i → E i = E' i) {s} (hs : Cl m G t E I w s) : Cl m G t E' I w s := by
  obtain ⟨ps, us, ρ, h1, h2, h3, h4⟩ := hs
  exact ⟨ps, us, ρ, h1, h2, fun i hi => h i hi ▸ h3 i hi, h4⟩

theorem Cl.back (K : Grow m G m' G') (W : Vals m G) (hI : (G.inst I).isSome)
    (h : ∀ i, t.reads i → Is m (E i)) {s} (hs : Cl m' G' t E I w s) : Cl m G t E I w s := by
  obtain ⟨ps, us, ρ, h1, h2, h3, h4⟩ := hs
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hI
  exact ⟨ps, us, ρ, hx.trans ((K.ghost.inst hx).symm.trans h1), h2,
    fun i hi => (h3 i hi).back K W (h i hi), h4⟩

theorem Ap.back (K : Grow m G m' G') (W : Vals m G) {as : List Nat} (h : ∀ a ∈ as, a = 0 ∨ Is m a)
    (hS : ∀ f, S' w f → S w f) {s} (hs : Ap m' G' S' as w s) : Ap m G S as w s := by
  obtain ⟨f, us, h1, h2, h3⟩ := hs
  refine ⟨f, us, hS f h1, ?_, h3⟩
  clear h3
  induction h2 with
  | nil => exact .nil
  | @cons a u as us h4 _ ih =>
    refine .cons ⟨h4.1, ?_⟩ (ih fun a ha => h a (.tail _ ha))
    rcases h a (.head _) with h5 | h5
    · exact .inl h5
    · exact h4.2.imp id fun h6 => h6.back K W h5

end Soulgem.R
