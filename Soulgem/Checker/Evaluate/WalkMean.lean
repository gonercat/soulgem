module

public import Soulgem.Checker.Evaluate.Walk
public import Soulgem.Checker.Recursors.IotaOk

@[expose] public section

namespace Soulgem.R.Walk

open Metalean

variable {Φ : Table} {B : Blocks Φ}

def At (R q r : Nat) : Prop := R + 2 ≤ r ∧ r + 3 ≤ q ∧ (r - (R + 2)) % 3 = 0

section
variable (m : Mem) (G : Ghost) (R q : Nat)

def Sus (t e : Nat) : Prop := (e = 0 → Is m t) ∧
  (e ≠ 0 → (e = 1 ∨ At R q e) ∧ ∃ tt, G.term t = some tt)

def Lnk (s : Nat) : Prop := s = 1 ∨ At R q s

structure Recs : Prop where
  low : R + 2 ≤ q ∧ (q - (R + 2)) % 3 = 0
  high : q ≤ R + room ∧ R + room < 2 ^ 31
  recs : ∀ r, At R q r → Sus m G R q (rd m .st r) (rd m .st (r + 1)) ∧ Lnk R q (rd m .st (r + 2))

inductive Nth : Nat → Nat → Nat → Prop
  | zero {e} : At R q e → Nth e 0 e
  | succ {e i r} : At R q e → Nth (rd m .st (e + 2)) i r → Nth e (i + 1) r

inductive Den (w : Named B) : Nat → Nat → Tree → Prop
  | val {v s} : Fill m G w v s → Den w v 0 s
  | clo {t e tt ps us} (ρ : Nat → Tree) (at' : Nat → Nat) : e ≠ 0 → G.term t = some tt → (∀ i, (ρ i).Closed) →
      (∀ i, tt.reads i → Nth m R q e i (at' i)) →
      (∀ i, tt.reads i → Den w (rd m .st (at' i)) (rd m .st (at' i + 1)) (ρ i)) →
      Den w t e ((tt.instL ps us).close ρ 0)

inductive Lst (w : Named B) : Nat → List Tree → Prop
  | nil : Lst w 1 []
  | cons {r u us} : At R q r → Den m G R q w (rd m .st r) (rd m .st (r + 1)) u → Lst w (rd m .st (r + 2)) us →
      Lst w r (u :: us)

end

variable {m m' m'' : Mem} {G G' G'' : Ghost} {R q q' q'' : Nat} {w : Named B}

theorem At.mono {r : Nat} (h : At R q r) (hq : q ≤ q') : At R q' r := ⟨h.1, Nat.le_trans h.2.1 hq, h.2.2⟩

theorem Lnk.mono {s : Nat} (h : Lnk R q s) (hq : q ≤ q') : Lnk R q' s := h.imp id (·.mono hq)

structure More (m : Mem) (G : Ghost) (q : Nat) (m' : Mem) (G' : Ghost) (q' : Nat) : Prop where
  grow : Grow m G m' G'
  same : ∀ i < q, rd m' .st i = rd m .st i
  le : q ≤ q'

theorem More.trans (h : More m G q m' G' q') (h' : More m' G' q' m'' G'' q'') : More m G q m'' G'' q'' :=
  ⟨h.grow.trans h'.grow, fun i hi => (h'.same i (Nat.lt_of_lt_of_le hi h.le)).trans (h.same i hi), Nat.le_trans h.le h'.le⟩

theorem More.refl (m : Mem) (G : Ghost) (q : Nat) : More m G q m G q := ⟨.refl m G, fun _ _ => rfl, Nat.le_refl _⟩

theorem Sus.more {t e : Nat} (h : Sus m G R q t e) (M : More m G q m' G' q') : Sus m' G' R q' t e :=
  ⟨fun h0 => M.grow.is (h.1 h0), fun h0 => ⟨(h.2 h0).1.imp id (·.mono M.le), by
    rw [M.grow.ghost.term]; exact (h.2 h0).2⟩⟩

theorem More.cells (M : More m G q m' G' q') {r : Nat} (h : At R q r) :
    rd m' .st r = rd m .st r ∧ rd m' .st (r + 1) = rd m .st (r + 1) ∧ rd m' .st (r + 2) = rd m .st (r + 2) := by
  have := h.2.1
  exact ⟨M.same _ (by omega), M.same _ (by omega), M.same _ (by omega)⟩

theorem Recs.more (h : Recs m G R q) (M : More m G q m' G' q) : Recs m' G' R q where
  low := h.low
  high := h.high
  recs r hr := by
    obtain ⟨e1, e2, e3⟩ := M.cells hr
    rw [e1, e2, e3]; exact ⟨(h.recs r hr).1.more M, (h.recs r hr).2⟩

theorem Nth.more {e i r : Nat} (h : Nth m R q e i r) (M : More m G q m' G' q') : Nth m' R q' e i r := by
  induction h with
  | zero h => exact .zero (h.mono M.le)
  | succ h _ ih => exact .succ (h.mono M.le) (by rwa [(M.cells h).2.2])

theorem Nth.is {e i r : Nat} (h : Nth m R q e i r) : At R q r := by induction h <;> assumption

theorem Nth.func {e i r r' : Nat} (h : Nth m R q e i r) (h' : Nth m R q e i r') : r = r' := by
  induction h with
  | zero => cases h'; rfl
  | succ _ _ ih => cases h' with | succ _ h' => exact ih h'

theorem Den.more {t e : Nat} {s : Tree} (h : Den m G R q w t e s) (M : More m G q m' G' q') (H : Recs m G R q)
    (W : Vals m G) (hs : Sus m G R q t e) : Den m' G' R q' w t e s := by
  induction h with
  | val h => exact .val (h.fwd M.grow W (hs.1 rfl))
  | clo ρ a h0 h1 h2 h3 _ ih =>
    refine .clo ρ a h0 (by rwa [M.grow.ghost.term]) h2 (fun i hi => (h3 i hi).more M) fun i hi => ?_
    obtain ⟨e1, e2, -⟩ := M.cells (h3 i hi).is
    rw [e1, e2]; exact ih i hi (H.recs _ (h3 i hi).is).1

theorem Lst.more {r : Nat} {us : List Tree} (h : Lst m G R q w r us) (M : More m G q m' G' q') (H : Recs m G R q)
    (W : Vals m G) : Lst m' G' R q' w r us := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 _ ih =>
    obtain ⟨e1, e2, e3⟩ := M.cells h1
    exact .cons (h1.mono M.le) (by rw [e1, e2]; exact h2.more M H W (H.recs _ h1).1) (by rw [e3]; exact ih)

theorem Den.closed {t e : Nat} {s : Tree} (h : Den m G R q w t e s) : s.Closed := by
  cases h with
  | val h => exact h.closed
  | clo ρ _ _ _ h _ _ => exact fun j hj => absurd (Tree.reads_close h _ 0 j hj) (Nat.not_lt_zero _)

theorem Lst.cut {s : Nat} {us : List Tree} (h : Lst m G R q w s us) (hs : s ≠ 1) : ∃ u vs, us = u :: vs ∧
    Den m G R q w (rd m .st s) (rd m .st (s + 1)) u ∧ Lst m G R q w (rd m .st (s + 2)) vs := by
  cases h with
  | nil => exact absurd rfl hs
  | cons _ h1 h2 => exact ⟨_, _, rfl, h1, h2⟩

theorem Lst.closed {r : Nat} {us : List Tree} (h : Lst m G R q w r us) : ∀ u ∈ us, u.Closed := by
  induction h with
  | nil => simp
  | cons _ h _ ih => exact fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ h.closed) (ih u)

theorem Den.app {t e : Nat} {f a s : Tree} (h : Den m G R q w t e s) (h0 : e ≠ 0) (ht : G.term t = some (.app f a))
    {tf ta : Nat} (hf : G.term tf = some f) (ha : G.term ta = some a) :
    ∃ u v, s = .app u v ∧ Den m G R q w tf e u ∧ Den m G R q w ta e v := by
  cases h with
  | val => exact absurd rfl h0
  | clo ρ i _ h1 h2 h3 h4 =>
    cases ht.symm.trans h1
    exact ⟨_, _, rfl, .clo ρ i h0 hf h2 (fun j hj => h3 j (.inl hj)) fun j hj => h4 j (.inl hj),
      .clo ρ i h0 ha h2 (fun j hj => h3 j (.inr hj)) fun j hj => h4 j (.inr hj)⟩

theorem Den.var {t e i : Nat} {s : Tree} (h : Den m G R q w t e s) (h0 : e ≠ 0) (ht : G.term t = some (.bvar i)) :
    ∃ r, Nth m R q e i r ∧ Den m G R q w (rd m .st r) (rd m .st (r + 1)) s := by
  cases h with
  | val => exact absurd rfl h0
  | clo ρ a _ h1 h2 h3 h4 =>
    cases ht.symm.trans h1
    exact ⟨_, h3 i rfl, by simpa [Tree.instL, Tree.close] using h4 i rfl⟩

theorem Den.lam {t e n y : Nat} {A b s x : Tree} (h : Den m G R q w t e s) (h0 : e ≠ 0) (ht : G.term t = some (.lam A b))
    (hy : G.term y = some b) (hn : At R q n) (hx : Den m G R q w (rd m .st n) (rd m .st (n + 1)) x)
    (e3 : rd m .st (n + 2) = e) : ∃ u, Den m G R q w y n u ∧ ∀ us, w.Red (s.apps (x :: us)) (u.apps us) := by
  cases h with
  | val => exact absurd rfl h0
  | @clo _ _ _ ps ls ρ a _ h1 h2 h3 h4 =>
    cases ht.symm.trans h1
    refine ⟨_, .clo (ps := ps) (us := ls) (Tree.push x ρ) (fun | 0 => n | i + 1 => a i) (by have := hn.1; omega) hy
      (closed_pushT (us := [x]) (by simpa using hx.closed) h2) (fun i hi => ?_) fun i hi => ?_, fun _ => beta_env h2 _ _ _ _⟩
    · cases i with
      | zero => exact .zero hn
      | succ i => exact .succ hn (e3 ▸ h3 i (.inr hi))
    · cases i with
      | zero => exact hx
      | succ i => exact h4 i (.inr hi)

theorem Den.con {t e : Nat} {c : Name} {ls : List RawLevel} {s : Tree} (h : Den m G R q w t e s) (h0 : e ≠ 0)
    (ht : G.term t = some (.const c ls)) : ∃ us, s = .const c us := by
  cases h with
  | val => exact absurd rfl h0
  | clo ρ _ _ h1 => cases ht.symm.trans h1; exact ⟨_, rfl⟩

theorem inst_den {c : Name} {t : Nat} {us : List RawLevel} {f : Tree} (h : Inst G Φ c t us f) (hc : Closes G Φ c t) :
    Den m G R q w t 1 f := by
  obtain @⟨ps, A, tt, h1, h2⟩ := h
  obtain ⟨x, tt, -, h3, h4⟩ := hc
  cases h2.symm.trans h3
  have := Den.clo (m := m) (G := G) (R := R) (q := q) (w := w) (ps := ps) (us := us) (fun _ => .sort .zero) (fun _ => 0)
    (show (1 : Nat) ≠ 0 by decide) h2 (fun _ _ h => h) (fun i hi => absurd hi (h4 i)) fun i hi => absurd hi (h4 i)
  rwa [Tree.close_closed _ _ 0 fun j hj => absurd ((Tree.reads_instL _ _ _ _).mp hj) (h4 j)] at this

theorem Den.plain {t e : Nat} {s tt : Tree} (h : Den m G R q w t e s) (h0 : e ≠ 0) (ht : G.term t = some tt)
    (hc : ∀ i, ¬ tt.reads i) (hp : ∀ ps us, tt.instL ps us = tt) : s = tt := by
  cases h with
  | val => exact absurd rfl h0
  | clo ρ _ _ h1 =>
    cases ht.symm.trans h1
    rw [hp, Tree.close_closed _ _ 0 fun j hj => absurd hj (hc j)]

theorem Lst.nth {s i r : Nat} {us : List Tree} (h : Lst m G R q w s us) (hn : Nth m R q s i r) :
    ∃ xs u ys, us = xs ++ u :: ys ∧ xs.length = i ∧ Den m G R q w (rd m .st r) (rd m .st (r + 1)) u ∧
      Lst m G R q w (rd m .st (r + 2)) ys := by
  induction hn generalizing us with
  | zero h1 =>
    cases h with
    | nil => have := h1.1; omega
    | cons _ h2 h3 => exact ⟨[], _, _, rfl, rfl, h2, h3⟩
  | succ h1 _ ih =>
    cases h with
    | nil => have := h1.1; omega
    | cons _ h2 h3 =>
      obtain ⟨xs, u, ys, rfl, rfl, h4, h5⟩ := ih h3
      exact ⟨_ :: xs, u, ys, rfl, rfl, h4, h5⟩

end Soulgem.R.Walk
