module

public import Soulgem.Rules.TVals
public import Soulgem.Rules.Literals
public import Soulgem.Judge.Laws

/-! The trees of a table as terms of the rules. A tree that has no reading contains a level that no rule allows. -/

@[expose] public section

set_option autoImplicit false

namespace Soulgem.Tree

/-- Bound variables point at most `n` binders outside the term. -/
def ClosedAt : Nat → Tree → Prop
  | n, bvar i => i < n
  | _, atom _ _ | _, sort _ | _, const _ _ | _, lit _ => True
  | n, app f a => f.ClosedAt n ∧ a.ClosedAt n
  | n, lam A b | n, pi A b => A.ClosedAt n ∧ b.ClosedAt (n + 1)
  | n, letE A v b => A.ClosedAt n ∧ v.ClosedAt n ∧ b.ClosedAt (n + 1)
  | n, proj _ _ e => e.ClosedAt n

theorem closedAt_of_reads (t : Tree) : ∀ n, (∀ i, t.reads i → i < n) → t.ClosedAt n := by
  induction t with
  | bvar i => exact fun n h => h i rfl
  | atom | sort | const | lit => exact fun _ _ => trivial
  | app f a hf ha => exact fun n h => ⟨hf n fun i hi => h i (.inl hi), ha n fun i hi => h i (.inr hi)⟩
  | lam A b hf ha | pi A b hf ha =>
    refine fun n h => ⟨hf n fun i hi => h i (.inl hi), ha _ fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_lt_succ (h i (.inr hi))
  | letE A v b hA hv hb =>
    refine fun n h => ⟨hA n fun i hi => h i (.inl hi), hv n fun i hi => h i (.inr (.inl hi)), hb _ fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_lt_succ (h i (.inr (.inr hi)))
  | proj S i e he => exact he

theorem ClosedAt.reads {t : Tree} : ∀ {n i : Nat}, t.ClosedAt n → t.reads i → i < n := by
  induction t with
  | bvar i => rintro n j h (rfl : i = j); exact h
  | atom | sort | const | lit => exact fun _ h => h.elim
  | app f a hf ha => exact fun h h' => h'.elim (hf h.1) (ha h.2)
  | lam A b hf ha | pi A b hf ha => exact fun h h' => h'.elim (hf h.1) fun h' => Nat.lt_of_succ_lt_succ (ha h.2 h')
  | letE A v b hA hv hb => exact fun h h' => h'.elim (hA h.1) fun h' => h'.elim (hv h.2.1) fun h' => Nat.lt_of_succ_lt_succ (hb h.2.2 h')
  | proj S i e he => exact he

theorem closedAt_zero {t : Tree} : t.ClosedAt 0 ↔ t.Closed :=
  ⟨fun h _ h' => Nat.not_lt_zero _ (h.reads h'), fun h => closedAt_of_reads t 0 fun i hi => (h i hi).elim⟩

end Soulgem.Tree

namespace Soulgem.Rules

open LeanRules (Term Level)

/-- Puts `a` for the innermost variable. -/
def inst1 (a : Term) : Nat → Term
  | 0 => a
  | i + 1 => .var i

theorem inst_eq1 {b a : Term} : b.inst a = b.subst (inst1 a) := Inj.inst_eq.trans (LeanRules.Term.subst_congr fun i => by cases i <;> rfl)

variable {Φ : Table} {n d : Nat} {lv : Lean.Name → Level} {v v' : Nat × Tree → Term} {a b t P : Tree} {k : Nat}

def lev (lv : Lean.Name → Level) : RawLevel → Level
  | .zero => .zero
  | .succ a => .succ (lev lv a)
  | .max a b => .max (lev lv a) (lev lv b)
  | .imax a b => .imax (lev lv a) (lev lv b)
  | .param u => lv u

/-- The term of a tree under `d` binders; `v` gives the open variables. -/
def tr (n : Nat) (lv : Lean.Name → Level) (v : Nat × Tree → Term) : Nat → Tree → Term
  | d, .atom k A => (v (k, A)).shift d 0
  | d, .bvar i => if i < d then .var i else .sort (.param n)
  | _, .sort l => .sort (lev lv l)
  | _, .const c ls => .const c (ls.map (lev lv))
  | d, .app f a => .app (tr n lv v d f) (tr n lv v d a)
  | d, .lam A b => .lam (tr n lv v d A) (tr n lv v (d + 1) b)
  | d, .pi A b => .pi (tr n lv v d A) (tr n lv v (d + 1) b)
  | d, .letE A e b => .letE (tr n lv v d A) (tr n lv v d e) (tr n lv v (d + 1) b)
  | d, .proj S i e => .proj S i (tr n lv v d e)
  | _, .lit l => .lit l.term

theorem lev_eval (l : RawLevel) (ρ : Nat → Nat) : (lev lv l).eval ρ = l.at fun u => (lv u).eval ρ := by
  induction l with
  | zero | param => rfl
  | succ a ih => simp only [lev, Level.eval, RawLevel.at, ih]
  | max a b iha ihb | imax a b iha ihb => simp only [lev, Level.eval, RawLevel.at, iha, ihb]

theorem lev_scoped (h : ∀ u, (lv u).Scoped n) (l : RawLevel) : (lev lv l).Scoped n := by
  induction l with
  | zero => trivial
  | param u => exact h u
  | succ a ih => exact ih
  | max a b iha ihb | imax a b iha ihb => exact ⟨iha, ihb⟩

theorem tr_congr (h : ∀ x ∈ t.atoms, v x = v' x) : tr n lv v d t = tr n lv v' d t := by
  induction t generalizing d with
  | atom k A => simp only [tr, h _ (.inl rfl)]
  | bvar | sort | const | lit => rfl
  | app f a hf ha => simp only [tr, hf fun x hx => h x (.inl hx), ha fun x hx => h x (.inr hx)]
  | lam A b hf ha | pi A b hf ha => simp only [tr, hf fun x hx => h x (.inl hx), ha fun x hx => h x (.inr hx)]
  | letE A e b hA he hb =>
    simp only [tr, hA fun x hx => h x (.inl (.inl hx)), he fun x hx => h x (.inl (.inr hx)), hb fun x hx => h x (.inr hx)]
  | proj S i e he => simp only [tr, he h]

theorem shift_shift {t : Term} {j d m : Nat} : (t.shift (j + d) 0).shift m j = t.shift (j + m + d) 0 := by
  rw [LeanRules.Term.shift_eq_subst (m := m), LeanRules.Term.shift0_subst, LeanRules.Term.shift_eq_subst (m := j + m + d)]
  refine LeanRules.Term.subst_congr fun i => ?_
  simp only [Nat.not_lt_zero, ite_false]
  rw [ite_eq_right (by omega)]; congr 1; omega

theorem tr_wk : tr n lv (fun x => (v x).shift 1 0) d t = (tr n lv v d t).shift 1 d := by
  induction t generalizing d with
  | atom k A =>
    simp only [tr]
    have h := shift_shift (t := v (k, A)) (j := d) (d := 0) (m := 1)
    have h' := shift_shift (t := v (k, A)) (j := 0) (d := 1) (m := d)
    simp only [Nat.zero_add, Nat.add_zero] at h h'
    rw [h, h', Nat.add_comm]
  | bvar i => simp only [tr]; split <;> simp_all [Term.shift]
  | sort | const | lit => rfl
  | app f a hf ha => simp only [tr, Term.shift, hf, ha]
  | lam A b hf ha | pi A b hf ha => simp only [tr, Term.shift, hf, ha]
  | letE A e b hA he hb => simp only [tr, Term.shift, hA, he, hb]
  | proj S i e he => simp only [tr, Term.shift, he]

theorem tr_deep {j : Nat} (h : a.ClosedAt j) : tr n lv v (j + d) a = (tr n lv v j a).shift d j := by
  induction a generalizing j with
  | atom k A => simp only [tr]; exact (shift_shift (d := 0)).symm
  | bvar i =>
    have h : i < j := h
    simp only [tr, ite_eq_left h, ite_eq_left (Nat.lt_of_lt_of_le h (Nat.le_add_right j d)), Term.shift]
  | sort | const | lit => rfl
  | app f a hf ha => simp only [tr, Term.shift, hf h.1, ha h.2]
  | lam A b hf ha | pi A b hf ha => simp only [tr, Term.shift, hf h.1, ← ha h.2, Nat.add_right_comm]
  | letE A e b hA he hb => simp only [tr, Term.shift, hA h.1, he h.2.1, ← hb h.2.2, Nat.add_right_comm]
  | proj S i e he => simp only [tr, Term.shift, he h]

/-- Puts `a` for variable `d`. -/
def put (d : Nat) (a : Term) (i : Nat) : Term := if i < d then .var i else if i = d then a.shift d 0 else .var (i - 1)

theorem put_up {a : Term} (i : Nat) : Term.up (put d a) i = put (d + 1) a i := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i < d
    · simp [Term.up, put, h, Term.shift]
    by_cases h' : i = d
    · subst h'
      simp only [Term.up, put, Nat.lt_irrefl, ite_false, ite_true]
      have := shift_shift (t := a) (j := 0) (d := i) (m := 1)
      rwa [Nat.zero_add, Nat.zero_add, Nat.add_comm 1 i] at this
    · have h1 : ¬ i + 1 < d + 1 := by omega
      have h2 : ¬ i + 1 = d + 1 := by omega
      simp only [Term.up, put, h, h', h1, h2, ite_false, Term.shift, Nat.not_lt_zero]
      congr 1; omega

theorem put_zero {a : Term} (i : Nat) : put 0 a i = inst1 a i := by
  cases i <;> simp [put, inst1, LeanRules.Term.shift_zero]

theorem tr_instAt (h : a.ClosedAt 0) : tr n lv v d (Tree.instAt a d b) = (tr n lv v (d + 1) b).subst (put d (tr n lv v 0 a)) := by
  have up {t : Term} {d} : t.subst (Term.up (put d (tr n lv v 0 a))) = t.subst (put (d + 1) (tr n lv v 0 a)) := LeanRules.Term.subst_congr put_up
  induction b generalizing d with
  | atom k A =>
    simp only [tr, Tree.instAt]
    rw [LeanRules.Term.shift0_subst, LeanRules.Term.shift_eq_subst]
    refine LeanRules.Term.subst_congr fun i => ?_
    simp only [put, Nat.not_lt_zero, ite_false]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1
  | bvar i =>
    simp only [tr, Tree.instAt]
    by_cases h1 : i = d
    · subst h1; rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self i)]
      simp only [Term.subst, put, Nat.lt_irrefl, ite_false, ite_true]
      have := tr_deep (n := n) (lv := lv) (v := v) (d := i) h
      rwa [Nat.zero_add] at this
    · rw [ite_eq_right h1]
      by_cases h2 : d < i
      · rw [ite_eq_left h2, ite_eq_right (by omega : ¬ i < d + 1)]; simp only [tr]; rw [ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right h2, ite_eq_left (by omega : i < d + 1)]; simp only [tr, Term.subst, put]; rw [ite_eq_left (by omega : i < d), ite_eq_left (by omega : i < d)]
  | sort | const | lit => rfl
  | app f a hf ha => simp only [tr, Tree.instAt, Term.subst, hf, ha]
  | lam A b hf ha | pi A b hf ha => simp only [tr, Tree.instAt, Term.subst, hf, ha, up]
  | letE A e b hA he hb => simp only [tr, Tree.instAt, Term.subst, hA, he, hb, up]
  | proj S i e he => simp only [tr, Tree.instAt, Term.subst, he]

theorem tr_inst (h : a.ClosedAt 0) : tr n lv v 0 (b.inst a) = (tr n lv v 1 b).inst (tr n lv v 0 a) :=
  (tr_instAt h).trans ((LeanRules.Term.subst_congr put_zero).trans inst_eq1.symm)

/-- A tree whose term has only levels that exist is closed. -/
theorem closed_of (h : (tr n lv v d t).LScoped n) : t.ClosedAt d := by
  induction t generalizing d with
  | atom | sort | const | lit => trivial
  | bvar i =>
    simp only [tr] at h
    split at h
    · assumption
    · exact absurd (show n < n from h) (Nat.lt_irrefl n)
  | app f a hf ha => exact ⟨hf h.1, ha h.2⟩
  | lam A b hf ha | pi A b hf ha => exact ⟨hf h.1, ha h.2⟩
  | letE A e b hA he hb => exact ⟨hA h.1, he h.2.1, hb h.2.2⟩
  | proj S i e he => exact he h.2

/-- Terms in the place of the open variables. -/
theorem tr_sub {s : Nat × Tree → Tree} (h : ∀ x ∈ t.atoms, (s x).ClosedAt 0) : tr n lv v d (t.sub s) = tr n lv (fun x => tr n lv v 0 (s x)) d t := by
  induction t generalizing d with
  | atom k A => have := tr_deep (n := n) (lv := lv) (v := v) (d := d) (h _ (.inl rfl)); rwa [Nat.zero_add] at this
  | bvar | sort | const | lit => rfl
  | app f a hf ha => simp only [tr, Tree.sub, hf fun x hx => h x (.inl hx), ha fun x hx => h x (.inr hx)]
  | lam A b hf ha | pi A b hf ha => simp only [tr, Tree.sub, hf fun x hx => h x (.inl hx), ha fun x hx => h x (.inr hx)]
  | letE A e b hA he hb =>
    simp only [tr, Tree.sub, hA fun x hx => h x (.inl (.inl hx)), he fun x hx => h x (.inl (.inr hx)), hb fun x hx => h x (.inr hx)]
  | proj S i e he => simp only [tr, Tree.sub, he h]

theorem tr_below (h : Inj.Below d (tr n lv (fun _ => .var 0) d t)) : t.atoms = ∅ := by
  induction t generalizing d with
  | atom k A => simp [tr, Term.shift, Inj.Below] at h
  | bvar | sort | const | lit => rfl
  | app f a hf ha => simp only [Tree.atoms, hf h.1, ha h.2, Set.union_empty]
  | lam A b hf ha | pi A b hf ha => simp only [Tree.atoms, hf h.1, ha h.2, Set.union_empty]
  | letE A e b hA he hb => simp only [Tree.atoms, hA h.1, he h.2.1, hb h.2.2, Set.union_empty]
  | proj S i e he => exact he h

open Classical in
/-- One more variable. -/
noncomputable def put1 (k : Nat) (P : Tree) (v : Nat × Tree → Term) (x : Nat × Tree) : Term :=
  if x = (k, P) then .var 0 else (v x).shift 1 0

theorem tr_put1 (h : (k, P) ∉ t.atoms) : tr n lv (put1 k P v) d t = (tr n lv v d t).shift 1 d :=
  (tr_congr fun x hx => ite_eq_right (fun e => h (by rw [← e]; exact hx))).trans tr_wk

theorem tr_open (h : (k, P) ∉ b.atoms) : tr n lv (put1 k P v) 0 (b.inst (.atom k P)) = tr n lv v 1 b := by
  rw [tr_inst (show Tree.ClosedAt 0 (.atom k P) from trivial), tr_put1 h, inst_eq1, LeanRules.Term.shift_eq_subst, LeanRules.Term.subst_subst]
  refine (LeanRules.Term.subst_congr fun i => ?_).trans LeanRules.Term.subst_var
  cases i with
  | zero => simp [tr, put1, Term.subst, inst1, Term.shift]
  | succ i => simp [Term.subst, inst1]

end Soulgem.Rules
